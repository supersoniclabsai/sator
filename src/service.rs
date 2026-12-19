//! Typed routes for the pure scalar language. Network effects stay
//! outside the program used for reduction and law checking.

mod dispatch;
mod form;
mod http;
mod scan;
mod standalone;
pub use dispatch::Response;
use dispatch::{valid_path, Routes, MAX_BODY, MAX_NAME, MAX_TARGET};
pub use standalone::standalone;

use crate::ir::{Function, Program, Ty};
use crate::{hir, mir};
use std::collections::HashMap;
use std::net::TcpListener;
use std::sync::atomic::AtomicBool;

type Result<T> = std::result::Result<T, String>;

const MAX_SOURCE: usize = 16 * 1024 * 1024;
const MAX_ROUTES: usize = 64;

pub struct Service {
    program: Program,
    routes: HashMap<String, Routes>,
    handlers: Vec<Function>,
}

impl form::Signature for Function {
    fn arity(&self) -> usize {
        self.params.len()
    }

    fn slot(&self, key: &[u8]) -> Option<(usize, Ty)> {
        self.params
            .iter()
            .enumerate()
            .find_map(|(i, (name, ty))| (name.as_bytes() == key).then_some((i, *ty)))
    }
}

pub struct Router<'a> {
    service: &'a Service,
    plans: Vec<mir::Prepared<'a>>,
    words: usize,
}

/// A request runner borrowing the router. The scratch area is private to
/// this worker and may retain intermediate words from previous requests.
pub struct Worker<'a> {
    router: &'a Router<'a>,
    scratch: Vec<u32>,
}

/// Compile a service. Callers that require proof verdicts should check
/// the laws of Service::program before exposing a listener.
pub fn compile(sources: &[(&str, &str)]) -> Result<Service> {
    prepare(sources, None)
}

/// A reviewed route preamble, when supplied, must match every candidate
/// method, path and handler. The implementation cannot supply its own laws.
pub fn compile_contract(sources: &[(&str, &str)], contracts: &[(&str, &str)]) -> Result<Service> {
    prepare(sources, Some(contracts))
}

struct Route<'a> {
    file: &'a str,
    line: usize,
    method: &'a str,
    path: &'a str,
    name: &'a str,
}

impl Route<'_> {
    fn error(&self, message: impl std::fmt::Display) -> String {
        format!("{}:{}:1: {message}", self.file, self.line)
    }
}

fn route(line: &str) -> Option<(&str, &str)> {
    let (verb, rest) = line.split_once([' ', '\t'])?;
    let (path, rest) = rest.trim_start().strip_prefix('"')?.split_once('"')?;
    let name = rest.trim_start().strip_prefix("=>")?.trim();
    let ascii = name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_');
    if !matches!(verb, "get" | "post")
        || !valid_path(path)
        || !ascii
        || !(hir::lex::Token { pos: 0, text: name }).is_name()
    {
        return None;
    }
    Some((path, name))
}

fn preamble<'a>(file: &'a str, text: &'a str, routes: &mut Vec<Route<'a>>) -> Result<String> {
    let mut code = String::with_capacity(text.len());
    let mut offset = 0;
    for (n, raw) in text.split_inclusive('\n').enumerate() {
        let line = raw.split_once('#').map_or(raw, |(s, _)| s).trim();
        if !line.is_empty() {
            let Some(method @ ("get" | "post")) = line.split_ascii_whitespace().next() else {
                break;
            };
            let (path, name) = route(line).ok_or_else(|| {
                format!(
                    "{file}:{}:1: expected a quoted route path, => and handler name",
                    n + 1
                )
            })?;
            if routes.len() >= MAX_ROUTES {
                return Err(format!("{file}:{}:1: too many routes", n + 1));
            }
            routes.push(Route {
                file,
                line: n + 1,
                method,
                path,
                name,
            });
        }
        // Preserve the position of every subsequent line in diagnostics.
        code.push('\n');
        offset += raw.len();
    }
    code.push_str(&text[offset..]);
    Ok(code)
}

fn strip_routes<'a>(
    sources: &[(&'a str, &'a str)],
    specs: &mut Vec<Route<'a>>,
    remaining: &mut usize,
) -> Result<Vec<(&'a str, String)>> {
    let mut files = Vec::new();
    for &(file, text) in sources {
        *remaining = remaining
            .checked_sub(text.len())
            .ok_or("service source limit exceeded")?;
        files.push((file, preamble(file, text, specs)?));
    }
    Ok(files)
}

fn route_table<'a>(specs: &[Route<'a>]) -> Result<HashMap<(&'a str, &'a str), &'a str>> {
    let mut table = HashMap::new();
    for r in specs {
        if table.insert((r.method, r.path), r.name).is_some() {
            return Err(r.error("duplicate method and path"));
        }
    }
    Ok(table)
}

fn prepare(sources: &[(&str, &str)], contracts: Option<&[(&str, &str)]>) -> Result<Service> {
    let mut specs = Vec::new();
    let mut remaining = MAX_SOURCE;
    let files = strip_routes(sources, &mut specs, &mut remaining)?;
    if specs.is_empty() {
        return Err("a service needs at least one route in its preamble".into());
    }
    let bodies: Vec<_> = files
        .iter()
        .map(|(name, text)| (*name, text.as_str()))
        .collect();
    let program = match contracts {
        Some(laws) => {
            let mut reviewed = Vec::new();
            let files = strip_routes(laws, &mut reviewed, &mut remaining)?;
            if !reviewed.is_empty() && route_table(&specs)? != route_table(&reviewed)? {
                return Err("route table differs from the reviewed contract".into());
            }
            let laws = files
                .iter()
                .map(|(name, text)| (*name, text.as_str()))
                .collect::<Vec<_>>();
            hir::parse_contract(&bodies, &laws)?
        }
        None => hir::parse(&bodies)?,
    };

    let mut routes = HashMap::<String, Routes>::new();
    let mut handlers = Vec::new();
    let mut indices = HashMap::new();
    let mut budget = 1usize << 20;
    for spec in specs {
        let methods = routes.entry(spec.path.to_owned()).or_default();
        let slot = if spec.method == "get" {
            &mut methods.get
        } else {
            &mut methods.post
        };
        if slot.is_some() {
            return Err(spec.error("duplicate method and path"));
        }
        if let Some(&i) = indices.get(spec.name) {
            *slot = Some(i);
            continue;
        }
        let method = program.function(spec.name).map_err(|e| spec.error(e))?;
        if method.params.len() > form::MAX_PARAMS
            || method.params.iter().any(|(name, _)| name.len() > MAX_NAME)
        {
            return Err(spec.error("handler signature exceeds request limits"));
        }
        let f = mir::lower(&program, method, true).map_err(|e| spec.error(e))?;
        let size = f.params.len() + f.body.len();
        budget = budget
            .checked_sub(size)
            .filter(|_| size <= 65536)
            .ok_or_else(|| spec.error("handler execution budget exceeded"))?;
        *slot = Some(handlers.len());
        indices.insert(spec.name, handlers.len());
        handlers.push(f);
    }
    Ok(Service {
        program,
        routes,
        handlers,
    })
}

impl Service {
    pub fn program(&self) -> &Program {
        &self.program
    }

    /// Share immutable plans across requests. Each worker owns its wires.
    pub fn router(&self) -> Result<Router<'_>> {
        let plans = self
            .handlers
            .iter()
            .map(|f| mir::Net::compile(f)?.prepare())
            .collect::<Result<Vec<_>>>()?;
        let words = plans.iter().map(mir::Prepared::words).max().unwrap_or(0);
        Ok(Router {
            service: self,
            plans,
            words,
        })
    }

    /// Run a bounded HTTP/1.1 listener. Use a trusted proxy for TLS or
    /// persistent connections. Shutdown joins all worker threads.
    pub fn serve(&self, listener: TcpListener, workers: usize, stop: &AtomicBool) -> Result<()> {
        http::serve(&self.router()?, listener, workers, Some(stop)).map_err(|e| e.to_string())
    }

    /// Run until terminated by the host process or a listener error.
    pub(crate) fn serve_process(&self, listener: TcpListener, workers: usize) -> Result<()> {
        http::serve(&self.router()?, listener, workers, None).map_err(|e| e.to_string())
    }
}

impl Router<'_> {
    /// Allocate a single frame for all routes on one request thread.
    pub fn worker(&self) -> Result<Worker<'_>> {
        let mut scratch = Vec::new();
        scratch
            .try_reserve_exact(self.words)
            .map_err(|_| "cannot allocate handler scratch")?;
        scratch.resize(self.words, 0);
        Ok(Worker {
            router: self,
            scratch,
        })
    }

    /// Handle a single request. For repeated calls use [Router::worker].
    pub fn dispatch(
        &self,
        method: &str,
        target: &str,
        content_type: Option<&str>,
        body: &[u8],
    ) -> Response {
        match self.worker() {
            Ok(mut worker) => worker.dispatch(method, target, content_type, body),
            Err(_) => Response::error(503),
        }
    }
}

impl Worker<'_> {
    fn execute(&mut self, index: usize, args: &[u32]) -> Option<u32> {
        self.router
            .plans
            .get(index)?
            .reduce_into(args, &mut self.scratch)
            .ok()
    }
}

#[cfg(test)]
mod tests;
