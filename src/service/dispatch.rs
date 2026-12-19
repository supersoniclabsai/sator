//! Route selection and response semantics shared by both service modes.

use super::{form, http, Ty, Worker};

pub(super) const MAX_NAME: usize = 128;
pub(super) const MAX_TARGET: usize = 2048;
pub(super) const MAX_BODY: usize = 65536;

#[derive(Default)]
pub(super) struct Routes {
    pub(super) get: Option<usize>,
    pub(super) post: Option<usize>,
}

impl Routes {
    fn allow(&self) -> &'static str {
        match (self.get, self.post) {
            (Some(_), Some(_)) => "GET, POST",
            (Some(_), None) => "GET",
            _ => "POST",
        }
    }
}

#[derive(Debug)]
pub struct Response {
    pub status: u16,
    pub body: String,
    pub(super) allow: Option<&'static str>,
}

impl Response {
    pub(super) fn error(status: u16) -> Self {
        Self {
            status,
            body: format!("{{\"error\":\"{}\"}}", http::reason(status)),
            allow: None,
        }
    }
}

pub(super) fn valid_path(path: &str) -> bool {
    if path == "/" {
        return true;
    }
    path.len() <= 256
        && path.strip_prefix('/').is_some_and(|rest| {
            rest.split('/').all(|part| {
                !matches!(part, "" | "." | "..")
                    && part
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b"-._~".contains(&b))
            })
        })
}

impl Worker<'_> {
    pub fn dispatch(
        &mut self,
        method: &str,
        target: &str,
        content_type: Option<&str>,
        body: &[u8],
    ) -> Response {
        if target.len() > MAX_TARGET {
            return Response::error(414);
        }
        if body.len() > MAX_BODY {
            return Response::error(413);
        }
        let (path, query) = target
            .split_once('?')
            .map_or((target, None), |(p, q)| (p, Some(q)));
        if target.contains('#') {
            return Response::error(400);
        }
        // Every key passed valid_path when the checked table was built.
        let Some(routes) = self.router.service.routes.get(path) else {
            return Response::error(if valid_path(path) { 404 } else { 400 });
        };
        let index = match method {
            "GET" => routes.get,
            "POST" => routes.post,
            _ => None,
        };
        let Some(index) = index else {
            return Response {
                allow: Some(routes.allow()),
                ..Response::error(405)
            };
        };
        let fields = match method {
            "GET" if body.is_empty() => query.unwrap_or_default().as_bytes(),
            "POST" if query.is_none() => {
                if !content_type.is_some_and(form::supported) {
                    return Response::error(415);
                }
                body
            }
            _ => return Response::error(400),
        };
        let Some(f) = self.router.service.handlers.get(index) else {
            return Response::error(500);
        };
        let ret = f.ret;
        let mut storage = [0; form::MAX_PARAMS];
        let Some(args) = form::bind(f, fields, &mut storage) else {
            return Response::error(400);
        };
        let Some(result) = self.execute(index, args) else {
            return Response::error(500);
        };
        let mut body = String::with_capacity(24);
        match (ret, result) {
            (Ty::U32, v) => {
                use std::fmt::Write;
                let _ = write!(body, "{{\"result\":{v}}}");
            }
            (Ty::Bool, 0) => body.push_str("{\"result\":false}"),
            (Ty::Bool, 1) => body.push_str("{\"result\":true}"),
            (Ty::Bool, _) => return Response::error(500),
        };
        Response {
            status: 200,
            body,
            allow: None,
        }
    }
}
