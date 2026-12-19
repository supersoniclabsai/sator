use dispatch::{Response, Routes, MAX_BODY, MAX_NAME, MAX_TARGET};
use std::collections::HashMap;
use std::net::{SocketAddr, TcpListener};

#[derive(Clone, Copy)]
pub enum Ty {
    U32,
    Bool,
}

struct Handler {
    arity: usize,
    lookup: fn(&[u8]) -> Option<(usize, Ty)>,
    ret: Ty,
    run: fn(&[u32]) -> Option<u32>,
}

impl form::Signature for Handler {
    fn arity(&self) -> usize {
        self.arity
    }

    fn slot(&self, key: &[u8]) -> Option<(usize, Ty)> {
        (self.lookup)(key)
    }
}

struct Service {
    routes: HashMap<String, Routes>,
    handlers: Vec<Handler>,
}

struct Router<'a> {
    service: &'a Service,
}

struct Worker<'a> {
    router: &'a Router<'a>,
}

impl Router<'_> {
    fn worker(&self) -> Result<Worker<'_>, String> {
        Ok(Worker { router: self })
    }
}

impl Worker<'_> {
    fn execute(&mut self, index: usize, args: &[u32]) -> Option<u32> {
        (self.router.service.handlers.get(index)?.run)(args)
    }
}

fn name(bytes: Vec<u8>) -> Result<String, String> {
    String::from_utf8(bytes).map_err(|_| "invalid embedded route or field name".into())
}

fn serve(service: Service, bind: &str, workers: usize) -> Result<(), String> {
    if std::env::args_os().len() != 1 {
        return Err("standalone services take no arguments".into());
    }
    let addr = bind.parse::<SocketAddr>().map_err(|e| e.to_string())?;
    let listener = TcpListener::bind(addr).map_err(|e| e.to_string())?;
    eprintln!(
        "listening on {}",
        listener.local_addr().map_err(|e| e.to_string())?
    );
    let router = Router { service: &service };
    http::serve(&router, listener, workers, None).map_err(|e| e.to_string())
}
