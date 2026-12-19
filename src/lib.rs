//! SATOR compiler and runtime.
pub mod arena;
pub mod assembly;
pub mod dynamic;
pub mod emit;
pub mod ffi;
pub mod hir;
pub mod ir;
pub mod kernel;
pub mod mir;
pub mod native;
pub mod physics;
pub mod tenet;
pub use tenet as prove;
pub mod cli;
pub mod service;
pub mod tensor;
