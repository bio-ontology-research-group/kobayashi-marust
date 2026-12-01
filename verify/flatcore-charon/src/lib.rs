//! The engine's `flatcore` module, byte for byte (included by path).
#[path = "../../../engine/src/flatcore.rs"]
pub mod flatcore;
// The engine's `sparsecore` module (sparse-Horn rounds), byte for byte.
#[path = "../../../engine/src/sparsecore.rs"]
pub mod sparsecore;
// The engine's `rolecore` module (role hierarchy of the EL index), byte for byte.
#[path = "../../../engine/src/rolecore.rs"]
pub mod rolecore;
