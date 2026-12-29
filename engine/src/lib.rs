//! `kobayashi-marust` library: shared modules for the reasoner binary and the
//! `.ofn` normalisation frontend (`bin/ofn.rs`).
//!
//! The reasoner pipeline (`calc`/`clause`/`engine`/`reasoner`) and the JSON
//! clause schema (`json_io`) are exposed here so both the main reasoner binary
//! and the standalone frontend can reuse the exact same serde types for the
//! `{"clauses":[...]}` contract.

pub mod bigstack;
pub mod calc;
pub mod cb_source;
pub mod clause;
pub mod cli;
pub mod elcomplete;
pub mod elfront;
pub mod elcore;
pub mod flatcore;
pub mod idxcore;
pub mod nfcore;
pub mod rolecore;
pub mod setupcore;
pub mod sparsecore;
#[cfg(test)]
mod flatcore_tests;
pub mod engine;
pub mod frontend;
pub mod fxhash;
pub mod horn_contexts;
pub mod incremental;
mod incremental_activation;
mod incremental_deletion;
mod incremental_ht;
mod incremental_positive_abox;
mod incremental_rules;
pub mod json_io;
pub mod lean_checkers;
pub mod konclude_ht;
pub mod mem;
pub mod orchestrate;
pub mod reasoner;
pub mod selfq;
pub mod ineqdrop;
pub mod cb_emelim;
pub mod role_automaton;
pub mod routing;
#[cfg(feature = "sample-profiler")]
pub mod sample_prof;
pub mod source_incremental;
pub mod source_locality;
mod source_reuse_grammar;
mod named_subclass_validation;
pub mod incr_session;
mod incr_support;
mod incr_envelope;
mod incr_global;
pub mod tableau;
pub mod tag_first;
#[cfg(test)]
pub(crate) mod test_env;
