// Source: https://github.com/anthropics/rattle/issues/265
// Reported: 'r#' can't come before this word; rustc --edition=2021 accepts all four.
// 1. Non-keyword raw identifier (valid Rust)
pub fn f(r#foo: u64) -> u64 { r#foo }

// 2. Rattle-only contract word as raw identifier in .rs (valid Rust)
pub fn g(r#ensures: u64) -> u64 { r#ensures }

// 3. Raw lifetime on a keyword (valid Rust 2021)
pub fn h<'r#type>(x: &'r#type u64) -> &'r#type u64 { x }

// 4. Raw lifetime on a non-keyword (valid Rust 2021)
pub fn k<'r#a>(x: &'r#a u64) -> &'r#a u64 { x }
