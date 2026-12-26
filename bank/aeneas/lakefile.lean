import Lake
open Lake DSL

require aeneas from "../../aeneas-release/backends/lean"

package «bank» {}

/-- Written by Aeneas from the Rust file. -/
@[default_target] lean_lib Bank

/-- Written by us: the promise and its proof. -/
@[default_target] lean_lib BankProof
