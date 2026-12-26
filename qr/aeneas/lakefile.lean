import Lake
open Lake DSL

require aeneas from "../../aeneas-release/backends/lean"

package «qr» {}

/-- Written by Aeneas from the Rust file. -/
@[default_target] lean_lib Qr

/-- Written by us: the promise and its proof. -/
@[default_target] lean_lib QrProof
