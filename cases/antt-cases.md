# Cases that use the `antt` command, not the Rattle compiler

These are run by the `antt` job in `.github/workflows/rattle.yml` with the `antt` built from
`cargo build --release -p antt -p antt-core` (antt/README.md). The commands are typed in the workflow;
this page lists each one with its source and what the reporter said.

| Case | Source | Command(s) | Reporter says |
|---|---|---|---|
| i20 | https://github.com/anthropics/rattle/issues/20 | `antt help chek; echo $?` and `antt chek --help; echo $?` | the first prints the whole usage and exits 0, the second says `chek` is not a command and exits 2 |
| i285 | https://github.com/anthropics/rattle/issues/285 | `antt --version --help; echo $?` and `antt --help --version; echo $?` | the first says `--version` is not a command and exits 2, the second prints usage and exits 0 |
| i8 | https://github.com/anthropics/rattle/issues/8 | `cd antt/docs/primer; antt check src/Snippets.antt` | three unused-import warnings for `subst`, `sym`, `◌∙◌`, then `97 declaration(s) admitted, 0 rejected, 0 with holes` |
| i7 | https://github.com/anthropics/rattle/issues/7 | the first code block under "Copy as text" in `antt/README.md`, put in `Lib.antt` next to an `antt-project.json` that holds `{"name": "demo", "src": ".", "mounts": {"std": "../lib"}}` (with `lib/` copied by `cp -rL`); `antt check Lib.antt`, `antt fmt --check Lib.antt; echo $?`, `antt fmt --stdout Lib.antt \| diff Lib.antt -` | `check` admits 3 declarations, `fmt --check` exits 1, the diff is one line (`7 ∷ 8 ∷ 9 ∷ []` vs `[ 7, 8, 9 ]`) |
| i18 | https://github.com/anthropics/rattle/issues/18 | `cd rattle/logic/floats; antt check -j 2 .; echo $?`, then the same with `--allow-native-ext nat,char,string` | first: `902 module(s), 354 with errors`, exit 1; second passes |
| i142 | https://github.com/anthropics/rattle/issues/142 | `python3 cases/i142-sketch-sweep.py` from the checkout root | `12100` prints SAME, `12101` prints DIFFERS |
| i149 | https://github.com/anthropics/rattle/issues/149 | `cargo audit -f antt/Cargo.lock` | three advisories for `serde_json 1.0.151` (RUSTSEC-2026-0649, -0650, -0659) |

What an advisory database says today can differ from what the reporter saw on 20 Dec 2026.
