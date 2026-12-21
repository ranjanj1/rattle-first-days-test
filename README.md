# rattle-issues-test

Unofficial. Not affiliated with Anthropic.

In December 2026 Anthropic put a programming language called Rattle on GitHub
(https://github.com/anthropics/rattle). In the first three days people filed 436 issues and
pull requests. Some of them are small bug reports that come with a few lines of code and
what the reporter says happened. This repo runs those lines on a free GitHub machine and
prints exactly what the tools say, so anyone can look at the same output.

It does not say who is right. It prints what happened.

**Results: see the Actions logs** (Actions tab, workflow "rattle-issues-test", open a run).
Each case is its own step, so you can read one without scrolling through the others. A job
summary has one table row per case.

## What it runs

The workflow is `.github/workflows/rattle.yml`. It runs only when someone starts it
(`workflow_dispatch`). It uses no secrets and no cache.

It checks out `anthropics/rattle` at one commit, recorded in the workflow:
`3237c1496bb7566637d2bacf51c67d8c984d4e56` ("Initial release", the only commit on `main`
on 20 Dec 2026). The step fails if the commit it fetched is a different one.

Four jobs (**antt** only if you tick `run_antt` when starting the run; it already succeeded in run 1):

1. **antt** builds AnTT, the proof tool, with `cargo build --release -p antt -p antt-core`
   (`antt/README.md` says about 15 minutes and 9 GiB), prints how long it took and how much
   memory it used, then runs the `antt` cases below.
2. **stage01** and **bootstrap** build the Rattle compiler from source, following
   `rattle/README.md` ("Building from source"): `rustup target add x86_64-unknown-linux-musl`
   in `antt/`, then the official `./bootstrap.sh`, cut into two parts (see "Why two jobs").
   Each part is wrapped in `/usr/bin/time -v`, and a sampler records the whole machine's memory
   and swap every 30 seconds. If the build finishes, **bootstrap** runs the parser and
   front-end cases with `build/rattle mir` and prints the result.
3. **full** (only if the compiler was built) builds the standard library with Bazel, as in
   the README, then runs the cases that need it, and the README's own quick examples
   (`bazel run //tests/programs/cat`, `bazel test //tests/runner/stack:stack_test`).

## Why two jobs

Run 1 ran the official `./bootstrap.sh` as one step with a limit of 315 minutes that we set. It
did not crash (peak RAM 7.9 GB, no swap used). It was cut off by our 315-minute limit while
in stage 2: stage 0 took 15 minutes, stage 1 took 4 h 25 min, stage 2 was 34 minutes in.
GitHub's own limit is 6 hours per job.

Run 2 splits the same official script over two jobs. `scripts/split_bootstrap.sh` reads the
checked-out `rattle/bootstrap.sh` and cuts it right before the line `echo "Stage 2"`: the first
part (cleanup, stage 0, stage 1) runs in **stage01**; the whole `src` folder is packed
(`tar` + zstd, kept as an artifact for 3 days) and **bootstrap** unpacks it and runs the second
part (stages 2 to 5). Nothing is retyped: both parts are lines of the official file, and the
job log prints both. This means the total time of run 2 is the sum of two halves, which may have
run on different machines (the log compares the CPU model of both). It is not the time of one
uninterrupted run.

## Why the build may not finish

The README asks for 12 cores and 32 GiB of memory and says the build takes four to six hours.
A free GitHub runner has 4 cores, 16 GiB of RAM and a 6 hour limit per job. The workflow adds
swap (24 GB) and frees disk space, and sets the job limit just under 6 hours.

A user in issue #13 reports that a free runner with the same kind of swap finished the
bootstrap in 239 minutes (https://github.com/anthropics/rattle/issues/13, with their own logs
at https://github.com/CS21B043/rattle-bench/actions/runs/50370021049). That is their report. This
repo does not rely on it. If this run runs out of memory or time, the log shows where
(stage lines, the memory trace, kernel out-of-memory messages) and that is a result too.

When the build finishes, the job prints the SHA-256 of `build/rattle` next to the hash that
several accounts report in issue #13 (`f33002fb…47e0`). It is only compared and printed.

Things added that the README does not name: `musl-tools` and `zstd` packages, swap, freed disk
space. Bazelisk v1.25.0 is downloaded as `bazel` for the third job (the README asks for Bazelisk).

## The cases

Each input is a file in `cases/` with a header comment that links its source. The `.rs` files
are the ones whose reports say the problem needs a `.rs` (Rust dialect) file.
Controls from the same report (the nearby program that the reporter says works) are included.

| File | Source | What the reporter says |
|---|---|---|
| `blog1-*`, `blog2-*`, `blog3-*` | [issue 53](https://github.com/anthropics/rattle/issues/53), [blog post](https://modulovalue.com/blog/bugs-in-a-verified-parser/) | three programs the parser refuses (hint before a char literal, `trait Shown: spec {}`, `impl Copy for "x86-64-v3"`), each with a control that is accepted |
| `i92`, `i95`, `i144`, `i145`, `i146`, `i245`, `i246`, `i347` | issues [92](https://github.com/anthropics/rattle/issues/92), [95](https://github.com/anthropics/rattle/issues/95), [144](https://github.com/anthropics/rattle/issues/144), [145](https://github.com/anthropics/rattle/issues/145), [146](https://github.com/anthropics/rattle/issues/146), [245](https://github.com/anthropics/rattle/issues/245), [246](https://github.com/anthropics/rattle/issues/246), [347](https://github.com/anthropics/rattle/issues/347) | more parser refusals; rustc accepts each |
| `i253` | [issue 253](https://github.com/anthropics/rattle/issues/253) | names such as `π` are refused |
| `i254` | [issue 254](https://github.com/anthropics/rattle/issues/254) | a raw tab or newline inside `'...'` is accepted; rustc refuses |
| `i265` | [issue 265](https://github.com/anthropics/rattle/issues/265) | `r#foo` and raw lifetimes are refused |
| `i68`, `i69` | issues [68](https://github.com/anthropics/rattle/issues/68), [69](https://github.com/anthropics/rattle/issues/69) | stack overflow prints nothing (exit 133); out-of-bounds panic omits index and length |
| `i335` | [issue 335](https://github.com/anthropics/rattle/issues/335) | a method call picks `Vec`'s own `try_push` over a user trait (prints 2; rustc prints 1) |
| `i250` | [issue 250](https://github.com/anthropics/rattle/issues/250) | the first-stage compiler dies (exit 132) on `core::mem::discriminant` |
| `antt-cases.md`, `i142-*.py` | issues [7](https://github.com/anthropics/rattle/issues/7), [8](https://github.com/anthropics/rattle/issues/8), [18](https://github.com/anthropics/rattle/issues/18), [20](https://github.com/anthropics/rattle/issues/20), [142](https://github.com/anthropics/rattle/issues/142), [149](https://github.com/anthropics/rattle/issues/149), [285](https://github.com/anthropics/rattle/issues/285) | AnTT command-line, docs and project-file reports |

Not run: reports that need a whole Bazel project (for example
[#281](https://github.com/anthropics/rattle/issues/281), a wrong `u16` answer after inlining
in an unproved build) or a proof of a larger program.

A step that shows a failure mark is not a failed test. The case steps are set to
`continue-on-error`; a non-zero exit code is the compiler's answer, printed with the input.

## How the output is produced

- `build/rattle mir --crate-name case --output X.mir FILE` for the parser cases. The command
  comes from the reports (for example issue 144). If the parser accepts a file, the compiler may
  still stop later with another message, such as a missing standard-library item. The log shows
  the message; nothing here interprets it.
- `scripts/run_full.sh` follows the README's "Building without proofs" for one file, then runs
  the program and prints its exit code.
- Nothing is cached between runs. No token other than the default read-only one is used.

## Sources

- Rattle: https://github.com/anthropics/rattle (README, `rattle/README.md`, `antt/README.md`)
- Issue and PR list: github.com/anthropics/rattle/issues and /pulls as of 20 Dec 2026
- Parser bugs: https://modulovalue.com/blog/bugs-in-a-verified-parser/
- Build reports: https://github.com/anthropics/rattle/issues/13

The reproductions are quoted from the reports. The reporters' claims are not confirmed by being
listed here.
