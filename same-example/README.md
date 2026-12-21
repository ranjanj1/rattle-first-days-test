# The same tiny function, proved two ways

`mid` returns the middle of two whole numbers. Two versions, one promise: *if `lo` is not bigger than `hi`, the answer is their exact average, rounded down.*

| Folder | What is in it |
|---|---|
| `anneal/` | The Rust function, the promise, and our Lean proof, for [google/anneal](https://github.com/google/anneal) |
| `rattle/` | The same function and promise for [anthropics/rattle](https://github.com/anthropics/rattle), with no proof lines of our own |
| `verus/`, `kani/` | The same function for two other Rust tools |

`mid_gap` is `lo + (hi - lo) / 2`. `mid_sum` is `(lo + hi) / 2`, which goes wrong when the sum passes 4,294,967,295. A refusal of `mid_sum` is the expected outcome.

Run it by hand from the Actions tab: **same-example**. The logs are the result.
