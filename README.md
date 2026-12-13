# Opposite landings of a rotor walk (OEIS A402155)

Lean 4 proofs of Alper Ferudun's first three counting conjectures for
[OEIS A402155](https://oeis.org/A402155), including the open statement
[`opposite_landing_counts`](https://github.com/google-deepmind/formal-conjectures/blob/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjectures/OEIS/402155.lean)
from google-deepmind/formal-conjectures.

Every lattice point above the horizontal axis starts with an arrow pointing south.
Walkers start one at a time at (0,1), follow each arrow one step and turn it a quarter
turn counterclockwise, and stop when they reach the axis. Let c(N, m) count the first
N walkers that land at m.

| Theorem | Statement |
| --- | --- |
| `opposite_landing_counts` | \|c(N, m) − c(N, −m)\| ≤ 1 (conjecture 1) |
| `sign_balance` | negative landings never outnumber positive ones (conjecture 2) |
| `first_appearance` | every k > 0 appears, and before −k (conjecture 3) |
| `tail_comparison` | landings ≤ −k never outnumber landings ≥ k, for every k |

Each statement also asserts that the simulation of N walkers finishes within
2N² steps.

- `Challenge.lean` holds the definitions (copied verbatim from formal-conjectures)
  and the statements.
- `Solution.lean` holds the full proof. It uses only `propext`, `Classical.choice`
  and `Quot.sound`.
- `comparator.json` lists the declarations that `lake comparator` checks.

Build with `lake exe cache get && lake build`.
