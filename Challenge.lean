/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Count
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Positivity

/-!
# Landing points of walks guided by turning arrows (OEIS A402155)

Every lattice point above the horizontal axis starts with an arrow pointing south.
Each walker starts at $(0,1)$, follows each arrow one step and then turns it $90^\circ$
counterclockwise. A walker stops at the first point $(x,0)$ it reaches. The next walker
inherits the resulting arrows. The term $a(n)$ is the landing coordinate $x$ of walker $n$,
starting with $n=1$.

The definitions below are copied verbatim from
`FormalConjectures/OEIS/402155.lean` in google-deepmind/formal-conjectures
(commit 8d74a57aadafa82413b97f04af34c2b363427eef).

*References:*
- [A402155](https://oeis.org/A402155)
- Alper Ferudun, [Notes, proofs and sources](https://oeis.org/A402155/a402155.txt)
-/

@[expose] public section

namespace OeisA402155

/-- A horizontal coordinate and a nonnegative height. -/
abbrev Site := ℤ × ℕ

/-- From an interior site, follow the arrow after the given number of earlier departures.
The directions cycle through south, east, north and west. -/
def move (p : Site) (departures : ℕ) : Site :=
  match departures % 4 with
  | 0 => (p.1, p.2 - 1)
  | 1 => (p.1 + 1, p.2)
  | 2 => (p.1, p.2 + 1)
  | _ => (p.1 - 1, p.2)

/-- Simulate the remaining walkers with a shared step budget and departure history.
Only a step onto the axis completes a walk. An exhausted budget gives no result. -/
def simulate : ℕ → ℕ → Site → List Site → Option (List ℤ)
  | _, 0, _, _ => some []
  | 0, _, _, _ => none
  | fuel + 1, n + 1, p, history =>
      let q := move p (history.count p)
      if q.2 = 0 then
        (simulate fuel n (0, 1) (p :: history)).map fun xs => q.1 :: xs
      else
        simulate fuel (n + 1) q (p :: history)

/-- The first $N$ landings. Ferudun's cumulative step bound in the notes is at most $2N^2$. -/
def landings (N : ℕ) : Option (List ℤ) := simulate (2 * N ^ 2) N (0, 1) []

/-- The final coordinate of walker $n$ if the simulation completes. There is no walker zero. -/
def a (n : ℕ) : Option ℤ := (landings n).bind List.getLast?

/-- Ferudun's conjecture 1, exactly as stated in formal-conjectures: for every $N$ the
simulation of the first $N$ walkers completes within $2N^2$ steps, and the number of
landings at $m$ and at $-m$ differ by at most one. -/
theorem opposite_landing_counts (N : ℕ) (m : ℤ) :
    ∃ xs : List ℤ, landings N = some xs ∧
      |(xs.count m : ℤ) - (xs.count (-m) : ℤ)| ≤ 1 := by
  sorry

/-- Ferudun's conjecture 2: among the first $N$ walkers, landings at negative coordinates
never outnumber landings at positive coordinates. -/
theorem sign_balance (N : ℕ) :
    ∃ xs, landings N = some xs ∧
      (xs.filter (fun x => decide (x < 0))).length ≤
      (xs.filter (fun x => decide (0 < x))).length := by
  sorry

/-- Ferudun's conjecture 3: every positive $k$ appears in the sequence, and its first
appearance comes strictly before the first appearance of $-k$, which also appears. -/
theorem first_appearance (k : ℤ) (hk : 0 < k) :
    ∃ i j : ℕ, 0 < i ∧ i < j ∧ a i = some k ∧ a j = some (-k) ∧
      (∀ n < i, a n ≠ some k) ∧ (∀ n < j, a n ≠ some (-k)) := by
  sorry

/-- A strengthening of conjecture 2: for every threshold $k$, landings at or below $-k$
never outnumber landings at or above $k$. -/
theorem tail_comparison (N : ℕ) :
    ∃ xs, landings N = some xs ∧ ∀ k : ℤ,
      (xs.filter (fun x => decide (x ≤ -k))).length ≤
      (xs.filter (fun x => decide (k ≤ x))).length := by
  sorry

end OeisA402155
