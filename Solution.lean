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

@[expose] public section


/-!
# Opposite landings of a rotor walk

This self-contained Lean 4 file uses Mathlib v4.33.1. The original problem is
https://github.com/google-deepmind/formal-conjectures/blob/8d74a57aadafa82413b97f04af34c2b363427eef/FormalConjectures/OEIS/402155.lean

It proves the repository theorem and two additional conjectures of Alper Ferudun
(https://oeis.org/A402155). It also proves a bound on every completed row
from Sections 2.7 and 4.2 of https://oeis.org/A402155/a402155.txt.

Main results in the namespace `OeisA402155`

* `opposite_landing_counts` proves the exact statement from Formal Conjectures.
* `sign_balance` and `first_appearance` prove counting conjectures 2 and 3.
* `Run.row_bound` proves the row bound for every completed history.
* `tail_comparison` proves a stronger comparison at every integer threshold.

The last commands display theorem types and their logical dependencies.
-/

/- The definitions below are taken verbatim from
   google-deepmind/formal-conjectures, commit
   8d74a57aadafa82413b97f04af34c2b363427eef, FormalConjectures/OEIS/402155.lean. -/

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

end OeisA402155

/-! ## Run -/

/-! Reachable prefixes of the simulator. The history is in reverse time order. -/

namespace OeisA402155
open Finset
set_option autoImplicit false

abbrev src : Site := (0,1)
abbrev Hist := List Site

def go (p : Site) (h : Hist) : Site := move p (h.count p)

inductive Run (N : ℕ) : ℕ → Site → Hist → List ℤ → Prop
  | start : Run N N src [] []
  | more {n : ℕ} {p : Site} {h : Hist} {xs : List ℤ}
      (r : Run N (n+1) p h xs) (hm : (go p h).2 ≠ 0) :
      Run N (n+1) (go p h) (p::h) xs
  | hit {n : ℕ} {p : Site} {h : Hist} {xs : List ℤ}
      (r : Run N (n+1) p h xs) (hm : (go p h).2 = 0) :
      Run N n src (p::h) (xs ++ [(go p h).1])

variable {N n : ℕ} {p : Site} {h : Hist} {xs : List ℤ}

theorem Run.counted (r : Run N n p h xs) : xs.length + n = N := by
  induction r with
  | start => simp
  | more _ _ ih => exact ih
  | hit _ _ ih => simp; omega

theorem Run.positive (r : Run N n p h xs) : 0 < p.2 := by
  cases r with
  | start | hit => exact Nat.zero_lt_one
  | more _ hm => exact Nat.pos_of_ne_zero hm

theorem Run.inside (r : Run N n p h xs) : ∀ v ∈ h, 0 < v.2 := by
  induction r with
  | start => simp
  | more r _ ih | hit r _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r.positive
    · exact ih _ hv

theorem move_bound (p : Site) (k : ℕ) : (move p k).2 ≤ p.2 + 1 := by
  unfold move
  split <;> simp; omega

theorem Run.rows (r : Run N n p h xs) :
    ∀ j : ℕ, 0 < j → j < p.2 → ∃ v ∈ h, v.2 = j := by
  induction r with
  | start | hit => intro j hj hlt; change j < 1 at hlt; omega
  | @more n p h xs r _ ih =>
    intro j hj hlt
    have hb : (go p h).2 ≤ p.2 + 1 := move_bound p _
    rcases (show j = p.2 ∨ j < p.2 by omega) with rfl | hlt'
    · exact ⟨p, List.mem_cons_self, rfl⟩
    · obtain ⟨v, hv, he⟩ := ih j hj hlt'
      exact ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem count_cons_eq {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (l : List α) (a b : α) :
    (b::l).count a = l.count a + if b = a then 1 else 0 := by
  simp [List.count_cons]

theorem Run.arcs (r : Run N n p h xs) :
    ∀ (v : Site) (k : ℕ), k < h.count v →
    move v k ∈ h ∨ move v k = p ∨ (move v k).2 = 0 := by
  induction r with
  | start => simp
  | @more n p h xs r hm ih =>
    intro v k hk
    rw [count_cons_eq] at hk
    by_cases hs : k < h.count v
    · rcases ih v k hs with a | a | a
      · exact Or.inl (List.mem_cons_of_mem _ a)
      · exact Or.inl (List.mem_cons.mpr (Or.inl a))
      · exact Or.inr (Or.inr a)
    · split at hk
      · rename_i e
        subst v
        have : k = h.count p := by omega
        exact Or.inr (Or.inl (by rw [this]; rfl))
      · omega
  | @hit n p h xs r hm ih =>
    intro v k hk
    rw [count_cons_eq] at hk
    by_cases hs : k < h.count v
    · rcases ih v k hs with a | a | a
      · exact Or.inl (List.mem_cons_of_mem _ a)
      · exact Or.inl (List.mem_cons.mpr (Or.inl a))
      · exact Or.inr (Or.inr a)
    · split at hk
      · rename_i e
        subst v
        have : k = h.count p := by omega
        exact Or.inr (Or.inr (by rw [this]; exact hm))
      · omega

def tip (v : Site) (k : ℕ) : Site := move v (k + 3)

theorem tip_succ (v : Site) (k : ℕ) : tip v (k+1) = move v k := by
  simp [tip, move, Nat.add_assoc, Nat.add_mod_right]

theorem tip_zero (v : Site) : tip v 0 = (v.1-1,v.2) := by rfl

/-- A last exit points to a boundary site, the current site, or a more recent departure. -/
theorem Run.last (r : Run N n p h xs) :
    ∀ v ∈ h, let w := tip v (h.count v)
             w.2 = 0 ∨ (0 < n ∧ w = p) ∨ h.idxOf w < h.idxOf v := by
  induction r with
  | start => simp
  | @more n p h xs r hm ih =>
    intro v hv
    dsimp only
    by_cases e : v = p
    · subst v
      rw [List.count_cons_self, tip_succ]
      exact Or.inr (Or.inl ⟨by omega, rfl⟩)
    · rw [count_cons_eq, if_neg (Ne.symm e), Nat.add_zero]
      have hv' := (List.mem_cons.mp hv).resolve_left e
      specialize ih v hv'
      dsimp only at ih
      rcases ih with a | a | a
      · exact Or.inl a
      · right; right
        simp [Ne.symm e, a.2]
      · right; right
        simp [List.idxOf_cons, Ne.symm e]
        split <;> omega
  | @hit n p h xs r hm ih =>
    intro v hv
    dsimp only
    by_cases e : v = p
    · subst v
      rw [List.count_cons_self, tip_succ]
      exact Or.inl hm
    · rw [count_cons_eq, if_neg (Ne.symm e), Nat.add_zero]
      have hv' := (List.mem_cons.mp hv).resolve_left e
      specialize ih v hv'
      dsimp only at ih
      rcases ih with a | a | a
      · exact Or.inl a
      · right; right
        simp [Ne.symm e, a.2]
      · right; right
        simp [List.idxOf_cons, Ne.symm e]
        split <;> omega

end OeisA402155

/-! ## Bounds -/

/-! Two vertical moments, with an estimate on each active prefix. -/

namespace OeisA402155
open Finset
set_option autoImplicit false

def book (F : Site → ℕ → ℤ) (h : Hist) : ℤ := ∑ v ∈ h.toFinset, F v (h.count v)

theorem book_cons (F : Site → ℕ → ℤ) (hz : ∀ v, F v 0 = 0) (p : Site) (h : Hist) :
    book F (p::h) - book F h = F p (h.count p + 1) - F p (h.count p) := by
  have aux : ∑ v ∈ h.toFinset.erase p, F v ((p::h).count v) =
      ∑ v ∈ h.toFinset.erase p, F v (h.count v) := by
    apply sum_congr rfl
    intro v hv
    rw [count_cons_eq, if_neg (Ne.symm (mem_erase.mp hv).1), Nat.add_zero]
  unfold book
  rw [List.toFinset_cons, ← sum_erase_add _ _ (mem_insert_self p h.toFinset),
    erase_insert_eq_erase, aux, List.count_cons_self]
  by_cases hp : p ∈ h.toFinset
  · rw [← sum_erase_add _ (fun v => F v (h.count v)) hp]
    ring
  · rw [erase_eq_of_notMem hp, List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr hp), hz]
    ring

theorem book_length (h : Hist) : book (fun _ k => k) h = h.length := by
  induction h with
  | nil => simp [book]
  | cons p h ih =>
    have le := book_cons (fun _ k => k) (fun _ => rfl) p h
    rw [ih] at le
    simp only [List.length_cons]
    omega

def flag (k : ℕ) : ℤ := if k % 4 = 1 ∨ k % 4 = 2 then 1 else 0
def marked (h : Hist) : ℤ := book (fun _ k => flag k) h
def weight (v : Site) (k : ℕ) : ℤ := k - 4 * (v.2 : ℤ) * flag k + (↑(k % 2) : ℤ)

theorem flag_nonneg (k : ℕ) : 0 ≤ flag k := by unfold flag; split <;> omega

theorem step_moments (p : Site) (k : ℕ) (hp : 0 < p.2) :
    flag (k+1) - flag k = (p.2 : ℤ) - (move p k).2 ∧
    weight p (k+1) - weight p k = 2 * (((move p k).2 : ℤ)^2 - (p.2 : ℤ)^2) := by
  have e : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  have he : ((p.2 - 1 : ℕ) : ℤ) = p.2 - (1:ℤ) := by omega
  have h₁ : (k : ℤ) % 2 = ↑(k % 4) % (2:ℤ) := by omega
  have h₂ : ((k : ℤ) + 1) % 2 = (↑(k % 4) + 1) % (2:ℤ) := by omega
  rcases e with e | e | e | e <;>
    simp [move, weight, flag, e, Nat.add_mod, he] <;>
    rw [h₂, h₁, e] <;> norm_num <;> ring

variable {N n : ℕ} {p : Site} {h : Hist} {xs : List ℤ}

theorem Run.moments (r : Run N n p h xs) :
    marked h + p.2 = (N : ℤ) - n + 1 ∧
    book weight h = 2 * ((p.2 : ℤ)^2 - ((N : ℤ) - n + 1)) := by
  induction r with
  | start => simp [marked, book]
  | @more n p h xs r hm ih | @hit n p h xs r hm ih =>
    obtain ⟨i₁, i₂⟩ := ih
    obtain ⟨e₁, e₂⟩ := step_moments p (h.count p) r.positive
    have f := book_cons (fun _ k => flag k) (fun _ => rfl) p h
    have g := book_cons weight (fun v => by simp [weight, flag]) p h
    unfold marked at *
    unfold go at *
    dsimp [src] at *
    try rw [hm] at e₁ e₂
    push_cast at *
    all_goals constructor <;> linarith


theorem Run.marked_row (r : Run N n p h xs) {j : ℕ} (hj : 0 < j) (lt : j < p.2) :
    ∃ v ∈ h, v.2 = j ∧ flag (h.count v) = 1 := by
  let row := h.toFinset.filter (fun v => v.2 = j)
  obtain ⟨v, hv, he⟩ := r.rows j hj lt
  have ne : row.Nonempty := ⟨v, mem_filter.mpr ⟨List.mem_toFinset.mpr hv, he⟩⟩
  obtain ⟨u, hu, mx⟩ := exists_max_image row Prod.fst ne
  obtain ⟨hm, hy⟩ := mem_filter.mp hu
  have hm' := List.mem_toFinset.mp hm
  have hpos := List.count_pos_iff.mpr hm'
  have hone : h.count u = 1 := by
    by_contra e
    have ha := r.arcs u 1 (by omega)
    change (u.1+1,u.2) ∈ h ∨ (u.1+1,u.2) = p ∨ u.2 = 0 at ha
    rcases ha with a | a | a
    · have hm'' := mx (u.1+1,u.2) (mem_filter.mpr ⟨List.mem_toFinset.mpr a, hy⟩)
      dsimp at hm''
      omega
    · have := congrArg Prod.snd a
      dsimp at this
      omega
    · omega
  exact ⟨u, hm', hy, by rw [hone]; rfl⟩

theorem Run.many_marks (r : Run N n p h xs) : (p.2 : ℤ) - 1 ≤ marked h := by
  let T := h.toFinset.filter (fun v => flag (h.count v) = 1)
  have sub : Ico 1 p.2 ⊆ T.image Prod.snd := by
    intro j hj
    obtain ⟨v,hv,hy,hf⟩ := r.marked_row (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
    exact mem_image.mpr ⟨v, mem_filter.mpr ⟨List.mem_toFinset.mpr hv,hf⟩, hy⟩
  have le : (Ico 1 p.2).card ≤ T.card := (card_le_card sub).trans card_image_le
  rw [Nat.card_Ico] at le
  have hc : marked h = (T.card : ℤ) := by
    unfold marked book T
    rw [← sum_boole]
    apply sum_congr rfl
    intro v _
    unfold flag
    split <;> simp <;> omega
  omega

theorem Run.height (r : Run N n p h xs) (hn : 0 < n) : 2*p.2 ≤ N+1 := by
  have := r.many_marks
  have := r.moments.1
  omega

theorem Run.heights (r : Run N n p h xs) : ∀ v ∈ h, 2*v.2 ≤ N+1 := by
  induction r with
  | start => simp
  | more r _ ih | hit r _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r.height (by omega)
    · exact ih _ hv

theorem Run.cost (r : Run N n p h xs) :
    (h.length : ℤ) - 2 * (N + (1:ℤ)) * marked h ≤ book weight h := by
  rw [← book_length]
  unfold marked book
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro v hv
  have b := r.heights v (List.mem_toFinset.mp hv)
  have b' : 4 * (v.2:ℤ) ≤ 2 * (N + (1:ℤ)) := by omega
  have a := mul_le_mul_of_nonneg_right b' (flag_nonneg (h.count v))
  unfold weight
  have : 0 ≤ (↑(h.count v % 2) : ℤ) := by omega
  linarith

theorem Run.active_bound (r : Run N n p h xs) (hn : 0 < n) : h.length < 2 * N ^ 2 := by
  have hm := r.moments
  have bh := r.height hn
  have hp := r.positive
  have ht : 0 < (p.2 : ℤ) * (N + (1:ℤ) - (p.2 : ℤ)) := mul_pos (by omega) (by omega)
  have hk : (N : ℤ) * ((N : ℤ) - n + 1) ≤ (N : ℤ) * N :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  have alt : (h.length : ℤ) < 2 * (N : ℤ) ^ 2 := by
    linarith only [r.cost, hm.2, ht, hk, congrArg (fun z : ℤ => 2*((N:ℤ)+1)*z) hm.1]
  exact_mod_cast alt


theorem Run.rest (r : Run N 0 p h xs) : p = src := by cases r <;> rfl

/-- The budget suffices from every reachable state with the corresponding remaining fuel. -/
theorem Run.finish (fuel : ℕ) (r : Run N n p h xs) (hf : h.length + fuel = 2 * N^2) :
    ∃ ys h', simulate fuel n p h = some ys ∧ Run N 0 src h' (xs ++ ys) := by
  induction fuel generalizing n p h xs with
  | zero =>
    cases n with
    | zero =>
      rw [r.rest] at r ⊢
      exact ⟨[], h, rfl, by simpa using r⟩
    | succ n => have := r.active_bound (by omega); omega
  | succ f ih =>
    cases n with
    | zero =>
      rw [r.rest] at r ⊢
      exact ⟨[], h, rfl, by simpa using r⟩
    | succ n =>
      have hf' : (p::h).length + f = 2 * N^2 := by simp; omega
      rw [simulate]
      change ∃ ys h', (if (go p h).2 = 0 then
        (simulate f n src (p::h)).map fun l => (go p h).1 :: l
        else simulate f (n+1) (go p h) (p::h)) = some ys ∧ Run N 0 src h' (xs ++ ys)
      by_cases hm : (go p h).2 = 0
      · obtain ⟨ys, h', eq, rr⟩ := ih (r.hit hm) hf'
        rw [if_pos hm, eq]
        exact ⟨(go p h).1 :: ys, h', rfl, by simpa using rr⟩
      · rw [if_neg hm]
        exact ih (r.more hm) hf'

theorem complete (N : ℕ) : ∃ xs h, landings N = some xs ∧ Run N 0 src h xs := by
  simpa [landings] using Run.finish (2 * N ^ 2) (Run.start (N := N)) (by simp)

end OeisA402155

/-! ## Flow -/

/-! Count incoming and outgoing steps at each vertex, then take the difference
between the walk and its reflection. -/

namespace OeisA402155
open Finset
set_option autoImplicit false

def south (h : Hist) (x : ℤ) (y : ℕ) : ℤ := ↑((h.count (x,y) + 3) / 4)
def east  (h : Hist) (x : ℤ) (y : ℕ) : ℤ := ↑((h.count (x,y) + 2) / 4)
def north (h : Hist) (x : ℤ) (y : ℕ) : ℤ := ↑((h.count (x,y) + 1) / 4)
def west  (h : Hist) (x : ℤ) (y : ℕ) : ℤ := ↑(h.count (x,y) / 4)

def incoming (h : Hist) (x : ℤ) (y : ℕ) : ℤ :=
  south h x (y+1) + west h (x+1) y + east h (x-1) y +
  if y = 0 then 0 else north h x (y-1)

theorem count_out (h : Hist) (x : ℤ) (y : ℕ) :
    south h x y + east h x y + north h x y + west h x y = (h.count (x,y) : ℤ) := by
  unfold south east north west
  omega

theorem add_departure (p : Site) (h : Hist) (x : ℤ) (y : ℕ) :
    south (p::h) x y = south h x y + (if h.count p % 4 = 0 ∧ p = (x,y) then 1 else 0) ∧
    east (p::h) x y = east h x y + (if h.count p % 4 = 1 ∧ p = (x,y) then 1 else 0) ∧
    north (p::h) x y = north h x y + (if h.count p % 4 = 2 ∧ p = (x,y) then 1 else 0) ∧
    west (p::h) x y = west h x y + (if h.count p % 4 = 3 ∧ p = (x,y) then 1 else 0) := by
  unfold south east north west
  rw [count_cons_eq]
  by_cases e : p = (x,y)
  · subst p
    simp only [and_true, if_true]
    repeat' apply And.intro
    all_goals split <;> omega
  · simp [e]

theorem incoming_cons (p : Site) (h : Hist) (x : ℤ) (y : ℕ) (hp : 0 < p.2) :
    incoming (p::h) x y = incoming h x y + (if go p h = (x,y) then 1 else 0) := by
  unfold incoming
  rw [(add_departure p h x (y+1)).1, (add_departure p h (x+1) y).2.2.2,
    (add_departure p h (x-1) y).2.1, (add_departure p h x (y-1)).2.2.1]
  obtain ⟨a,b⟩ := p
  change 0 < b at hp
  have e : h.count (a,b) % 4 = 0 ∨ h.count (a,b) % 4 = 1 ∨
      h.count (a,b) % 4 = 2 ∨ h.count (a,b) % 4 = 3 := by omega
  rcases e with e | e | e | e <;>
    simp [go, move, e] <;> split_ifs <;> omega

variable {N n : ℕ} {p : Site} {h : Hist} {xs : List ℤ}

theorem Run.floor_zero (r : Run N n p h xs) (x : ℤ) : h.count (x,0) = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro hm
  exact Nat.lt_irrefl 0 (r.inside _ hm)

/-- There is one unit of mass at the current walker. When all walkers have finished
it is a dummy unit at the source, which cancels one of the source terms. -/
theorem Run.balance (r : Run N n p h xs) (x : ℤ) (y : ℕ) :
    incoming h x y + (if src = (x,y) then (N : ℤ) - n + 1 else 0) =
      (h.count (x,y) : ℤ) + (if p = (x,y) then 1 else 0) +
      (if y = 0 then (xs.count x : ℤ) else 0) := by
  induction r with
  | start => simp [incoming, south, west, east, north]
  | @more n p h xs r hm ih =>
    rw [incoming_cons _ _ _ _ r.positive, count_cons_eq]
    push_cast at *
    split_ifs at * <;> omega
  | @hit n p h xs r hm ih =>
    rw [incoming_cons _ _ _ _ r.positive, count_cons_eq, List.count_append]
    have hh : go p h = (x,y) ↔ (go p h).1 = x ∧ y = 0 := by
      rw [Prod.ext_iff]
      simp [hm, eq_comm]
    simp only [hh, List.count_singleton]
    push_cast at *
    split_ifs at * <;> simp_all <;> omega


theorem Run.floor_edges (r : Run N n p h xs) (x : ℤ) :
    south h x 0 = 0 ∧ east h x 0 = 0 ∧ north h x 0 = 0 ∧ west h x 0 = 0 := by
  simp [south, east, north, west, r.floor_zero]

theorem Run.hits (r : Run N 0 src h xs) (x : ℤ) :
    south h x 1 = (xs.count x : ℤ) := by
  have b := r.balance x 0
  simpa [src, incoming, r.floor_zero, (r.floor_edges (x+1)).2.2.2,
    (r.floor_edges (x-1)).2.1] using b

theorem Run.conservation (r : Run N 0 src h xs) (x : ℤ) (j : ℕ) :
    south h x (j+2) + west h (x+1) (j+1) + east h (x-1) (j+1) + north h x j +
    (if x = 0 ∧ j = 0 then (N : ℤ) else 0) = (h.count (x,j+1) : ℤ) := by
  have b := r.balance x (j+1)
  simp [src, incoming, eq_comm] at b
  rw [show j + 1 + 1 = j + 2 by rfl] at b
  split_ifs at * <;> omega

def ds (h : Hist) (x : ℤ) (y : ℕ) : ℤ := south h x y - south h (-x) y
def de (h : Hist) (x : ℤ) (y : ℕ) : ℤ := east h x y - west h (-x) y
def dn (h : Hist) (x : ℤ) (y : ℕ) : ℤ := north h x y - north h (-x) y
def dw (h : Hist) (x : ℤ) (y : ℕ) : ℤ := west h x y - east h (-x) y

/-- Difference of the two net downward flows across a horizontal line. -/
def V (h : Hist) (x : ℤ) (j : ℕ) : ℤ := ds h x (j+1) - dn h x j
/-- Difference of the two net eastward flows across a vertical line. -/
def K (h : Hist) (x : ℤ) (j : ℕ) : ℤ := de h x j - dw h (x+1) j

theorem Run.bottom (r : Run N 0 src h xs) (x : ℤ) :
    V h x 0 = (xs.count x : ℤ) - xs.count (-x) := by
  simp [V, ds, dn, r.hits, (r.floor_edges x).2.2.1, (r.floor_edges (-x)).2.2.1]

theorem Run.curl (r : Run N 0 src h xs) (x : ℤ) (j : ℕ) :
    V h x (j+1) - V h x j = K h x (j+1) - K h (x-1) (j+1) := by
  have a := r.conservation x j
  have b := r.conservation (-x) j
  rw [← count_out] at a b
  simp only [neg_eq_zero] at b
  unfold V K ds de dn dw
  rw [sub_add_cancel, show -(x+1) = -x-1 by omega, show -(x-1) = -x+1 by omega]
  linarith

end OeisA402155

/-! ## Height -/

/-! The height is an integer primitive of the difference flow. The box has a margin
of one unused column on either side. -/

namespace OeisA402155
open Finset
set_option autoImplicit false

structure Within (h : Hist) (L : ℕ) : Prop where
  pos : 1 ≤ L
  bounds : ∀ v ∈ h, -(L:ℤ)+1 < v.1 ∧ v.1 < (L:ℤ)-1 ∧ v.2 < L

variable {N L : ℕ} {h : Hist} {xs : List ℤ}

theorem enclose (h : Hist) (m : ℤ) : ∃ L, Within h L ∧ -(L:ℤ) < m ∧ m < L := by
  induction h with
  | nil =>
    refine ⟨m.natAbs + 1, ⟨by omega, by simp⟩, ?_, ?_⟩ <;> omega
  | cons v h ih =>
    obtain ⟨L, b, hm⟩ := ih
    refine ⟨L + v.1.natAbs + v.2 + 2, ⟨by omega, ?_⟩, by omega, by omega⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · omega
    · have := b.bounds w hw
      omega

theorem Within.empty (b : Within h L) (x : ℤ) (y : ℕ)
    (out : x ≤ -(L:ℤ)+1 ∨ (L:ℤ)-1 ≤ x ∨ L ≤ y) : h.count (x,y) = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro a
  have bb := b.bounds _ a
  dsimp at bb
  omega

theorem Within.none (b : Within h L) (x : ℤ) (y : ℕ)
    (out : x ≤ -(L:ℤ)+1 ∨ (L:ℤ)-1 ≤ x ∨ L ≤ y) :
    ds h x y = 0 ∧ de h x y = 0 ∧ dn h x y = 0 ∧ dw h x y = 0 := by
  have e := b.empty x y out
  have e' := b.empty (-x) y (by omega)
  simp [ds, de, dn, dw, south, west, north, east, e, e']

theorem Within.topV (b : Within h L) (x : ℤ) : V h x L = 0 := by
  rw [V, (b.none x (L+1) (by omega)).1, (b.none x L (by omega)).2.2.1, sub_zero]

theorem Within.wallK (b : Within h L) (x : ℤ)
    (hx : x ≤ -(L:ℤ) ∨ (L:ℤ)-1 ≤ x) (j : ℕ) : K h x j = 0 := by
  rw [K, (b.none x j (by omega)).2.1, (b.none (x+1) j (by omega)).2.2.2, sub_zero]

def primitive (h : Hist) (x : ℤ) (j : ℕ) : ℤ := ∑ i ∈ range j, K h x (i+1)

def H (h : Hist) (L : ℕ) (f : Site) : ℤ :=
  (f.2 : ℤ) + primitive h f.1 L - primitive h f.1 f.2

theorem primitive_succ (h : Hist) (x : ℤ) (j : ℕ) :
    primitive h x (j+1) = primitive h x j + K h x (j+1) := by
  simp [primitive, sum_range_succ]

theorem Run.telescope (r : Run N 0 src h xs) (x : ℤ) (j : ℕ) :
    primitive h x j - primitive h (x-1) j = V h x j - V h x 0 := by
  induction j with
  | zero => simp [primitive]
  | succ j ih =>
    rw [primitive_succ, primitive_succ]
    linarith [r.curl x j]

theorem Run.horizontal (r : Run N 0 src h xs) (b : Within h L) (x : ℤ) (j : ℕ) :
    H h L (x-1,j) - H h L (x,j) = V h x j := by
  simp only [H]
  linarith [r.telescope x j, r.telescope x L, b.topV x]

theorem vertical (h : Hist) (L : ℕ) (x : ℤ) (j : ℕ) :
    H h L (x,j+1) - H h L (x,j) = 1 - K h x (j+1) := by
  simp only [H, primitive_succ, Nat.cast_add, Nat.cast_one]
  ring

theorem above (h : Hist) (L : ℕ) (x : ℤ) : H h L (x,L) = L := by simp [H]

theorem Within.wall (b : Within h L) (x : ℤ)
    (hx : x ≤ -(L:ℤ) ∨ (L:ℤ)-1 ≤ x) (j : ℕ) : H h L (x,j) = j := by
  simp [H, primitive, b.wallK x hx]

end OeisA402155

/-! ## Grid -/

/-! Finite grid of squares. A dual edge is specified by its lower or left endpoint
and a Boolean indicating horizontal (true) or vertical (false) orientation. -/

namespace OeisA402155
open Finset
set_option autoImplicit false

abbrev Edge := Site × Bool

def lo (e : Edge) : Site := e.1
def hi (e : Edge) : Site :=
  if e.2 then (e.1.1+1, e.1.2) else (e.1.1, e.1.2+1)

def faces (L : ℕ) : Finset Site :=
  Icc (-(L:ℤ)) ((L:ℤ)-1) ×ˢ Icc 0 L

def verts (L : ℕ) : Finset Site :=
  Icc (-(L:ℤ)+1) ((L:ℤ)-1) ×ˢ Icc 1 L

def edges (L : ℕ) : Finset Edge :=
  ((faces L) ×ˢ ({false,true} : Finset Bool)).filter (fun e => hi e ∈ faces L)

variable {L : ℕ} {v f : Site} {e : Edge}

@[simp] theorem mem_faces : f ∈ faces L ↔
    -(L:ℤ) ≤ f.1 ∧ f.1 < (L:ℤ) ∧ f.2 ≤ L := by
  simp [faces]
  omega

@[simp] theorem mem_verts : v ∈ verts L ↔
    -(L:ℤ) < v.1 ∧ v.1 < (L:ℤ) ∧ 0 < v.2 ∧ v.2 ≤ L := by
  simp [verts]
  omega

@[simp] theorem mem_edges : e ∈ edges L ↔ lo e ∈ faces L ∧ hi e ∈ faces L := by
  simp only [edges, mem_filter, mem_product, mem_insert, mem_singleton, lo]
  cases e.2 <;> simp

def sw (v : Site) : Site := (v.1-1,v.2-1)
def se (v : Site) : Site := (v.1,v.2-1)
def ne (v : Site) : Site := (v.1,v.2)
def nw (v : Site) : Site := (v.1-1,v.2)

def leftEdge (v : Site) : Edge := (sw v, false)
def lowerEdge (v : Site) : Edge := (sw v, true)
def rightEdge (v : Site) : Edge := (se v, false)
def upperEdge (v : Site) : Edge := (nw v, true)

def sides (v : Site) : Finset Edge :=
  {leftEdge v, lowerEdge v, rightEdge v, upperEdge v}

theorem mem_sides : e ∈ sides v ↔
    e = leftEdge v ∨ e = lowerEdge v ∨ e = rightEdge v ∨ e = upperEdge v := by
  simp [sides]

theorem sides_subset (hv : v ∈ verts L) : sides v ⊆ edges L := by
  intro a ha
  rw [mem_verts] at hv
  rcases mem_sides.mp ha with rfl | rfl | rfl | rfl <;>
    simp [lo, hi, leftEdge, lowerEdge, rightEdge, upperEdge, sw, se, nw] <;> omega

def cuts (S : Finset Site) (e : Edge) : Prop := ¬ (lo e ∈ S ↔ hi e ∈ S)

theorem grid_cut {S : Finset Site} (hs : S ⊆ faces L) (hn : S.Nonempty)
    (out : ∃ f ∈ faces L, f ∉ S) : ∃ e ∈ edges L, cuts S e := by
  classical
  by_contra h
  have eq : ∀ e ∈ edges L, lo e ∈ S ↔ hi e ∈ S := by
    intro e he
    exact of_not_not (fun a => h ⟨e,he,a⟩)
  have horiz : ∀ k : ℕ, (k : ℤ) < 2*(L:ℤ) →
      ((-(L:ℤ),0) ∈ S ↔ (-(L:ℤ)+k,0) ∈ S) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans ?_
      have he : ((-(L:ℤ)+k,0), true) ∈ edges L := by simp [lo, hi]; omega
      simpa [lo, hi, add_assoc] using eq _ he
  have vert : ∀ x : ℤ, -(L:ℤ) ≤ x → x < (L:ℤ) → ∀ j : ℕ, j ≤ L →
      ((-(L:ℤ),0) ∈ S ↔ (x,j) ∈ S) := by
    intro x hx hx' j
    induction j with
    | zero =>
      intro _
      have ex : -(L:ℤ) + ((x + (L:ℤ)).toNat : ℤ) = x := by omega
      simpa only [ex] using horiz (x+(L:ℤ)).toNat (by omega)
    | succ j ih =>
      intro hj
      refine (ih (by omega)).trans ?_
      have he : ((x,j),false) ∈ edges L := by simp [lo, hi]; omega
      exact eq _ he
  have same : ∀ f ∈ faces L, (-(L:ℤ),0) ∈ S ↔ f ∈ S := by
    rintro ⟨x,j⟩ hf
    obtain ⟨a,b,c⟩ := mem_faces.mp hf
    exact vert x a b j c
  obtain ⟨u,hu⟩ := hn
  obtain ⟨w,hw,miss⟩ := out
  exact miss ((same w hw).mp ((same u (hs hu)).mpr hu))

/-- Another edge in the same four-cycle must cross the same cut. -/
theorem other_cut {S : Finset Site} (hv : v ∈ verts L) (he : e ∈ sides v)
    (c : cuts S e) : ∃ a ∈ sides v, cuts S a ∧ a ≠ e := by
  by_contra h
  have eq : ∀ a ∈ sides v, a ≠ e → (lo a ∈ S ↔ hi a ∈ S) := by
    intro a ha hne
    exact of_not_not (fun hc => h ⟨a,ha,hc,hne⟩)
  have y := (mem_verts.mp hv).2.2.1
  have w := eq (leftEdge v) (by simp [mem_sides])
  have s := eq (lowerEdge v) (by simp [mem_sides])
  have t := eq (rightEdge v) (by simp [mem_sides])
  have n := eq (upperEdge v) (by simp [mem_sides])
  have yy : v.2 - 1 + 1 = v.2 := by omega
  have yd : v.2 - 1 ≠ v.2 := by omega
  have xd : v.1 - 1 ≠ v.1 := by omega
  rcases mem_sides.mp he with rfl | rfl | rfl | rfl <;>
    simp [cuts, lo, hi, leftEdge, lowerEdge, rightEdge, upperEdge, sw, se, nw,
      yy, yd, Ne.symm yd, xd, Ne.symm xd] at w s t n c <;>
    tauto

end OeisA402155

/-! ## Capacity -/

/-! An elementary dual connectivity argument. Unchosen edges meet every nontrivial
cut, hence each proper set of faces touches at least as many unchosen edges as faces. -/

namespace OeisA402155
open Finset
set_option autoImplicit false

/-- Each site chooses a side and puts a token at one end of that side. The rank
strictly increases when following a choice to a neighboring site in the box. -/
structure Field (L : ℕ) where
  pick : Site → Edge
  token : Site → Site
  rank : Site → ℤ
  incident : ∀ v ∈ verts L, pick v ∈ sides v
  endpoint : ∀ v ∈ verts L, token v = lo (pick v) ∨ token v = hi (pick v)
  inc : ∀ v ∈ verts L, ∀ w ∈ verts L, v ≠ w → pick v ∈ sides w → rank v < rank w

def touch (L : ℕ) (S : Finset Site) : Finset Edge :=
  (edges L).filter (fun e => lo e ∈ S ∨ hi e ∈ S)

variable {L : ℕ} (A : Field L) {S : Finset Site}

def Field.free (A : Field L) (S : Finset Site) : Finset Edge :=
  touch L S \ (verts L).image A.pick

theorem Field.inj : Set.InjOn A.pick ↑(verts L) := by
  intro v hv w hw eq
  by_contra ne
  have a := A.inc v hv w hw ne (eq.symm ▸ A.incident w hw)
  have b := A.inc w hw v hv (Ne.symm ne) (eq ▸ A.incident v hv)
  exact (lt_asymm a b)

theorem Field.crossing (hs : S ⊆ faces L) (hn : S.Nonempty)
    (out : ∃ f ∈ faces L, f ∉ S) :
    ∃ e ∈ edges L, cuts S e ∧ e ∉ (verts L).image A.pick := by
  classical
  by_contra h
  have sender : ∀ e ∈ edges L, cuts S e → ∃ v ∈ verts L, A.pick v = e := by
    intro e he c
    apply mem_image.mp
    exact of_not_not (fun a => h ⟨e,he,c,a⟩)
  obtain ⟨e,he,c⟩ := grid_cut hs hn out
  obtain ⟨u,hu,rfl⟩ := sender e he c
  let U := (verts L).filter (fun v => cuts S (A.pick v))
  have ne : U.Nonempty := ⟨u, mem_filter.mpr ⟨hu,c⟩⟩
  obtain ⟨v,hv,mn⟩ := exists_min_image U A.rank ne
  obtain ⟨iv,cv⟩ := mem_filter.mp hv
  obtain ⟨a,ha,ca,na⟩ := other_cut iv (A.incident v iv) cv
  obtain ⟨w,hw,rfl⟩ := sender a (sides_subset iv ha) ca
  have lt := A.inc w hw v iv (fun eq => na (congrArg A.pick eq)) ha
  exact (not_le_of_gt lt) (mn w (mem_filter.mpr ⟨hw,ca⟩))

theorem Field.free_bound (hs : S ⊆ faces L) (out : ∃ f ∈ faces L, f ∉ S) :
    S.card ≤ (A.free S).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases empty : S = ∅
    · simp [empty]
    obtain ⟨e,he,c,free⟩ := A.crossing hs (nonempty_iff_ne_empty.mpr empty) out
    have witness : ∃ f ∈ S, e ∈ A.free S ∧ e ∉ A.free (S.erase f) := by
      by_cases h : lo e ∈ S
      · have g : hi e ∉ S := fun g => c (iff_of_true h g)
        refine ⟨lo e,h,mem_sdiff.mpr ⟨mem_filter.mpr ⟨he, Or.inl h⟩,free⟩,?_⟩
        intro h'
        rcases (mem_filter.mp (mem_sdiff.mp h').1).2 with a | a
        · exact notMem_erase _ _ a
        · exact g ((erase_subset _ _) a)
      · have g : hi e ∈ S := of_not_not fun g => c (iff_of_false h g)
        refine ⟨hi e,g,mem_sdiff.mpr ⟨mem_filter.mpr ⟨he, Or.inr g⟩,free⟩,?_⟩
        intro h'
        rcases (mem_filter.mp (mem_sdiff.mp h').1).2 with a | a
        · exact h ((erase_subset _ _) a)
        · exact notMem_erase _ _ a
    obtain ⟨f,hf,h₁,h₂⟩ := witness
    have sub : A.free (S.erase f) ⊆ A.free S := by
      intro a ha
      obtain ⟨ht,nt⟩ := mem_sdiff.mp ha
      obtain ⟨ea,ends⟩ := mem_filter.mp ht
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ea, ends.imp (fun x => erase_subset f S x) (fun x => erase_subset f S x)⟩,nt⟩
    have lt := card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨e,h₁,h₂⟩)
    have out' : ∃ g ∈ faces L, g ∉ S.erase f := by
      obtain ⟨g,hg,ng⟩ := out
      exact ⟨g,hg,fun a => ng (erase_subset f S a)⟩
    have b := ih (S.erase f) (erase_ssubset hf) (Subset.trans (erase_subset f S) hs) out'
    have hcard := card_erase_add_one hf
    omega

/-- The number of tokens landing in a proper set plus its area is bounded by the
number of dual edges touching the set. -/
theorem Field.capacity (hs : S ⊆ faces L) (out : ∃ f ∈ faces L, f ∉ S) :
    ((verts L).filter (fun v => A.token v ∈ S)).card + S.card ≤ (touch L S).card := by
  let T := (verts L).filter (fun v => A.token v ∈ S)
  have sub : T ⊆ verts L := filter_subset _ _
  have inTouch : T.image A.pick ⊆ touch L S := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    have hv' := sub hv
    refine mem_filter.mpr ⟨sides_subset hv' (A.incident v hv'), ?_⟩
    have t := (mem_filter.mp hv).2
    rcases A.endpoint v hv' with eq | eq
    · exact Or.inl (eq ▸ t)
    · exact Or.inr (eq ▸ t)
  have dis : Disjoint (T.image A.pick) (A.free S) := by
    apply disjoint_left.mpr
    intro e he h'
    exact (mem_sdiff.mp h').2 (image_mono A.pick sub he)
  have le := card_le_card (union_subset inTouch (show A.free S ⊆ touch L S from sdiff_subset))
  rw [card_union_of_disjoint dis, card_image_of_injOn (A.inj.mono sub)] at le
  exact le_trans (Nat.add_le_add_left (A.free_bound hs out) _) le

end OeisA402155

/-! ## Threshold -/

/-! The discrete maximum principle. For a low set of an integer function,
every touching edge contributes at least two. Equality prohibits steep steps. -/

namespace OeisA402155
open Finset
set_option autoImplicit false

def give (t : Site → Site) (v f : Site) : ℤ := if t v = f then 1 else 0
def tokens (L : ℕ) (p q : Site → Site) (f : Site) : ℤ :=
  ∑ v ∈ verts L, (give p v f + give q v f)

def pay (F : Site → ℤ) (f : Site) (e : Edge) : ℤ :=
  (if lo e = f then F (hi e) - F (lo e) + 1 else 0) +
  (if hi e = f then F (lo e) - F (hi e) + 1 else 0)

def localSum (L : ℕ) (F : Site → ℤ) (f : Site) : ℤ := ∑ e ∈ edges L, pay F f e
def lows (L : ℕ) (F : Site → ℤ) (t : ℤ) : Finset Site :=
  (faces L).filter (fun f => F f ≤ t)

def fee (S : Finset Site) (e : Edge) : ℤ :=
  if lo e ∈ S ∨ hi e ∈ S then 2 else 0

variable {L : ℕ} {S : Finset Site} {e : Edge}

theorem Field.sum_give (A : Field L) (S : Finset Site) :
    ∑ f ∈ S, ∑ v ∈ verts L, give A.token v f =
      (((verts L).filter (fun v => A.token v ∈ S)).card : ℤ) := by
  rw [sum_comm]
  unfold give
  simp only [sum_ite_eq, sum_boole]

theorem token_bound (A B : Field L) (hs : S ⊆ faces L)
    (out : ∃ f ∈ faces L, f ∉ S) :
    ∑ f ∈ S, (tokens L A.token B.token f + 2) ≤ 2 * ((touch L S).card : ℤ) := by
  simp only [tokens, sum_add_distrib, A.sum_give, B.sum_give, sum_const, nsmul_eq_mul]
  have a := A.capacity hs out
  have b := B.capacity hs out
  omega

theorem fee_sum (L : ℕ) (S : Finset Site) :
    ∑ e ∈ edges L, fee S e = 2 * ((touch L S).card : ℤ) := by
  unfold touch fee
  rw [← sum_boole, mul_sum]
  apply sum_congr rfl
  intro e _
  split <;> simp

theorem pay_sum (F : Site → ℤ) (S : Finset Site) (e : Edge) :
    ∑ f ∈ S, pay F f e =
    (if lo e ∈ S then F (hi e) - F (lo e) + 1 else 0) +
    (if hi e ∈ S then F (lo e) - F (hi e) + 1 else 0) := by
  simp only [pay, sum_add_distrib, sum_ite_eq]

theorem low_step (F : Site → ℤ) (t : ℤ) (he : e ∈ edges L) :
    fee (lows L F t) e ≤ ∑ f ∈ lows L F t, pay F f e := by
  obtain ⟨a,b⟩ := mem_edges.mp he
  rw [pay_sum]
  simp only [fee, lows, mem_filter, a, b, true_and]
  split_ifs <;> omega

theorem low_equal (A B : Field L) (F : Site → ℤ)
    (ineq : ∀ f ∈ faces L, localSum L F f ≤ tokens L A.token B.token f + 2)
    (t : ℤ) (out : ∃ f ∈ faces L, t < F f) (he : e ∈ edges L) :
    fee (lows L F t) e = ∑ f ∈ lows L F t, pay F f e := by
  let S := lows L F t
  have hs : S ⊆ faces L := filter_subset _ _
  obtain ⟨a,ha,fa⟩ := out
  have miss : ∃ f ∈ faces L, f ∉ S := ⟨a,ha,fun m => (not_le_of_gt fa) (mem_filter.mp m).2⟩
  have le : ∑ e ∈ edges L, (∑ f ∈ S, pay F f e) ≤ ∑ e ∈ edges L, fee S e := by
    rw [sum_comm, fee_sum]
    exact (sum_le_sum (fun f hf => ineq f (hs hf))).trans (token_bound A B hs miss)
  have pt : ∀ a ∈ edges L, fee S a ≤ ∑ f ∈ S, pay F f a :=
    fun _ ha => low_step F t ha
  exact (sum_eq_sum_iff_of_le pt).mp (le_antisymm (sum_le_sum pt) le) e he

/-- Integer heights with the given local token bound are 1-Lipschitz. -/
theorem unit_step (A B : Field L) (F : Site → ℤ)
    (ineq : ∀ f ∈ faces L, localSum L F f ≤ tokens L A.token B.token f + 2)
    (he : e ∈ edges L) : |F (hi e) - F (lo e)| ≤ 1 := by
  obtain ⟨a,b⟩ := mem_edges.mp he
  rcases lt_trichotomy (F (lo e)) (F (hi e)) with d | d | d
  · have eq := low_equal A B F ineq (F (lo e)) ⟨hi e,b,d⟩ he
    rw [pay_sum] at eq
    simp only [fee, lows, mem_filter, a, b, le_refl, not_le_of_gt d, true_and, or_false,
      if_true, if_false] at eq
    rw [abs_le]; constructor <;> omega
  · rw [d, sub_self, abs_zero]; omega
  · have eq := low_equal A B F ineq (F (hi e)) ⟨lo e,a,d⟩ he
    rw [pay_sum] at eq
    simp only [fee, lows, mem_filter, a, b, le_refl, not_le_of_gt d, true_and, or_true,
      if_true, if_false] at eq
    rw [abs_le]; constructor <;> omega

end OeisA402155

/-! ## Fields -/

/-! Realize both last-departure fields on the finite grid. At an unused vertex
the previous arrow would point west, or east in the reflected walk. -/

namespace OeisA402155
open Finset
set_option autoImplicit false

def mirror (v : Site) : Site := (-v.1,v.2)

def orderKey (L : ℕ) (h : Hist) (v : Site) : ℤ :=
  if v ∈ h then -(h.idxOf v : ℤ) else -(h.length : ℤ)-1-(v.1+L)

variable {L N : ℕ} {h : Hist} {xs : List ℤ} {v w : Site}

theorem mirror_in (hv : v ∈ verts L) : mirror v ∈ verts L := by
  simp only [mem_verts, mirror] at *
  omega

theorem Run.rank_lt (r : Run N 0 src h xs) (hv : v ∈ verts L) (hw : w ∈ verts L)
    (eq : tip v (h.count v) = w) : orderKey L h v < orderKey L h w := by
  have a := mem_verts.mp hv
  have b := mem_verts.mp hw
  unfold orderKey
  by_cases e : v ∈ h
  · have fin := r.last v e
    dsimp only at fin
    rw [eq] at fin
    have lt : h.idxOf w < h.idxOf v := by omega
    have t := List.idxOf_le_length (l := h) (a := v)
    have ew : w ∈ h := List.idxOf_lt_length_iff.mp (by omega)
    rw [if_pos e, if_pos ew]
    omega
  · rw [if_neg e]
    rw [List.count_eq_zero_of_not_mem e, tip_zero] at eq
    have t := List.idxOf_le_length (l := h) (a := w)
    have x := congrArg Prod.fst eq
    dsimp only at x
    split <;> omega

def edgeP (v : Site) (k : ℕ) : Edge :=
  match k with
  | 0 => leftEdge v
  | 1 => lowerEdge v
  | 2 => rightEdge v
  | _ => upperEdge v

def edgeQ (v : Site) (k : ℕ) : Edge :=
  match k with
  | 0 => rightEdge v
  | 1 => lowerEdge v
  | 2 => leftEdge v
  | _ => upperEdge v

def placeP (v : Site) (k : ℕ) : Site :=
  match k with
  | 0 => sw v
  | 1 => se v
  | 2 => ne v
  | _ => nw v

def placeQ (v : Site) (k : ℕ) : Site :=
  match k with
  | 0 => se v
  | 1 => sw v
  | 2 => nw v
  | _ => ne v

def tokP (h : Hist) (v : Site) : Site := placeP v (h.count v % 4)
def tokQ (h : Hist) (v : Site) : Site := placeQ v (h.count (mirror v) % 4)

theorem adjacent (hv : v ∈ verts L) (hw : w ∈ verts L) (neq : v ≠ w) :
    (leftEdge v ∈ sides w → (v.1-1,v.2) = w) ∧
    (lowerEdge v ∈ sides w → (v.1,v.2-1) = w) ∧
    (rightEdge v ∈ sides w → (v.1+1,v.2) = w) ∧
    (upperEdge v ∈ sides w → (v.1,v.2+1) = w) := by
  obtain ⟨a,b⟩ := v
  obtain ⟨c,d⟩ := w
  simp only [mem_verts, Ne, Prod.mk.injEq] at hv hw neq
  simp [mem_sides, leftEdge, lowerEdge, rightEdge, upperEdge, sw, se, nw]
  omega

theorem adjacentP (hv : v ∈ verts L) (hw : w ∈ verts L) (neq : v ≠ w) (k : ℕ)
    (side : edgeP v (k%4) ∈ sides w) : tip v k = w := by
  obtain ⟨a,b,c,d⟩ := adjacent hv hw neq
  have e : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases e with e | e | e | e <;>
    simp [tip, move, Nat.add_mod, edgeP, e] at side ⊢
  · exact a side
  · exact b side
  · exact c side
  · exact d side

theorem adjacentQ (hv : v ∈ verts L) (hw : w ∈ verts L) (neq : v ≠ w) (k : ℕ)
    (side : edgeQ v (k%4) ∈ sides w) : tip (mirror v) k = mirror w := by
  obtain ⟨a,b,c,d⟩ := adjacent hv hw neq
  have e : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases e with e | e | e | e <;>
    simp [tip, move, Nat.add_mod, edgeQ, e] at side ⊢
  · rw [← c side]; simp [mirror]; omega
  · rw [← b side]; rfl
  · rw [← a side]; simp [mirror]; omega
  · rw [← d side]; rfl

def fieldP (L : ℕ) (r : Run N 0 src h xs) : Field L where
  pick := fun v => edgeP v (h.count v % 4)
  token := tokP h
  rank := orderKey L h
  incident := by
    intro v _
    unfold edgeP
    split <;> simp [mem_sides]
  endpoint := by
    intro v hv
    have yy : v.2 - 1 + 1 = v.2 := by have := mem_verts.mp hv; omega
    unfold tokP placeP edgeP
    split <;> simp [lo, hi, leftEdge, lowerEdge, rightEdge, upperEdge, sw, se, ne, nw, yy]
  inc := by
    intro v hv w hw neq side
    exact r.rank_lt hv hw (adjacentP hv hw neq _ side)

def fieldQ (L : ℕ) (r : Run N 0 src h xs) : Field L where
  pick := fun v => edgeQ v (h.count (mirror v) % 4)
  token := tokQ h
  rank := fun v => orderKey L h (mirror v)
  incident := by
    intro v _
    unfold edgeQ
    split <;> simp [mem_sides]
  endpoint := by
    intro v hv
    have yy : v.2 - 1 + 1 = v.2 := by have := mem_verts.mp hv; omega
    unfold tokQ placeQ edgeQ
    split <;> simp [lo, hi, leftEdge, lowerEdge, rightEdge, upperEdge, sw, se, ne, nw, yy]
  inc := by
    intro v hv w hw neq side
    exact r.rank_lt (mirror_in hv) (mirror_in hw) (adjacentQ hv hw neq _ side)

end OeisA402155

/-! ## Tokens -/

/-! The local token identities. The four coefficients are the numbers of tokens
from one vertex directed into each of the four neighboring squares. -/

namespace OeisA402155
open Finset
set_option autoImplicit false

def residue (k i : ℕ) : ℤ := if k % 4 = i then 1 else 0

theorem slotsP (h : Hist) (v f : Site) :
    give (tokP h) v f =
    (if se v = f then residue (h.count v) 1 else 0) +
    (if sw v = f then residue (h.count v) 0 else 0) +
    (if ne v = f then residue (h.count v) 2 else 0) +
    (if nw v = f then residue (h.count v) 3 else 0) := by
  have e : h.count v % 4 = 0 ∨ h.count v % 4 = 1 ∨
      h.count v % 4 = 2 ∨ h.count v % 4 = 3 := by omega
  rcases e with e | e | e | e <;> simp [give, tokP, placeP, residue, e]

theorem slotsQ (h : Hist) (v f : Site) :
    give (tokQ h) v f =
    (if se v = f then residue (h.count (mirror v)) 0 else 0) +
    (if sw v = f then residue (h.count (mirror v)) 1 else 0) +
    (if ne v = f then residue (h.count (mirror v)) 3 else 0) +
    (if nw v = f then residue (h.count (mirror v)) 2 else 0) := by
  have e : h.count (mirror v) % 4 = 0 ∨ h.count (mirror v) % 4 = 1 ∨
      h.count (mirror v) % 4 = 2 ∨ h.count (mirror v) % 4 = 3 := by omega
  rcases e with e | e | e | e <;> simp [give, tokQ, placeQ, residue, e]

def bse (h : Hist) (v : Site) : ℤ := 1 + ds h v.1 v.2 - de h v.1 v.2
def bsw (h : Hist) (v : Site) : ℤ := 1 + dw h v.1 v.2 - ds h v.1 v.2
def bne (h : Hist) (v : Site) : ℤ := de h v.1 v.2 - dn h v.1 v.2
def bnw (h : Hist) (v : Site) : ℤ := dn h v.1 v.2 - dw h v.1 v.2

theorem four_slots (h : Hist) (v : Site) :
    residue (h.count v) 1 + residue (h.count (mirror v)) 0 = bse h v ∧
    residue (h.count v) 0 + residue (h.count (mirror v)) 1 = bsw h v ∧
    residue (h.count v) 2 + residue (h.count (mirror v)) 3 = bne h v ∧
    residue (h.count v) 3 + residue (h.count (mirror v)) 2 = bnw h v := by
  obtain ⟨x,y⟩ := v
  simp only [residue, bse, bsw, bne, bnw, ds, de, dn, dw, south, east, north, west, mirror]
  repeat' apply And.intro
  all_goals split_ifs <;> omega

theorem group_four (a b c d e f g j : ℤ) :
    (a+b+c+d) + (e+f+g+j) = (a+e)+(b+f)+(c+g)+(d+j) := by ring

theorem from_vertex (h : Hist) (v f : Site) :
    give (tokP h) v f + give (tokQ h) v f =
    (if se v = f then bse h v else 0) +
    (if sw v = f then bsw h v else 0) +
    (if ne v = f then bne h v else 0) +
    (if nw v = f then bnw h v else 0) := by
  obtain ⟨a,b,c,d⟩ := four_slots h v
  rw [slotsP, slotsQ, group_four]
  simp only [ite_add_ite, a, b, c, d, add_zero]

theorem token_formula (h : Hist) (L : ℕ) (x : ℤ) (j : ℕ) :
    tokens L (tokP h) (tokQ h) (x,j) =
      (if (x,j+1) ∈ verts L then bse h (x,j+1) else 0) +
      (if (x+1,j+1) ∈ verts L then bsw h (x+1,j+1) else 0) +
      (if (x,j) ∈ verts L then bne h (x,j) else 0) +
      (if (x+1,j) ∈ verts L then bnw h (x+1,j) else 0) := by
  have localEq : ∀ v ∈ verts L, give (tokP h) v (x,j) + give (tokQ h) v (x,j) =
      (if v = (x,j+1) then bse h v else 0) +
      (if v = (x+1,j+1) then bsw h v else 0) +
      (if v = (x,j) then bne h v else 0) +
      (if v = (x+1,j) then bnw h v else 0) := by
    rintro ⟨a,b⟩ hv
    have hb : 0 < b := (mem_verts.mp hv).2.2.1
    have ex : a - 1 = x ↔ a = x + 1 := by omega
    have ey : b - 1 = j ↔ b = j + 1 := by omega
    rw [from_vertex]
    simp only [se, sw, ne, nw, Prod.mk.injEq, ex, ey]
  unfold tokens
  rw [sum_congr rfl localEq]
  simp only [sum_add_distrib, sum_ite_eq']

end OeisA402155

/-! ## Local -/

/-! Evaluate the two local sums on the finite grid, including the bottom row
and all four corners. -/

namespace OeisA402155
open Finset
set_option autoImplicit false

def fromLo (F : Site → ℤ) (e : Edge) : ℤ := F (hi e) - F (lo e) + 1
def fromHi (F : Site → ℤ) (e : Edge) : ℤ := F (lo e) - F (hi e) + 1

theorem four_prices (F : Site → ℤ) (x : ℤ) (j : ℕ) (e : Edge) :
    pay F (x,j) e =
      (if e = ((x-1,j),true) then fromHi F e else 0) +
      (if e = ((x,j),true) then fromLo F e else 0) +
      (if e = ((x,j),false) then fromLo F e else 0) +
      (if e = ((x,j-1),false) then (if j = 0 then 0 else fromHi F e) else 0) := by
  obtain ⟨⟨a,b⟩,z⟩ := e
  have ex : a + 1 = x ↔ a = x - 1 := by omega
  cases z with
  | true => simp [pay, fromLo, fromHi, lo, hi, ex, add_comm]
  | false =>
    by_cases hj : j = 0
    · subst j; simp [pay, fromLo, lo, hi]
    · have ey : b + 1 = j ↔ b = j - 1 := by omega
      simp [pay, fromLo, fromHi, lo, hi, hj, ey]

variable {N L : ℕ} {h : Hist} {xs : List ℤ} {x : ℤ} {j : ℕ}

theorem price_formula (F : Site → ℤ) (hf : (x,j) ∈ faces L) :
    localSum L F (x,j) =
      (if -(L:ℤ) < x then F (x-1,j) - F (x,j) + 1 else 0) +
      (if x+1 < (L:ℤ) then F (x+1,j) - F (x,j) + 1 else 0) +
      (if j < L then F (x,j+1) - F (x,j) + 1 else 0) +
      (if j = 0 then 0 else F (x,j-1) - F (x,j) + 1) := by
  have hb := mem_faces.mp hf
  dsimp only at hb
  have a : ((x-1,j),true) ∈ edges L ↔ -(L:ℤ) < x := by simp [lo, hi]; omega
  have b : ((x,j),true) ∈ edges L ↔ x+1 < (L:ℤ) := by simp [lo, hi]; omega
  have c : ((x,j),false) ∈ edges L ↔ j < L := by simp [lo, hi]; omega
  have d : ((x,j-1),false) ∈ edges L ↔ j-1+1 ≤ L := by simp [lo, hi]; omega
  unfold localSum
  simp only [four_prices, sum_add_distrib, sum_ite_eq', a, b, c, d, fromHi, fromLo]
  by_cases hj : j = 0
  · simp [lo, hi, hj]
  · have h₁ : j-1+1 = j := by omega
    simp [lo, hi, hj, h₁, hb.2.2]


theorem Run.absent (r : Run N 0 src h xs) (b : Within h L) (x : ℤ) (j : ℕ)
    (miss : (x,j) ∉ verts L) :
    ds h x j = 0 ∧ de h x j = 0 ∧ dn h x j = 0 ∧ dw h x j = 0 := by
  by_cases hj : j = 0
  · subst j
    simp [ds, de, dn, dw, south, west, north, east, r.floor_zero]
  · apply b.none
    simp only [mem_verts] at miss
    omega

theorem Run.tokens_at (r : Run N 0 src h xs) (b : Within h L) (x : ℤ) (j : ℕ) :
    tokens L (tokP h) (tokQ h) (x,j) =
      (if (x,j+1) ∈ verts L then (1:ℤ) else 0) +
      (if (x+1,j+1) ∈ verts L then (1:ℤ) else 0) +
      V h x j - V h (x+1) j - K h x (j+1) + K h x j := by
  have a : (if (x,j+1) ∈ verts L then bse h (x,j+1) else 0) =
      (if (x,j+1) ∈ verts L then (1:ℤ) else 0) + ds h x (j+1) - de h x (j+1) := by
    split
    · rfl
    · rename_i m
      obtain ⟨u,v,_⟩ := r.absent b _ _ m
      rw [u,v]; ring
  have c : (if (x+1,j+1) ∈ verts L then bsw h (x+1,j+1) else 0) =
      (if (x+1,j+1) ∈ verts L then (1:ℤ) else 0) + dw h (x+1) (j+1) - ds h (x+1) (j+1) := by
    split
    · rfl
    · rename_i m
      obtain ⟨u,_,_,v⟩ := r.absent b _ _ m
      rw [u,v]; ring
  have d : (if (x,j) ∈ verts L then bne h (x,j) else 0) =
      de h x j - dn h x j := by
    split
    · rfl
    · rename_i m
      obtain ⟨_,u,v,_⟩ := r.absent b _ _ m
      rw [u,v]; ring
  have e : (if (x+1,j) ∈ verts L then bnw h (x+1,j) else 0) =
      dn h (x+1) j - dw h (x+1) j := by
    split
    · rfl
    · rename_i m
      obtain ⟨_,_,u,v⟩ := r.absent b _ _ m
      rw [u,v]; ring
  rw [token_formula, a, c, d, e]
  unfold V K
  ring

theorem Run.price_at (r : Run N 0 src h xs) (b : Within h L) (hf : (x,j) ∈ faces L) :
    localSum L (H h L) (x,j) =
      (if -(L:ℤ) < x then (1:ℤ) else 0) + (if x+1 < (L:ℤ) then (1:ℤ) else 0) +
      (if j < L then (2:ℤ) else 0) +
      V h x j - V h (x+1) j - K h x (j+1) + K h x j := by
  have hb := mem_faces.mp hf
  dsimp only at hb
  have a : (if -(L:ℤ) < x then H h L (x-1,j) - H h L (x,j) + 1 else 0) =
      (if -(L:ℤ) < x then (1:ℤ) else 0) + V h x j := by
    split
    · rw [r.horizontal b]; ring
    · rw [V, (b.none x (j+1) (by omega)).1, (b.none x j (by omega)).2.2.1]; ring
  have c : (if x+1 < (L:ℤ) then H h L (x+1,j) - H h L (x,j) + 1 else 0) =
      (if x+1 < (L:ℤ) then (1:ℤ) else 0) - V h (x+1) j := by
    split
    · have g := r.horizontal b (x+1) j
      rw [add_sub_cancel_right] at g
      linarith
    · rw [V, (b.none (x+1) (j+1) (by omega)).1, (b.none (x+1) j (by omega)).2.2.1]; ring
  have d : (if j < L then H h L (x,j+1) - H h L (x,j) + 1 else 0) =
      (if j < L then (2:ℤ) else 0) - K h x (j+1) := by
    split
    · rw [vertical]; ring
    · rw [K, (b.none x (j+1) (by omega)).2.1, (b.none (x+1) (j+1) (by omega)).2.2.2]; ring
  have e : (if j = 0 then 0 else H h L (x,j-1) - H h L (x,j) + 1) = K h x j := by
    cases j with
    | zero => simp [K, de, dw, east, west, r.floor_zero]
    | succ j =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      linarith [vertical h L x j]
  rw [price_formula _ hf, a, c, d, e]; ring

theorem Run.local_bound (r : Run N 0 src h xs) (b : Within h L) :
    ∀ f ∈ faces L, localSum L (H h L) f ≤ tokens L (tokP h) (tokQ h) f + 2 := by
  rintro ⟨x,j⟩ hf
  rw [r.price_at b hf, r.tokens_at b]
  simp only [mem_verts, mem_faces] at *
  split_ifs <;> omega

theorem Run.unit (r : Run N 0 src h xs) (b : Within h L) {e : Edge} (he : e ∈ edges L) :
    |H h L (hi e) - H h L (lo e)| ≤ 1 :=
  unit_step (fieldP L r) (fieldQ L r) (H h L) (r.local_bound b) he

end OeisA402155

/-! ## Main -/

/-! The exact statement from FormalConjectures/OEIS/402155.lean. -/

namespace OeisA402155
set_option autoImplicit false

theorem Run.discrepancy {N : ℕ} {h : Hist} {xs : List ℤ} (r : Run N 0 src h xs)
    (m : ℤ) : |(xs.count m : ℤ) - (xs.count (-m) : ℤ)| ≤ 1 := by
  obtain ⟨L,b,h₁,h₂⟩ := enclose h m
  have he : ((m-1,0),true) ∈ edges L := by simp [lo,hi]; omega
  have le := r.unit b he
  simp only [lo, hi, if_true, sub_add_cancel] at le
  rw [← r.bottom, ← r.horizontal b, abs_sub_comm]
  exact le

/-- Ferudun's first counting conjecture. -/
theorem opposite_landing_counts (N : ℕ) (m : ℤ) :
    ∃ xs : List ℤ, landings N = some xs ∧
      |(xs.count m : ℤ) - (xs.count (-m) : ℤ)| ≤ 1 := by
  obtain ⟨xs,h,hx,r⟩ := complete N
  exact ⟨xs,hx,r.discrepancy m⟩

end OeisA402155

/-! ## Tails -/

/-! The vertical-edge bound gives a row-by-row sign comparison at every cut.
Telescoping yields all tail inequalities, including the second conjecture. -/

namespace OeisA402155
open Finset
set_option autoImplicit false

variable {N L : ℕ} {h : Hist} {xs : List ℤ}

theorem Run.cut_bound (r : Run N 0 src h xs) (x : ℤ) (j : ℕ) :
    0 ≤ K h x (j+1) ∧ K h x (j+1) ≤ 2 := by
  obtain ⟨L,b,_,g⟩ := enclose h ((x.natAbs:ℤ) + j + 1)
  have he : ((x,j),false) ∈ edges L := by simp [lo, hi]; omega
  have le := abs_le.mp (r.unit b he)
  simp [hi, lo, vertical] at le
  omega

/-- Ferudun's row quantity in the notes on A402155, Section 2.7. -/
def rowFlux (h : Hist) (y : ℕ) : ℤ :=
  east h 0 y - west h 0 y + east h (-1) y - west h 1 y

theorem Run.row_bound (r : Run N 0 src h xs) (y : ℕ) (hy : 1 ≤ y) :
    rowFlux h y ∈ ({0,1,2} : Finset ℤ) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show y ≠ 0 by omega)
  have le := r.cut_bound 0 j
  simp [K, de, dw] at le
  simp [rowFlux]
  omega

theorem completed_row_bound (N : ℕ) :
    ∃ xs h, landings N = some xs ∧ Run N 0 src h xs ∧
    ∀ y : ℕ, 1 ≤ y → rowFlux h y ∈ ({0,1,2} : Finset ℤ) := by
  obtain ⟨xs,h,e,r⟩ := complete N
  exact ⟨xs,h,e,r,r.row_bound⟩

def excess (xs : List ℤ) (k : ℤ) : ℤ :=
  ((xs.filter (fun x => decide (k ≤ x))).length : ℤ) -
  ((xs.filter (fun x => decide (x ≤ -k))).length : ℤ)

theorem excess_step (xs : List ℤ) (k : ℤ) :
    excess xs k = excess xs (k+1) + (xs.count k : ℤ) - xs.count (-k) := by
  induction xs with
  | nil => simp [excess]
  | cons x xs ih =>
    unfold excess at *
    simp only [List.filter_cons, decide_eq_true_eq, count_cons_eq]
    split_ifs <;> (try simp only [List.length_cons]) <;> omega

theorem Run.in_bounds (r : Run N 0 src h xs) (b : Within h L) (x : ℤ) (hx : x ∈ xs) :
    -(L:ℤ) < x ∧ x < L := by
  have pos := List.count_pos_iff.mpr hx
  by_contra e
  have z := r.hits x
  rw [south, b.empty x 1 (by omega)] at z
  omega

theorem Run.excess_wall (r : Run N 0 src h xs) (b : Within h L) : excess xs L = 0 := by
  have a : xs.filter (fun x => decide ((L:ℤ) ≤ x)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have := r.in_bounds b x hx
    simp; omega
  have c : xs.filter (fun x => decide (x ≤ -(L:ℤ))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have := r.in_bounds b x hx
    simp; omega
  simp [excess, a, c]

theorem Run.excess_eq (r : Run N 0 src h xs) (b : Within h L) (k : ℤ) (hk : k ≤ L) :
    excess xs k = H h L (k-1,0) := by
  have step : ∀ j : ℕ, excess xs ((L:ℤ) - j) = H h L ((L:ℤ) - j - 1,0) := by
    intro j
    induction j with
    | zero => simp [r.excess_wall b, b.wall ((L:ℤ)-1) (by omega)]
    | succ j ih =>
      let m : ℤ := (L:ℤ) - (j+1:ℕ)
      have em : m + 1 = (L:ℤ) - j := by unfold m; omega
      have g := r.horizontal b m 0
      rw [r.bottom] at g
      change excess xs m = H h L (m-1,0)
      rw [excess_step, em, ih, show (L:ℤ) - j - 1 = m by omega]
      omega
  simpa only [show (L:ℤ) - (((L:ℤ)-k).toNat:ℤ) = k by omega] using step ((L:ℤ)-k).toNat

theorem Run.tail (r : Run N 0 src h xs) (k : ℤ) :
    (xs.filter (fun x => decide (x ≤ -k))).length ≤
      (xs.filter (fun x => decide (k ≤ x))).length := by
  obtain ⟨L,b,_,g⟩ := enclose h k
  have a : 0 ≤ primitive h (k-1) L := sum_nonneg (fun j _ => (r.cut_bound (k-1) j).1)
  have e := r.excess_eq b k (by omega)
  have z : primitive h (k-1) 0 = 0 := by simp [primitive]
  simp only [excess, H, z] at e
  omega

theorem tail_comparison (N : ℕ) :
    ∃ xs, landings N = some xs ∧ ∀ k : ℤ,
      (xs.filter (fun x => decide (x ≤ -k))).length ≤
      (xs.filter (fun x => decide (k ≤ x))).length := by
  obtain ⟨xs,_,e,r⟩ := complete N
  exact ⟨xs,e,r.tail⟩

/-- Ferudun's second counting conjecture. -/
theorem sign_balance (N : ℕ) :
    ∃ xs, landings N = some xs ∧
      (xs.filter (fun x => decide (x < 0))).length ≤
      (xs.filter (fun x => decide (0 < x))).length := by
  obtain ⟨xs,_,e,r⟩ := complete N
  refine ⟨xs,e,?_⟩
  have l : (fun x : ℤ => decide (x < 0)) = (fun x => decide (x ≤ -1)) := by
    funext x; simp; omega
  have g : (fun x : ℤ => decide (0 < x)) = (fun x => decide (1 ≤ x)) := by
    funext x; simp; omega
  rw [l,g]
  exact r.tail 1

end OeisA402155

/-! ## Prefixes -/

/-! The lists returned on successful runs are consistent prefixes, even when
their fuel budgets differ. This connects membership to the original sequence a. -/

namespace OeisA402155
set_option autoImplicit false

theorem simulate_take {i j n N : ℕ} {p : Site} {h : Hist} {xs ys : List ℤ}
    (le : n ≤ N) (hx : simulate i n p h = some xs) (hy : simulate j N p h = some ys) :
    ys.take n = xs := by
  induction i generalizing j n N p h xs ys with
  | zero =>
    cases n with
    | zero => simp [simulate] at hx; simp [hx]
    | succ n => simp [simulate] at hx
  | succ i ih =>
    cases n with
    | zero => simp [simulate] at hx; simp [hx]
    | succ n =>
      cases N with
      | zero => omega
      | succ N =>
        cases j with
        | zero => simp [simulate] at hy
        | succ j =>
          rw [simulate] at hx hy
          by_cases e : (move p (h.count p)).2 = 0
          · rw [if_pos e] at hx hy
            obtain ⟨xs',x,rfl⟩ := Option.map_eq_some_iff.mp hx
            obtain ⟨ys',y,rfl⟩ := Option.map_eq_some_iff.mp hy
            rw [List.take_succ_cons, ih (by omega) x y]
          · rw [if_neg e] at hx hy
            exact ih le hx hy

variable {N n : ℕ} {xs : List ℤ} {m : ℤ}

theorem landings_take (eq : landings N = some xs) (le : n ≤ N) :
    landings n = some (xs.take n) := by
  obtain ⟨ys,_,e,_⟩ := complete n
  have a := simulate_take le e eq
  rw [a,e]

theorem landing_length (eq : landings N = some xs) : xs.length = N := by
  obtain ⟨ys,_,e,r⟩ := complete N
  rw [eq] at e
  cases e
  simpa using r.counted

theorem term_at (eq : landings N = some xs) (le : n ≤ N) :
    a n = (xs.take n).getLast? := by
  rw [a, landings_take eq le]
  rfl

theorem mem_terms (eq : landings N = some xs) :
    m ∈ xs ↔ ∃ n : ℕ, n ≤ N ∧ a n = some m := by
  constructor
  · intro hm
    obtain ⟨u,v,hv⟩ := List.append_of_mem hm
    have ex : xs = (u ++ [m]) ++ v := by simp [hv]
    have le : (u ++ [m]).length ≤ N := by
      rw [← landing_length eq, ex]
      simp
    refine ⟨_, le, ?_⟩
    rw [term_at eq le, ex, List.take_left, List.getLast?_concat]
  · rintro ⟨i,hi,hm⟩
    rw [term_at eq hi] at hm
    obtain ⟨u,hu⟩ := List.getLast?_eq_some_iff.mp hm
    exact List.mem_of_mem_take (show m ∈ xs.take i by simp [hu])

end OeisA402155

/-! ## First -/

/-! A completed history has no gap in its visited positive columns. Every negative
integer eventually occurs, and the tail comparison forces the positive counterpart
to have occurred first. -/

namespace OeisA402155
set_option autoImplicit false

variable {N n : ℕ} {p : Site} {h : Hist} {xs : List ℤ} {k : ℤ}

theorem step_right (p : Site) (h : Hist) : (go p h).1 ≤ p.1 + 1 := by
  unfold go move
  split <;> simp; omega

/-- A walk cannot get past a vertical line without departing from it. -/
theorem Run.barrier (r : Run N n p h xs) (hk : 0 < k)
    (clear : ∀ v ∈ h, v.1 ≠ k) : p.1 ≤ k ∧ ∀ v ∈ h, v.1 < k := by
  induction r with
  | start => simp; omega
  | @more n p h xs r hm ih | @hit n p h xs r hm ih =>
    obtain ⟨a,b⟩ := ih (fun v hv => clear v (List.mem_cons_of_mem _ hv))
    have ne := clear _ (List.mem_cons_self (a := p) (l := h))
    have lt : p.1 < k := by omega
    constructor
    · have := step_right p h
      try dsimp [src]
      omega
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact lt
      · exact b v hv

theorem Run.column (r : Run N 0 src h xs) (hk : 0 < k) (j : ℕ)
    (hv : (k,j+1) ∈ h) : k ∈ xs := by
  induction j with
  | zero =>
    apply List.count_pos_iff.mp
    have pos := List.count_pos_iff.mpr hv
    change 0 < h.count (k,1) at pos
    have g := r.hits k
    unfold south at g
    omega
  | succ j ih =>
    have arc := r.arcs (k,j+1+1) 0 (List.count_pos_iff.mpr hv)
    change (k,j+1) ∈ h ∨ (k,j+1) = src ∨ j+1 = 0 at arc
    have ne : (k,j+1) ≠ src := by simp [src]; omega
    exact ih (arc.resolve_right (by simp [ne]))

theorem Run.no_gap (r : Run N 0 src h xs) (hk : 0 < k) {m : ℤ} (hm : m ∈ xs)
    (le : k ≤ m) : k ∈ xs := by
  have pos := List.count_pos_iff.mpr hm
  have e := r.hits m
  unfold south at e
  have visit : (m,1) ∈ h := List.count_pos_iff.mp (by omega)
  by_contra miss
  have clear : ∀ v ∈ h, v.1 ≠ k := by
    rintro ⟨x,j⟩ hv eq
    change x = k at eq
    subst x
    cases j with
    | zero => exact Nat.lt_irrefl 0 (r.inside _ hv)
    | succ j => exact miss (r.column hk j hv)
  have contra := (r.barrier hk clear).2 _ visit
  change m < k at contra
  omega

theorem Run.positive_before (r : Run N 0 src h xs) (hk : 0 < k) (hm : -k ∈ xs) :
    k ∈ xs := by
  have t := r.tail k
  have seen : -k ∈ xs.filter (fun x => decide (x ≤ -k)) := List.mem_filter.mpr ⟨hm,by simp⟩
  have pos := List.length_pos_of_mem seen
  obtain ⟨m,mem⟩ := List.exists_mem_of_length_pos (lt_of_lt_of_le pos t)
  obtain ⟨a,b⟩ := List.mem_filter.mp mem
  exact r.no_gap hk a (of_decide_eq_true b)

theorem Run.left_visits (r : Run N 0 src h xs) (m t : ℕ) (le : 4^m * t ≤ N) :
    t ≤ h.count (-(m:ℤ),1) := by
  induction m generalizing t with
  | zero =>
    have g := r.conservation 0 0
    simp [west, east, north, south] at g
    simp at le ⊢
    omega
  | succ m ih =>
    rw [pow_succ, mul_assoc] at le
    have old := ih _ le
    have g := r.conservation (-((m+1:ℕ):ℤ)) 0
    rw [show -((m+1:ℕ):ℤ)+1 = -(m:ℤ) by omega] at g
    unfold west east north south at g
    simp only [zero_add] at g
    split at g <;> omega

theorem negative_occurs (k : ℤ) (hk : 0 < k) : ∃ n : ℕ, a n = some (-k) := by
  obtain ⟨xs,h,e,r⟩ := complete (4^k.toNat)
  have pos := r.left_visits k.toNat 1 (by simp)
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ k)] at pos
  have g := r.hits (-k)
  unfold south at g
  have mem : -k ∈ xs := List.count_pos_iff.mp (by omega)
  obtain ⟨n,_,hn⟩ := (mem_terms e).mp mem
  exact ⟨n,hn⟩

/-- Ferudun's third counting conjecture. Both first indices exist, are one-based,
and have the stated strict order in the sequence defined by the repository. -/
theorem first_appearance (k : ℤ) (hk : 0 < k) :
    ∃ i j : ℕ, 0 < i ∧ i < j ∧ a i = some k ∧ a j = some (-k) ∧
      (∀ n < i, a n ≠ some k) ∧ (∀ n < j, a n ≠ some (-k)) := by
  classical
  have n := negative_occurs k hk
  let j := Nat.find n
  have hj : a j = some (-k) := Nat.find_spec n
  obtain ⟨xs,h,e,r⟩ := complete j
  have mem : -k ∈ xs := (mem_terms e).mpr ⟨j,le_rfl,hj⟩
  obtain ⟨m,hm,eq⟩ := (mem_terms e).mp (r.positive_before hk mem)
  have lt : m < j := by
    have ne : m ≠ j := by
      intro em
      rw [em,hj] at eq
      have := Option.some.inj eq
      omega
    omega
  have p : ∃ i, a i = some k := ⟨m,eq⟩
  have hi := Nat.find_spec p
  have ipos : 0 < Nat.find p := by
    by_contra bad
    rw [show Nat.find p = 0 by omega] at hi
    simp [a, landings, simulate] at hi
  exact ⟨Nat.find p,j,ipos,lt_of_le_of_lt (Nat.find_min' p eq) lt,hi,hj,
    fun _ he => Nat.find_min p he, fun _ he => Nat.find_min n he⟩

end OeisA402155

