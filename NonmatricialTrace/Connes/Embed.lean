/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module

public import Mathlib
public import NonmatricialTrace.Connes.Trace

@[expose] public section

/-!
The matrix algebras `M_{2^n}(ℂ)` inside `UHF0`, and inside `R` through the left regular representation.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NonmatricialTrace.Connes

open Filter Topology
open scoped ComplexOrder InnerProductSpace Matrix

/-- The sequence that is `0` below level `n`, equals `a` at level `n` and is compatible above. -/
def embSeq (n : ℕ) (a : Mat n) : (m : ℕ) → Mat m
  | 0 => if h : 0 = n then cast (congrArg Mat h.symm) a else 0
  | m + 1 => if h : m + 1 = n then cast (congrArg Mat h.symm) a
      else if m + 1 < n then 0 else step m (embSeq n a m)

theorem embSeq_self (n : ℕ) (a : Mat n) : embSeq n a n = a := by
  cases n <;> simp [embSeq]

theorem embSeq_of_lt (n : ℕ) (a : Mat n) {m : ℕ} (h : m < n) : embSeq n a m = 0 := by
  cases m with
  | zero => simp [embSeq, Nat.pos_iff_ne_zero.mp h |>.symm]
  | succ m => simp [embSeq, h.ne, h]

theorem embSeq_succ (n : ℕ) (a : Mat n) {m : ℕ} (h : n ≤ m) :
    embSeq n a (m + 1) = step m (embSeq n a m) := by
  have h1 : m + 1 ≠ n := by omega
  have h2 : ¬ m + 1 < n := by omega
  simp [embSeq, h1, h2]

theorem embSeq_mul (n : ℕ) (a b : Mat n) (m : ℕ) :
    embSeq n (a * b) m = embSeq n a m * embSeq n b m := by
  rcases lt_or_ge m n with h | h
  · simp [embSeq_of_lt n _ h]
  · induction m, h using Nat.le_induction with
    | base => simp [embSeq_self]
    | succ m hm ih =>
      rw [embSeq_succ n _ hm, embSeq_succ n _ hm, embSeq_succ n _ hm, ih, step_mul]

theorem embSeq_add (n : ℕ) (a b : Mat n) (m : ℕ) :
    embSeq n (a + b) m = embSeq n a m + embSeq n b m := by
  rcases lt_or_ge m n with h | h
  · simp [embSeq_of_lt n _ h]
  · induction m, h using Nat.le_induction with
    | base => simp [embSeq_self]
    | succ m hm ih =>
      rw [embSeq_succ n _ hm, embSeq_succ n _ hm, embSeq_succ n _ hm, ih, step_add]

theorem embSeq_smul (n : ℕ) (c : ℂ) (a : Mat n) (m : ℕ) :
    embSeq n (c • a) m = c • embSeq n a m := by
  rcases lt_or_ge m n with h | h
  · simp [embSeq_of_lt n _ h]
  · induction m, h using Nat.le_induction with
    | base => simp [embSeq_self]
    | succ m hm ih =>
      rw [embSeq_succ n _ hm, embSeq_succ n _ hm, ih, step_smul]

theorem embSeq_star (n : ℕ) (a : Mat n) (m : ℕ) :
    embSeq n (star a) m = star (embSeq n a m) := by
  rcases lt_or_ge m n with h | h
  · simp [embSeq_of_lt n _ h]
  · induction m, h using Nat.le_induction with
    | base => simp [embSeq_self]
    | succ m hm ih =>
      rw [embSeq_succ n _ hm, embSeq_succ n _ hm, ih, step_star]

theorem embSeq_zero (n : ℕ) (m : ℕ) : embSeq n 0 m = 0 := by
  simpa using embSeq_smul n 0 0 m

theorem embSeq_mem (n : ℕ) (a : Mat n) : embSeq n a ∈ UHF0 :=
  ⟨n, fun _m hm => embSeq_succ n a hm⟩

/-- `M_{2^n}(ℂ)` inside `UHF0`, as a non-unital `*`-algebra map. -/
def emb (n : ℕ) : Mat n →⋆ₙₐ[ℂ] UHF0 where
  toFun a := ⟨embSeq n a, embSeq_mem n a⟩
  map_smul' c a := Subtype.ext (funext fun m => embSeq_smul n c a m)
  map_zero' := Subtype.ext (funext fun m => embSeq_zero n m)
  map_add' a b := Subtype.ext (funext fun m => embSeq_add n a b m)
  map_mul' a b := Subtype.ext (funext fun m => embSeq_mul n a b m)
  map_star' a := Subtype.ext (funext fun m => embSeq_star n a m)

theorem emb_apply (n : ℕ) (a : Mat n) (m : ℕ) : (emb n a).1 m = embSeq n a m := rfl

/-- The trace of `emb n a` is the normalised trace of `a`. -/
theorem tr_emb (n : ℕ) (a : Mat n) : UHF0.tr (emb n a) = Challenge.ntr a := by
  have key : ∀ m, n ≤ m → Challenge.ntr ((emb n a).1 m) = Challenge.ntr a := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rw [emb_apply, embSeq_self]
    | succ m hm ih => rw [emb_apply, embSeq_succ n a hm, ntr_step, ← emb_apply, ih]
  refine tendsto_nhds_unique (UHF0.tendsto_tr (emb n a)) ?_
  exact tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨n, fun m hm => (key m hm).symm⟩)

end NonmatricialTrace.Connes
