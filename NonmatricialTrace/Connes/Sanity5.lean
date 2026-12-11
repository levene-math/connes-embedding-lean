/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module

public import Mathlib
public import NonmatricialTrace.Connes.Sanity4

@[expose] public section

/-!
Negative control for `IsII₁Factor`: `B(ℓ²(ℕ, E))` for a nonzero Hilbert space `E`.

The unilateral shift is an isometry that is not unitary, and a von Neumann algebra that contains one is
not a II_1 factor for any `τ`, by `not_isII1_of_proper_isometry`. For `E = ℂ` this is `B(ℓ²)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NonmatricialTrace.Connes

open Filter Topology
open scoped ComplexOrder InnerProductSpace ENNReal

section Shift

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The Hilbert space `ℓ²(ℕ, E)`. -/
abbrev L2N : Type := lp (fun _ : ℕ => E) 2

/-- A sequence moved one place to the right, with `0` in the first place. -/
def shiftSeq (f : ℕ → E) : ℕ → E
  | 0 => 0
  | n + 1 => f n

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
theorem memℓp_shiftSeq {f : ℕ → E} (hf : Memℓp f 2) : Memℓp (shiftSeq E f) 2 := by
  rw [memℓp_gen_iff (by simp)] at hf ⊢
  refine (summable_nat_add_iff 1).1 ?_
  simpa [shiftSeq] using hf

/-- The unilateral shift as a linear map. -/
noncomputable def shiftL : L2N E →ₗ[ℂ] L2N E where
  toFun f := ⟨shiftSeq E f.1, memℓp_shiftSeq E f.2⟩
  map_add' f g := by
    refine lp.ext (funext fun n => ?_)
    cases n with
    | zero =>
      show (0 : E) = shiftSeq E f 0 + shiftSeq E g 0
      simp [shiftSeq]
    | succ n => rfl
  map_smul' c f := by
    refine lp.ext (funext fun n => ?_)
    cases n with
    | zero =>
      show (0 : E) = c • shiftSeq E f 0
      simp [shiftSeq]
    | succ n => rfl

omit [CompleteSpace E] in
theorem shiftL_inner (f g : L2N E) : ⟪shiftL E f, shiftL E g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hs := lp.summable_inner (𝕜 := ℂ) (shiftL E f) (shiftL E g)
  rw [hs.tsum_eq_zero_add]
  simp [shiftL, shiftSeq]

/-- The unilateral shift on `ℓ²(ℕ, E)`. -/
noncomputable def shiftCLM : L2N E →L[ℂ] L2N E :=
  (LinearMap.isometryOfInner (shiftL E) (shiftL_inner E)).toContinuousLinearMap

theorem shift_adj_mul : star (shiftCLM E) * shiftCLM E = 1 := by
  refine ContinuousLinearMap.ext fun f => ext_inner_left ℂ fun y => ?_
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  simpa [shiftCLM] using shiftL_inner E y f

theorem shift_mul_adj_ne [Nontrivial E] : shiftCLM E * star (shiftCLM E) ≠ 1 := by
  intro h
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have h1 := congrArg (fun T => T (lp.single 2 0 e)) h
  have h2 : ((shiftCLM E (star (shiftCLM E) (lp.single 2 0 e))) : ℕ → E) 0 = 0 := by
    rfl
  simp only [mul_apply_eq_comp] at h1
  have h1' : shiftCLM E (star (shiftCLM E) (lp.single 2 0 e)) = lp.single 2 0 e := h1
  rw [h1', lp.coeFn_single, Pi.single_eq_same] at h2
  exact he h2

/-- `B(ℓ²(ℕ, E))` is not a II_1 factor for any `τ`. -/
theorem not_isII1_B_l2 [Nontrivial E] (τ : (topVN (L2N E)).toStarSubalgebra → ℂ) :
    ¬ IsII₁Factor (topVN (L2N E)) τ := by
  let s : (topVN (L2N E)).toStarSubalgebra := ⟨shiftCLM E, StarSubalgebra.mem_top⟩
  refine not_isII1_of_proper_isometry s ?_ ?_
  · exact Subtype.ext (by simpa using shift_adj_mul E)
  · intro h
    apply shift_mul_adj_ne E
    simpa using congrArg Subtype.val h

end Shift

/-- `B(ℓ²)` is not a II_1 factor for any `τ`. -/
theorem not_isII1_B_l2_ℂ (τ : (topVN (L2N ℂ)).toStarSubalgebra → ℂ) :
    ¬ IsII₁Factor (topVN (L2N ℂ)) τ :=
  not_isII1_B_l2 ℂ τ

end NonmatricialTrace.Connes
