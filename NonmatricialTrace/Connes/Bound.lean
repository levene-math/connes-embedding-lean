/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module

public import Mathlib
public import NonmatricialTrace.Connes.UHF

@[expose] public section

/-!
Matrix-level bounds for the trace norm.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NonmatricialTrace.Connes

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [local instance] Matrix.instCStarAlgebra

/-- A square matrix is bounded above in the Loewner order by a scalar. -/
theorem exists_posSemidef_sub {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ∃ c : ℝ, 0 ≤ c ∧ ((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - Aᴴ * A).PosSemidef := by
  refine ⟨‖A‖ ^ 2, by positivity, ?_⟩
  have h := CStarAlgebra.star_mul_le_algebraMap_norm_sq A
  have h2 : (algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) (‖A‖ ^ 2) - star A * A).PosSemidef :=
    Matrix.le_iff.mp h
  convert h2 using 2
  simp [Algebra.algebraMap_eq_smul_one]
  rw [← Complex.ofReal_pow, Complex.coe_smul]

/-- `step n` as a unital star homomorphism. -/
noncomputable def stepHom (n : ℕ) : Mat n →⋆ₐ[ℂ] Mat (n + 1) where
  toFun := step n
  map_one' := step_one n
  map_mul' := step_mul n
  map_zero' := by simpa using step_add n 0 0
  map_add' := step_add n
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one, step_smul, step_one]
  map_star' := step_star n

theorem step_mono (n : ℕ) {x y : Mat n} (h : x ≤ y) : step n x ≤ step n y :=
  OrderHomClass.mono (stepHom n) h

theorem ntr_mono {d : ℕ} {x y : Matrix (Fin d) (Fin d) ℂ} (h : x ≤ y) :
    Challenge.ntr x ≤ Challenge.ntr y := by
  have h1 : (y - x).PosSemidef := Matrix.le_iff.mp h
  have h2 : 0 ≤ Challenge.ntr (y - x) := by
    unfold Challenge.ntr
    have hd : (0 : ℂ) ≤ (d : ℂ)⁻¹ := inv_nonneg.mpr (by exact_mod_cast Nat.zero_le d)
    exact mul_nonneg hd h1.trace_nonneg
  have h3 : Challenge.ntr (y - x) = Challenge.ntr y - Challenge.ntr x := by
    unfold Challenge.ntr; rw [Matrix.trace_sub]; ring
  rw [h3] at h2
  exact sub_nonneg.mp h2

/-- Conjugation bound for the normalised trace. -/
theorem ntr_conj_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (c : ℝ)
    (hA : star A * A ≤ (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    Challenge.ntr (star (A * B) * (A * B)) ≤ (c : ℂ) * Challenge.ntr (star B * B) := by
  have h1 : (((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) - star A * A).PosSemidef :=
    Matrix.le_iff.mp hA
  have h2 := h1.conjTranspose_mul_mul_same B
  have h3 : star (A * B) * (A * B) ≤ (c : ℂ) • (star B * B) := by
    rw [Matrix.le_iff]
    convert h2 using 1
    simp [star_mul, Matrix.mul_sub, Matrix.sub_mul, mul_assoc, Matrix.star_eq_conjTranspose]
  have := ntr_mono h3
  rwa [UHF0.ntr_smul] at this

end NonmatricialTrace.Connes
