/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module

public import Mathlib
public import NonmatricialTrace.Solution

@[expose] public section

/-!
# The union of the matrix algebras `M_{2^n}(ℂ)`

The algebra `A₀ = ⋃ₙ M_{2^n}(ℂ)` is the direct limit of the matrix algebras along the maps
`x ↦ x ⊗ 1₂`. Here `UHF0` describes compatible representatives in `∏ₙ M_{2^n}(ℂ)`:
sequences with `x_{n+1} = x_n ⊗ 1₂` for all sufficiently large `n`. Quotienting by the
representatives that vanish for all sufficiently large `n` gives the algebraic direct limit.
`UHF0` itself is the space of representatives, not the algebraic direct limit.

The normalized traces of compatible representatives are eventually constant, and the trace is their
common eventual value. In particular, the sequence that is the identity at index zero and zero
thereafter is a nonzero representative with trace zero. The trace form is therefore positive
semidefinite rather than definite. In the Hausdorff completion `HR`, representatives of trace
seminorm zero are identified, so `R` is unaffected.
-/

namespace NonmatricialTrace.Connes

open Filter Topology
open scoped Matrix Kronecker ComplexOrder

/-- The matrix algebra `M_{2^n}(ℂ)`. -/
abbrev Mat (n : ℕ) : Type := Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ

/-- The identification of `Fin (2 ^ n) × Fin 2` with `Fin (2 ^ (n + 1))`. -/
def splitEquiv (n : ℕ) : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) :=
  finProdFinEquiv.trans (finCongr (by rw [pow_succ]))

/-- The inclusion `M_{2^n}(ℂ) → M_{2^(n+1)}(ℂ)`, `x ↦ x ⊗ 1₂`. -/
def step (n : ℕ) (x : Mat n) : Mat (n + 1) :=
  Matrix.reindexAlgEquiv ℂ ℂ (splitEquiv n) (x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))

theorem step_add (n : ℕ) (x y : Mat n) : step n (x + y) = step n x + step n y := by
  simp only [step, Matrix.add_kronecker, map_add]

theorem step_smul (n : ℕ) (c : ℂ) (x : Mat n) : step n (c • x) = c • step n x := by
  simp only [step, Matrix.smul_kronecker, map_smul]

theorem step_one (n : ℕ) : step n 1 = 1 := by
  simp only [step, Matrix.one_kronecker_one, map_one]

theorem step_mul (n : ℕ) (x y : Mat n) : step n (x * y) = step n x * step n y := by
  simp only [step, ← map_mul]
  congr 1
  simpa using Matrix.mul_kronecker_mul x y (1 : Matrix (Fin 2) (Fin 2) ℂ) 1

theorem step_star (n : ℕ) (x : Mat n) : step n (star x) = star (step n x) := by
  simp only [step, Matrix.coe_reindexAlgEquiv, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem trace_step (n : ℕ) (x : Mat n) : (step n x).trace = 2 * x.trace := by
  have h : (Matrix.reindex (splitEquiv n) (splitEquiv n)
      (x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace =
      (x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp (splitEquiv n).symm (fun i => (x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i i)
  rw [step, Matrix.coe_reindexAlgEquiv, h, Matrix.trace_kronecker]
  simp [mul_comm]

theorem ntr_step (n : ℕ) (x : Mat n) : Challenge.ntr (step n x) = Challenge.ntr x := by
  unfold Challenge.ntr
  rw [trace_step]
  push_cast
  rw [pow_succ]
  field_simp

/-- Compatible representatives in `∏ₙ M_{2^n}(ℂ)`, satisfying the above tensor-compatibility
for all sufficiently large indices. The algebraic direct limit arises after quotienting by the
representatives that vanish for all sufficiently large indices. -/
def UHF0 : StarSubalgebra ℂ (∀ n, Mat n) where
  carrier := {x | ∃ N, ∀ n, N ≤ n → x (n + 1) = step n (x n)}
  mul_mem' := by
    rintro x y ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun n hn => ?_⟩
    simp [Pi.mul_apply, hN n (le_trans (le_max_left _ _) hn), hM n (le_trans (le_max_right _ _) hn),
      step_mul]
  add_mem' := by
    rintro x y ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun n hn => ?_⟩
    simp [Pi.add_apply, hN n (le_trans (le_max_left _ _) hn), hM n (le_trans (le_max_right _ _) hn),
      step_add]
  algebraMap_mem' := by
    intro c
    refine ⟨0, fun n _ => ?_⟩
    simp [Algebra.algebraMap_eq_smul_one, step_smul, step_one]
  star_mem' := by
    rintro x ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    simp [Pi.star_apply, hN n hn, step_star]

namespace UHF0

/-- The normalised traces of a compatible sequence are eventually constant. -/
theorem ntr_eventually_const (x : UHF0) :
    ∃ N, ∀ n, N ≤ n → Challenge.ntr (x.1 n) = Challenge.ntr (x.1 N) := by
  obtain ⟨N, hN⟩ := x.2
  refine ⟨N, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [hN n hn, ntr_step, ih]

theorem tendsto_ntr (x : UHF0) :
    Tendsto (fun n => Challenge.ntr (x.1 n)) atTop (𝓝 (Challenge.ntr (x.1 (Classical.choose
      (ntr_eventually_const x))))) := by
  apply tendsto_atTop_of_eventually_const (i₀ := Classical.choose (ntr_eventually_const x))
  exact Classical.choose_spec (ntr_eventually_const x)

/-- The trace on `A₀`, the eventual value of the normalised traces. -/
noncomputable def tr (x : UHF0) : ℂ := limUnder atTop (fun n => Challenge.ntr (x.1 n))

theorem tendsto_tr (x : UHF0) : Tendsto (fun n => Challenge.ntr (x.1 n)) atTop (𝓝 (tr x)) :=
  by
    have h := tendsto_ntr x
    have h2 : tr x = _ := h.limUnder_eq
    rw [h2]; exact h

theorem ntr_add {d : ℕ} (a b : Matrix (Fin d) (Fin d) ℂ) :
    Challenge.ntr (a + b) = Challenge.ntr a + Challenge.ntr b := by
  simp [Challenge.ntr, Matrix.trace_add, mul_add]

theorem ntr_smul {d : ℕ} (c : ℂ) (a : Matrix (Fin d) (Fin d) ℂ) :
    Challenge.ntr (c • a) = c * Challenge.ntr a := by
  simp [Challenge.ntr, Matrix.trace_smul]
  ring

theorem ntr_one_pow (n : ℕ) : Challenge.ntr (1 : Mat n) = 1 := by
  simp [Challenge.ntr, Matrix.trace_one]

theorem ntr_mul_comm {d : ℕ} (a b : Matrix (Fin d) (Fin d) ℂ) :
    Challenge.ntr (a * b) = Challenge.ntr (b * a) := by
  simp [Challenge.ntr, Matrix.trace_mul_comm a b]

theorem ntr_star_mul_nonneg {d : ℕ} (a : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ Challenge.ntr (aᴴ * a) := by
  unfold Challenge.ntr
  have h : 0 ≤ (aᴴ * a).trace := (Matrix.posSemidef_conjTranspose_mul_self a).trace_nonneg
  have hd : (0 : ℂ) ≤ (d : ℂ)⁻¹ := by
    have : (0 : ℂ) ≤ (d : ℂ) := by exact_mod_cast Nat.zero_le d
    exact inv_nonneg.mpr this
  exact mul_nonneg hd h

theorem tr_add (x y : UHF0) : tr (x + y) = tr x + tr y :=
  tendsto_nhds_unique (tendsto_tr (x + y))
    (by simpa [ntr_add] using (tendsto_tr x).add (tendsto_tr y))

theorem tr_smul (c : ℂ) (x : UHF0) : tr (c • x) = c * tr x :=
  tendsto_nhds_unique (tendsto_tr (c • x))
    (by simpa [ntr_smul] using (tendsto_tr x).const_mul c)

theorem tr_one : tr (1 : UHF0) = 1 :=
  tendsto_nhds_unique (tendsto_tr (1 : UHF0)) (by simp [ntr_one_pow])

theorem tr_mul_comm (x y : UHF0) : tr (x * y) = tr (y * x) :=
  tendsto_nhds_unique (tendsto_tr (x * y))
    (by simpa [ntr_mul_comm] using tendsto_tr (y * x))

theorem tr_star_mul_nonneg (x : UHF0) : 0 ≤ tr (star x * x) :=
  ge_of_tendsto' (tendsto_tr (star x * x)) (fun n => by
    simpa [Matrix.star_eq_conjTranspose] using ntr_star_mul_nonneg (x.1 n))

end UHF0

end NonmatricialTrace.Connes
