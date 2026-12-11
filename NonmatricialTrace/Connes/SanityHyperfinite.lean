/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module

public import Mathlib
public import NonmatricialTrace.Connes.SanityUHF
public import NonmatricialTrace.Connes.Sanity2

@[expose] public section

/-!
# Positive control: the hyperfinite algebra is infinite dimensional

The represented level-`n` matrix algebra is injective because its normalized trace is faithful on
positive squares.  Its image in `R.toStarSubalgebra` consequently supplies the lower bound
`(2 ^ n) * (2 ^ n)` on every finite-dimensional model of `R.toStarSubalgebra`.  These bounds are
unbounded, so `R.toStarSubalgebra` is infinite dimensional.  No assertion about the centre of `R`
is needed.
-/

namespace NonmatricialTrace.Connes

open scoped ComplexOrder

/-- The composite of the level-`n` matrix embedding with the left regular representation is
injective. -/
theorem rep_emb_injective (n : ℕ) : Function.Injective (rep ∘ emb n) := by
  intro a b hab
  change rep (emb n a) = rep (emb n b) at hab
  have hz : rep (emb n (a - b)) = 0 := by
    rw [map_sub, map_sub, hab, sub_self]
  have hτ : normalizedMatrixTrace (star (a - b) * (a - b)) = 0 := by
    rw [← τR_rep_emb n (star (a - b) * (a - b))]
    simp only [map_mul, map_star]
    rw [hz]
    simp [τR]
  have hd : ((2 ^ n : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero n (by norm_num : 2 ≠ 0))
  have htrace : (star (a - b) * (a - b)).trace = 0 := by
    unfold normalizedMatrixTrace at hτ
    rcases mul_eq_zero.1 hτ with h | h
    · exact absurd (inv_eq_zero.1 h) hd
    · exact h
  rw [Matrix.star_eq_conjTranspose] at htrace
  exact sub_eq_zero.1 (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 htrace)

/-- The represented level-`n` matrix algebra, as a linear map into the subtype `R`. -/
noncomputable def repEmbLinear (n : ℕ) : Mat n →ₗ[ℂ] R.toStarSubalgebra where
  toFun a := ⟨rep (emb n a), rep_mem_R _⟩
  map_add' a b := by
    apply Subtype.ext
    simp
  map_smul' c a := by
    apply Subtype.ext
    simp

@[simp] theorem repEmbLinear_apply (n : ℕ) (a : Mat n) :
    ((repEmbLinear n a : R.toStarSubalgebra) : HR →L[ℂ] HR) = rep (emb n a) := rfl

/-- The linear map `repEmbLinear n` is injective, including the subtype coercion in its statement. -/
theorem repEmbLinear_injective (n : ℕ) : Function.Injective (repEmbLinear n) := by
  intro a b hab
  exact rep_emb_injective n (congrArg Subtype.val hab)

/-- The matrix-algebra embeddings rule out every finite-dimensional instance for `R`. -/
theorem not_finiteDimensional_R : ¬ FiniteDimensional ℂ R.toStarSubalgebra := by
  intro hfin
  let : FiniteDimensional ℂ R.toStarSubalgebra := hfin
  let N := Module.finrank ℂ R.toStarSubalgebra
  have hdim : Module.finrank ℂ (Mat N) ≤ N := by
    exact LinearMap.finrank_le_finrank_of_injective (repEmbLinear_injective N)
  have hmat : Module.finrank ℂ (Mat N) = (2 ^ N) * (2 ^ N) := by
    simp [Module.finrank_matrix]
  rw [hmat] at hdim
  have hN : N < (2 ^ N) * (2 ^ N) := calc
    N < 2 ^ N := N.lt_two_pow_self
    _ = (2 ^ N) * 1 := (Nat.mul_one _).symm
    _ ≤ (2 ^ N) * (2 ^ N) := Nat.mul_le_mul_left _ Nat.one_le_two_pow
  exact not_le_of_gt hN hdim

end NonmatricialTrace.Connes
