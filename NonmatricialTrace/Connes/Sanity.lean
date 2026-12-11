/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module

public import Mathlib
public import NonmatricialTrace.Connes.Statement

@[expose] public section

/-!
Sanity checks for the definitions behind `exists_II1_factor_not_embeddable`.

The statement says that some II_1 factor has no trace-preserving embedding into `R^ω`. That would be
vacuous if `TracialEmbedding` were never satisfiable, so we show that `R` itself embeds, by the
diagonal map, for every ultrafilter. We also show that this map is injective, so that `R^ω` is not
collapsed by the null ideal.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NonmatricialTrace.Connes

open Filter Topology
open scoped ComplexOrder InnerProductSpace

theorem τR_one : τR (1 : HR →L[ℂ] HR) = 1 := by
  have h := τR_rep 1
  rw [map_one, UHF0.tr_one] at h
  exact h

theorem norm_Ω : ‖Ω‖ = 1 := by
  have h := τR_star_mul_self (1 : HR →L[ℂ] HR)
  rw [star_one, mul_one, τR_one] at h
  have h2 : ‖(1 : HR →L[ℂ] HR) Ω‖ ^ 2 = 1 := by exact_mod_cast h.symm
  have h3 : ‖Ω‖ ^ 2 = 1 := by simpa using h2
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [one_pow]; exact h3)

theorem norm_τR_le (x : HR →L[ℂ] HR) : ‖τR x‖ ≤ norm2 x := by
  unfold τR norm2
  calc ‖⟪Ω, x Ω⟫_ℂ‖ ≤ ‖Ω‖ * ‖x Ω‖ := norm_inner_le_norm _ _
    _ = ‖x Ω‖ := by rw [norm_Ω, one_mul]

theorem tendsto_τR_of_rel {ω : Ultrafilter ℕ} {f g : Ell} (h : f - g ∈ nullIdeal ω) :
    Tendsto (fun n => τR (f.1 n) - τR (g.1 n)) (ω : Filter ℕ) (𝓝 0) := by
  have h' := (mem_nullIdeal _).1 h
  refine squeeze_zero_norm (fun n => ?_) h'
  have : τR (f.1 n) - τR (g.1 n) = τR ((f - g).1 n) := by
    simp [τR, inner_sub_right]
  rw [this]
  exact norm_τR_le _

/-- The constant sequence at `a`. -/
def constEll (a : R.toStarSubalgebra) : Ell :=
  ⟨fun _ => (a : HR →L[ℂ] HR), fun _ => a.2, ‖(a : HR →L[ℂ] HR)‖, fun _ => le_rfl⟩

/-- The diagonal map `R → R^ω`. -/
noncomputable def diag (ω : Ultrafilter ℕ) : R.toStarSubalgebra →⋆ₐ[ℂ] Rω ω where
  toFun a := ((constEll a : Ell) : Rω ω)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

theorem diag_rel {ω : Ultrafilter ℕ} {f : Ell} {a : R.toStarSubalgebra}
    (h : ((f : Ell) : Rω ω) = diag ω a) : f - constEll a ∈ nullIdeal ω :=
  (TwoSidedIdeal.rel_iff _ _ _).1 ((RingCon.eq _).1 h)

/-- `R` embeds in `R^ω` by the diagonal map, trace-preservingly, for every ultrafilter. -/
theorem tracialEmbedding_R (ω : Ultrafilter ℕ) :
    TracialEmbedding R (fun a : R.toStarSubalgebra => τR (a : HR →L[ℂ] HR)) ω := by
  refine ⟨diag ω, fun a f hf => ?_⟩
  have h := (tendsto_τR_of_rel (diag_rel hf)).add_const (τR (a : HR →L[ℂ] HR))
  simpa [constEll] using h

/-- The diagonal map is injective, so `R^ω` is not collapsed. -/
theorem diag_injective (ω : Ultrafilter ℕ) : Function.Injective (diag ω) := by
  intro a b h
  have h1 : constEll a - constEll b ∈ nullIdeal ω :=
    (TwoSidedIdeal.rel_iff _ _ _).1 ((RingCon.eq _).1 h)
  have h2 := (mem_nullIdeal _).1 h1
  have h3 : norm2 ((a : HR →L[ℂ] HR) - b) = 0 := by simpa [constEll] using h2
  have h4 : τR (star ((a : HR →L[ℂ] HR) - b) * ((a : HR →L[ℂ] HR) - b)) = 0 := by
    rw [τR_star_mul_self]
    have : ‖((a : HR →L[ℂ] HR) - b) Ω‖ = 0 := h3
    rw [this]; simp
  have h5 := τR_star_mul_self_eq_zero (R.sub_mem a.2 b.2) h4
  exact Subtype.ext (sub_eq_zero.1 h5)

end NonmatricialTrace.Connes
