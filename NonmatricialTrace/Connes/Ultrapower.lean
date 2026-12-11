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
The tracial ultrapower `R^ω` of the hyperfinite II_1 factor: bounded sequences in `R`, modulo the
sequences that tend to zero in `‖·‖₂` along `ω`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NonmatricialTrace.Connes

open Filter Topology
open scoped ComplexOrder InnerProductSpace

/-- The 2-norm `‖x‖₂ = ‖xΩ‖`. -/
noncomputable def norm2 (x : HR →L[ℂ] HR) : ℝ := ‖x Ω‖

theorem τR_star_mul_self (x : HR →L[ℂ] HR) : τR (star x * x) = ((‖x Ω‖ ^ 2 : ℝ) : ℂ) := by
  simp only [τR, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  simp [inner_self_eq_norm_sq_to_K]

theorem norm_star_clm (x : HR →L[ℂ] HR) : ‖star x‖ = ‖x‖ := by
  exact _root_.norm_star x

theorem R_star_mem {x : HR →L[ℂ] HR} (hx : x ∈ R) : star x ∈ R :=
  R.toStarSubalgebra.star_mem' hx

theorem norm2_star {x : HR →L[ℂ] HR} (hx : x ∈ R) : norm2 (star x) = norm2 x := by
  have h := τR_mul_comm (x := star x) (y := x) (R_star_mem hx) hx
  have h' := τR_star_mul_self (star x)
  rw [star_star] at h'
  rw [τR_star_mul_self, h'] at h
  have h2 : ‖x Ω‖ ^ 2 = ‖star x Ω‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2.symm

theorem norm2_mul_left (x y : HR →L[ℂ] HR) : norm2 (x * y) ≤ ‖x‖ * norm2 y := by
  unfold norm2
  simpa using x.le_opNorm (y Ω)

theorem norm2_mul_right {x y : HR →L[ℂ] HR} (hx : x ∈ R) (hy : y ∈ R) :
    norm2 (y * x) ≤ ‖x‖ * norm2 y := by
  have hyx : y * x ∈ R := R.mul_mem hy hx
  rw [← norm2_star hyx, star_mul, ← norm2_star hy]
  calc _ ≤ ‖star x‖ * norm2 (star y) := norm2_mul_left _ _
    _ = _ := by rw [norm_star_clm]

theorem norm2_add (x y : HR →L[ℂ] HR) : norm2 (x + y) ≤ norm2 x + norm2 y := by
  unfold norm2; simpa using norm_add_le (x Ω) (y Ω)

theorem norm2_smul (c : ℂ) (x : HR →L[ℂ] HR) : norm2 (c • x) = ‖c‖ * norm2 x := by
  unfold norm2; simp [norm_smul]

/-- Bounded sequences in `R`. -/
def Ell : StarSubalgebra ℂ (ℕ → HR →L[ℂ] HR) where
  carrier := {f | (∀ n, f n ∈ R) ∧ ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C}
  mul_mem' := by
    rintro f g ⟨hf, C, hC⟩ ⟨hg, D, hD⟩
    refine ⟨fun n => R.mul_mem (hf n) (hg n), C * D, fun n => ?_⟩
    exact (norm_mul_le _ _).trans (mul_le_mul (hC n) (hD n) (norm_nonneg _)
      ((norm_nonneg _).trans (hC n)))
  add_mem' := by
    rintro f g ⟨hf, C, hC⟩ ⟨hg, D, hD⟩
    exact ⟨fun n => R.add_mem (hf n) (hg n), C + D, fun n => (norm_add_le _ _).trans
      (add_le_add (hC n) (hD n))⟩
  algebraMap_mem' := by
    intro c
    refine ⟨fun n => R.algebraMap_mem c, ‖(algebraMap ℂ (HR →L[ℂ] HR) c)‖, fun n => le_rfl⟩
  star_mem' := by
    rintro f ⟨hf, C, hC⟩
    exact ⟨fun n => R_star_mem (hf n), C, fun n => by rw [Pi.star_apply, norm_star_clm]; exact hC n⟩

/-- The sequences that tend to zero in `‖·‖₂` along `ω`. -/
noncomputable def nullIdeal (ω : Ultrafilter ℕ) : TwoSidedIdeal Ell :=
  TwoSidedIdeal.mk' {f | Tendsto (fun n => norm2 (f.1 n)) (ω : Filter ℕ) (𝓝 0)}
    (by simp [norm2])
    (by
      intro f g hf hg
      have h := hf.add hg
      rw [add_zero] at h
      refine squeeze_zero (fun n => ?_) (fun n => ?_) h
      · exact norm_nonneg _
      · exact norm2_add _ _)
    (by
      intro f hf
      simpa [norm2] using hf)
    (by
      intro f g hg
      obtain ⟨-, C, hC⟩ := f.2
      have h := hg.const_mul (max C 0)
      rw [mul_zero] at h
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h
      refine (norm2_mul_left _ _).trans ?_
      exact mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left _ _)) (norm_nonneg _))
    (by
      intro f g hf
      obtain ⟨hgR, C, hC⟩ := g.2
      have h := hf.mul_const (max C 0)
      rw [zero_mul] at h
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h
      have := norm2_mul_right (hgR n) (f.2.1 n)
      refine this.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((hC n).trans (le_max_left _ _)) (norm_nonneg _))

/-- The tracial ultrapower `R^ω`. -/
abbrev Rω (ω : Ultrafilter ℕ) : Type := (nullIdeal ω).ringCon.Quotient

theorem mem_nullIdeal {ω : Ultrafilter ℕ} (f : Ell) :
    f ∈ nullIdeal ω ↔ Tendsto (fun n => norm2 (f.1 n)) (ω : Filter ℕ) (𝓝 0) := by
  unfold nullIdeal; exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ f

noncomputable instance (ω : Ultrafilter ℕ) : Star (Rω ω) where
  star := Quotient.map' (fun f : Ell => star f) (by
    intro a b h
    have h' : a - b ∈ nullIdeal ω := (TwoSidedIdeal.rel_iff _ _ _).1 h
    refine (TwoSidedIdeal.rel_iff _ _ _).2 ?_
    have e : star a - star b = star (a - b) := (star_sub a b).symm
    rw [e, mem_nullIdeal]
    refine ((mem_nullIdeal _).1 h').congr (fun n => ?_)
    exact (norm2_star ((a - b).2.1 n)).symm)

end NonmatricialTrace.Connes
