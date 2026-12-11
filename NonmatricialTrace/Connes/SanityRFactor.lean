/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module

public import Mathlib
public import NonmatricialTrace.Connes.Route
public import NonmatricialTrace.Connes.SanityHyperfinite

@[expose] public section

/-!
# Positive control: the hyperfinite algebra is a II₁ factor

The centre argument follows Murphy, *C*-Algebras and Operator Theory*, Theorem 6.2.5.  For a
central operator `z`, the functional `a ↦ ⟪Ω, z (rep a) Ω⟫` is tracial.  The left and right
regular representations are both used to prove traciality; commutation alone is not the argument.
Matrix trace uniqueness identifies this functional on the represented UHF algebra, and cyclicity
then identifies `z` with a scalar operator.

The algebraic model `UHF0` also contains the eventually-zero sequences representing zero.  The
trace-uniqueness statement below therefore includes the represented kernel rather than asserting
false uniqueness for arbitrary tracial functionals on all of `UHF0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NonmatricialTrace.Connes

open Filter Topology
open scoped ComplexOrder InnerProductSpace

/-- The proposition that positive contractions in the centre of `R` are scalar. -/
def RPositiveCentralContractionProp : Prop :=
  ∀ z : HR →L[ℂ] HR, z ∈ R →
    (∀ a : R.toStarSubalgebra,
      z * (a : HR →L[ℂ] HR) = (a : HR →L[ℂ] HR) * z) →
    z.IsPositive → (1 - z).IsPositive → ∃ c : ℂ, z = c • 1

/-- The full II₁-factor positive control, with the standard predicates unchanged. -/
def RII₁FactorProp : Prop :=
  IsII₁Factor R (fun a : R.toStarSubalgebra => τR (a : HR →L[ℂ] HR))

namespace UHF0


/-- A tracial functional on a full matrix algebra is its value at one times the normalized trace. -/
lemma matrix_apply_eq_one_smul_ntr {d : ℕ} [NeZero d]
    (f : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ)
    (htr : ∀ a b, f (a * b) = f (b * a))
    (x : Matrix (Fin d) (Fin d) ℂ) : f x = f 1 * Challenge.ntr x := by
  classical
  let i0 : Fin d := Fin.pos_iff_nonempty.mp (NeZero.pos d) |>.some
  have hdiag (i j : Fin d) : f (Matrix.single i i 1) = f (Matrix.single j j 1) := by
    simpa using htr (Matrix.single i j 1) (Matrix.single j i 1)
  have hoff (i j : Fin d) (hij : i ≠ j) : f (Matrix.single i j 1) = 0 := by
    have h := htr (Matrix.single i j 1) (Matrix.single j j 1)
    simpa [hij, Ne.symm hij] using h
  have hone : ∑ i : Fin d, f (Matrix.single i i 1) = f 1 := by
    rw [← map_sum, Matrix.sum_single_one]
  have hc : (d : ℂ) * f (Matrix.single i0 i0 1) = f 1 := by
    simpa [hdiag _ i0] using hone
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hsingle (i j : Fin d) :
      f (Matrix.single i j 1) = if i = j then f 1 * (d : ℂ)⁻¹ else 0 := by
    split_ifs with hij
    · subst j
      rw [hdiag i i0]
      apply (eq_mul_inv_iff_mul_eq₀ hd).2
      simpa [mul_comm] using hc
    · exact hoff i j hij
  calc
    f x = ∑ i : Fin d, ∑ j : Fin d, x i j * f (Matrix.single i j 1) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single x]
      simp only [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [show Matrix.single i j (x i j) = x i j • Matrix.single i j 1 by simp,
        map_smul, smul_eq_mul]
    _ = ∑ i : Fin d, x i i * (f 1 * (d : ℂ)⁻¹) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [hsingle]
    _ = f 1 * Challenge.ntr x := by
      rw [Challenge.ntr, Matrix.trace]
      simp only [Finset.mul_sum, Matrix.diag_apply]
      apply Finset.sum_congr rfl
      intro i hi
      ring

/-- A tracial linear functional vanishing on the kernel of `rep` is a scalar multiple of `tr`.

This is the exact replacement for UHF trace uniqueness in the GNS argument.  The kernel hypothesis
is necessary because the arbitrary early entries of elements of `UHF0` are algebraically nonzero. -/
theorem eq_one_smul_tr_of_rep_ker (g : UHF0 →ₗ[ℂ] ℂ)
    (htr : ∀ a b, g (a * b) = g (b * a))
    (hker : ∀ a, rep a = 0 → g a = 0) (x : UHF0) :
    g x = g 1 * tr x := by
  obtain ⟨N, hN⟩ := x.2
  let e : UHF0 := emb N (x.1 N)
  have hxe (n : ℕ) (hn : N ≤ n) : x.1 n = e.1 n := by
    induction n, hn using Nat.le_induction with
    | base => simp [e, emb_apply, embSeq_self]
    | succ n hn ih =>
      rw [hN n hn, ih]
      change step n (embSeq N (x.1 N) n) = embSeq N (x.1 N) (n + 1)
      exact (embSeq_succ N (x.1 N) hn).symm
  have hxe_rep : rep x = rep e := rep_eq_of_eventually_eq x e hxe
  have hsub (a b : UHF0) (hab : rep a = rep b) : g a = g b := by
    have h := hker (a - b) (by rw [map_sub, hab, sub_self])
    rw [map_sub, sub_eq_zero] at h
    exact h
  have hx : g x = g e := hsub x e hxe_rep
  let f : Mat N →ₗ[ℂ] ℂ :=
    { toFun := fun a => g (emb N a)
      map_add' := by
        intro a b
        simp
      map_smul' := by
        intro c a
        simp }
  have hf1 : f 1 = g 1 := by
    change g (emb N 1) = g 1
    apply hsub
    rw [rep_emb_one, map_one]
  have hftr (a b : Mat N) : f (a * b) = f (b * a) := by
    change g (emb N (a * b)) = g (emb N (b * a))
    simpa only [map_mul] using htr (emb N a) (emb N b)
  have hNeZero : NeZero (2 ^ N) := ⟨pow_ne_zero N (by norm_num : 2 ≠ 0)⟩
  let : NeZero (2 ^ N) := hNeZero
  calc
    g x = f (x.1 N) := hx
    _ = f 1 * Challenge.ntr (x.1 N) := matrix_apply_eq_one_smul_ntr f hftr (x.1 N)
    _ = g 1 * tr x := by
      rw [hf1, UHF0.tr_eq_of_eventually_eq x e hxe]
      change g 1 * Challenge.ntr (x.1 N) = g 1 * tr (emb N (x.1 N))
      rw [tr_emb]

end UHF0

/-- The UHF functional associated with an operator on the trace-GNS space. -/
noncomputable def centralFunctional (z : HR →L[ℂ] HR) : UHF0 →ₗ[ℂ] ℂ where
  toFun a := ⟪Ω, z (rep a Ω)⟫_ℂ
  map_add' a b := by simp [map_add, inner_add_right]
  map_smul' c a := by simp [map_smul, inner_smul_right]

@[simp] theorem centralFunctional_apply (z : HR →L[ℂ] HR) (a : UHF0) :
    centralFunctional z a = ⟪Ω, z (rep a Ω)⟫_ℂ := rfl

/-- Commutation with both regular representations makes `centralFunctional z` a scalar multiple
of the UHF trace.  This is the trace-uniqueness step in Murphy's proof of Theorem 6.2.5. -/
theorem centralFunctional_apply_eq_one_mul_tr {z : HR →L[ℂ] HR}
    (hzρ : ∀ a, z * ρ a = ρ a * z)
    (hzrep : ∀ a, z * rep a = rep a * z) (x : UHF0) :
    centralFunctional z x = centralFunctional z 1 * UHF0.tr x := by
  have hrepΩ (a : UHF0) : rep a Ω = ((L2.toL2 a : L2) : HR) := by
    simp [Ω, rep_coe]
  have hρΩ (a : UHF0) : ρ a Ω = rep a Ω := by
    rw [ρ_Ω, hrepΩ]
  have htr (m n : UHF0) :
      centralFunctional z (m * n) = centralFunctional z (n * m) := by
    simp only [centralFunctional_apply, map_mul, mul_apply_eq_comp]
    calc
      ⟪Ω, z (rep m (rep n Ω))⟫_ℂ = ⟪rep (star m) Ω, z (rep n Ω)⟫_ℂ := by
        rw [← mul_apply_eq_comp, hzrep m, mul_apply_eq_comp]
        simp only [map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪ρ (star m) Ω, z (rep n Ω)⟫_ℂ := by rw [hρΩ]
      _ = ⟪Ω, ρ m (z (rep n Ω))⟫_ℂ := by
        rw [inner_Ω_ρ, ← hrepΩ (star m), hρΩ]
      _ = ⟪Ω, z (ρ m (rep n Ω))⟫_ℂ := by
        change ⟪Ω, (ρ m * z) (rep n Ω)⟫_ℂ = ⟪Ω, (z * ρ m) (rep n Ω)⟫_ℂ
        rw [← hzρ m]
      _ = ⟪Ω, z (rep n (ρ m Ω))⟫_ℂ := by
        have hmn : ρ m (rep n Ω) = rep n (ρ m Ω) := by
          change (ρ m * rep n) Ω = (rep n * ρ m) Ω
          rw [← rep_ρ_comm n m]
        rw [hmn]
      _ = ⟪rep (star n) Ω, z (ρ m Ω)⟫_ℂ := by
        rw [← mul_apply_eq_comp, hzrep n, mul_apply_eq_comp]
        simp only [map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪rep (star n) Ω, z (rep m Ω)⟫_ℂ := by rw [hρΩ]
      _ = ⟪Ω, z (rep n (rep m Ω))⟫_ℂ := by
        simp only [map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left]
        have hn : rep n (z (rep m Ω)) = z (rep n (rep m Ω)) := by
          change (rep n * z) (rep m Ω) = (z * rep n) (rep m Ω)
          rw [hzrep n]
        rw [hn]
  apply UHF0.eq_one_smul_tr_of_rep_ker (centralFunctional z) htr
  intro a ha
  simp [centralFunctional_apply, ha]

/-- Every operator in the centre of `R` is scalar. -/
theorem central_eq_smul_of_mem_R {z : HR →L[ℂ] HR} (hz : z ∈ R)
    (hcomm : ∀ a : R.toStarSubalgebra,
      z * (a : HR →L[ℂ] HR) = (a : HR →L[ℂ] HR) * z) :
    ∃ c : ℂ, z = c • 1 := by
  have hzρ (a : UHF0) : z * ρ a = ρ a * z := ρ_comm_of_mem hz a
  have hzrep (a : UHF0) : z * rep a = rep a * z :=
    hcomm ⟨rep a, rep_mem_R a⟩
  have hweighted (x : UHF0) :
      centralFunctional z x = centralFunctional z 1 * UHF0.tr x :=
    centralFunctional_apply_eq_one_mul_tr hzρ hzrep x
  let c : ℂ := centralFunctional z 1
  have hrepΩ (a : UHF0) : rep a Ω = ((L2.toL2 a : L2) : HR) := by
    simp [Ω, rep_coe]
  have hinner (x y : HR) : ⟪x, z y⟫_ℂ = c * ⟪x, y⟫_ℂ := by
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x y =>
      have h := hweighted (star (L2.ofL2 x) * L2.ofL2 y)
      change ⟪Ω, z (rep (star (L2.ofL2 x) * L2.ofL2 y) Ω)⟫_ℂ =
        c * UHF0.tr (star (L2.ofL2 x) * L2.ofL2 y) at h
      rw [map_mul] at h
      simp only [mul_apply_eq_comp, hrepΩ] at h
      rw [← mul_apply_eq_comp, hzrep (star (L2.ofL2 x)), mul_apply_eq_comp, map_star,
        ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right] at h
      simpa only [hrepΩ, L2.toL2_ofL2, UniformSpace.Completion.inner_coe, L2.inner_def] using h
  refine ⟨c, ?_⟩
  ext y
  change z y = c • y
  have hz0 : z y - c • y = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    calc
      ⟪z y - c • y, z y - c • y⟫_ℂ =
          ⟪z y - c • y, z y⟫_ℂ - c * ⟪z y - c • y, y⟫_ℂ := by
        simp only [inner_sub_right, inner_smul_right]
      _ = 0 := sub_eq_zero.mpr (hinner _ _)
  exact sub_eq_zero.mp hz0

/-- Positive contractions in the centre of `R` are scalar. -/
theorem positive_central_contraction_eq_smul_of_mem_R : RPositiveCentralContractionProp := by
  intro z hz hcomm _ _
  exact central_eq_smul_of_mem_R hz hcomm

/-- The hyperfinite algebra `R`, with its vector-state trace, is a II₁ factor. -/
theorem isII₁Factor_R : IsII₁Factor R (fun a : R.toStarSubalgebra => τR (a : HR →L[ℂ] HR)) where
  map_one := by
    change τR (1 : HR →L[ℂ] HR) = 1
    exact τR_one
  map_add a b := by
    change τR ((a : HR →L[ℂ] HR) + (b : HR →L[ℂ] HR)) =
      τR (a : HR →L[ℂ] HR) + τR (b : HR →L[ℂ] HR)
    simp only [τR, add_apply, inner_add_right]
  map_smul c a := by
    change τR (c • (a : HR →L[ℂ] HR)) = c * τR (a : HR →L[ℂ] HR)
    simp only [τR, smul_apply, inner_smul_right]
  trace a b := τR_mul_comm a.property b.property
  nonneg a := by
    change 0 ≤ ⟪Ω, (star (a : HR →L[ℂ] HR) * (a : HR →L[ℂ] HR)) Ω⟫_ℂ
    simp only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    rw [inner_self_eq_norm_sq_to_K]
    positivity
  faithful a ha := by
    apply Subtype.ext
    exact τR_star_mul_self_eq_zero a.property ha
  normal := by
    obtain ⟨ξ, hξ, hsum⟩ := w_extreme_gns_factor_s4 Ω
    exact ⟨ξ, hξ, fun a => hsum (a : HR →L[ℂ] HR)⟩
  factor z hz hcomm := central_eq_smul_of_mem_R hz hcomm
  infinite := not_finiteDimensional_R

/-- The proposition form of the full II₁-factor positive control holds. -/
theorem rii₁FactorProp : RII₁FactorProp := isII₁Factor_R

end NonmatricialTrace.Connes
