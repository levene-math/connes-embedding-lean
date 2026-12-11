/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module

public import Mathlib
public import NonmatricialTrace.Connes.UHF
public import NonmatricialTrace.Connes.Bound

@[expose] public section

/-!
The Hilbert space of the hyperfinite II_1 factor: the completion of `UHF0` for the trace inner product.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NonmatricialTrace.Connes

open Filter Topology
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace UHF0

theorem ntr_star {d : ℕ} (m : Matrix (Fin d) (Fin d) ℂ) :
    Challenge.ntr (star m) = star (Challenge.ntr m) := by
  simp [Challenge.ntr, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]

theorem tr_star (x : UHF0) : tr (star x) = star (tr x) :=
  tendsto_nhds_unique (tendsto_tr (star x))
    (by simpa [Pi.star_apply, ntr_star] using (tendsto_tr x).star)

/-- Left multiplication by `a` is bounded for the trace norm. -/
theorem exists_bound (a : UHF0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ b : UHF0,
      tr (star (a * b) * (a * b)) ≤ (c : ℂ) * tr (star b * b) := by
  obtain ⟨N, hN⟩ := a.2
  obtain ⟨c, hc, hpsd⟩ := exists_posSemidef_sub (a.1 N)
  have h0 : star (a.1 N) * a.1 N ≤ (c : ℂ) • (1 : Mat N) := by
    rw [Matrix.le_iff]; simpa [Matrix.star_eq_conjTranspose] using hpsd
  have key : ∀ n, N ≤ n → star (a.1 n) * a.1 n ≤ (c : ℂ) • (1 : Mat n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact h0
    | succ n hn ih =>
      have := step_mono n ih
      rw [hN n hn, ← step_star, ← step_mul]
      rw [step_smul, step_one] at this
      exact this
  refine ⟨c, hc, fun b => ?_⟩
  refine le_of_tendsto_of_tendsto (tendsto_tr (star (a * b) * (a * b)))
    ((tendsto_tr (star b * b)).const_mul (c : ℂ)) (Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
  have := ntr_conj_le (a.1 n) (b.1 n) c (key n hn)
  simpa using this

end UHF0

/-- `UHF0` with the positive-semidefinite trace form `⟨a, b⟩ = tr(a* b)` on
compatible representatives. This form is not definite: the identity at index zero followed by
zeros is a nonzero representative with trace zero. `L2` retains the raw representatives; its Hausdorff
completion `HR` identifies zero-seminorm representatives, yielding a genuine Hilbert space. -/
def L2 : Type := UHF0

namespace L2

instance : AddCommGroup L2 := inferInstanceAs (AddCommGroup UHF0)
instance : Module ℂ L2 := inferInstanceAs (Module ℂ UHF0)

/-- The identity, from `UHF0` to its pre-Hilbert space. -/
def toL2 : UHF0 ≃ₗ[ℂ] L2 := LinearEquiv.refl ℂ _

/-- The identity, from the pre-Hilbert space to `UHF0`. -/
def ofL2 : L2 ≃ₗ[ℂ] UHF0 := toL2.symm

noncomputable abbrev core : PreInnerProductSpace.Core ℂ L2 where
  inner a b := UHF0.tr (star (ofL2 a) * ofL2 b)
  conj_inner_symm a b := by
    show star (UHF0.tr (star (ofL2 b) * ofL2 a)) = UHF0.tr (star (ofL2 a) * ofL2 b)
    rw [← UHF0.tr_star]; simp
  re_inner_nonneg a := (Complex.nonneg_iff.mp (UHF0.tr_star_mul_nonneg (ofL2 a))).1
  add_left a b c := by
    show UHF0.tr (star (ofL2 (a + b)) * ofL2 c) =
      UHF0.tr (star (ofL2 a) * ofL2 c) + UHF0.tr (star (ofL2 b) * ofL2 c)
    simp [add_mul, UHF0.tr_add]
  smul_left a b r := by
    show UHF0.tr (star (ofL2 (r • a)) * ofL2 b) = star r * UHF0.tr (star (ofL2 a) * ofL2 b)
    simp [UHF0.tr_smul]

noncomputable instance : SeminormedAddCommGroup L2 :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := core)

noncomputable instance : InnerProductSpace ℂ L2 :=
  InnerProductSpace.ofCore core

theorem inner_def (a b : L2) : ⟪a, b⟫_ℂ = UHF0.tr (star (ofL2 a) * ofL2 b) := rfl

theorem norm_def (a : L2) : ‖a‖ = √(UHF0.tr (star (ofL2 a) * ofL2 a)).re := rfl

theorem norm_sq (a : L2) : ‖a‖ ^ 2 = UHF0.tr (star (ofL2 a) * ofL2 a) := by
  have h : 0 ≤ UHF0.tr (star (ofL2 a) * ofL2 a) := UHF0.tr_star_mul_nonneg (ofL2 a)
  simp [norm_def, ← Complex.ofReal_pow, Real.sq_sqrt h.1, Complex.conj_eq_iff_re.mp h.star_eq]

theorem norm_sq_re (a : L2) : ‖a‖ ^ 2 = (UHF0.tr (star (ofL2 a) * ofL2 a)).re := by
  have := congrArg Complex.re (norm_sq a)
  simpa [← Complex.ofReal_pow] using this

@[simp] theorem ofL2_toL2 (x : UHF0) : ofL2 (toL2 x) = x := rfl
@[simp] theorem toL2_ofL2 (x : L2) : toL2 (ofL2 x) = x := rfl

/-- A bound for left multiplication by `a`. -/
noncomputable def bound (a : UHF0) : ℝ := Classical.choose (UHF0.exists_bound a)

theorem bound_nonneg (a : UHF0) : 0 ≤ bound a := (Classical.choose_spec (UHF0.exists_bound a)).1

theorem norm_mul_le (a : UHF0) (b : L2) : ‖toL2 (a * ofL2 b)‖ ≤ √(bound a) * ‖b‖ := by
  have h1 := (Complex.le_def.mp ((Classical.choose_spec (UHF0.exists_bound a)).2 (ofL2 b))).1
  have h2 : ‖toL2 (a * ofL2 b)‖ ^ 2 ≤ (√(bound a) * ‖b‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (bound_nonneg a), norm_sq_re, norm_sq_re]
    simpa [bound] using h1
  exact le_of_sq_le_sq h2 (by positivity)

/-- Left multiplication by an element of `UHF0` on the pre-Hilbert space. -/
noncomputable def leftMul (a : UHF0) : L2 →L[ℂ] L2 :=
  (toL2.toLinearMap ∘ₗ LinearMap.mulLeft ℂ a ∘ₗ ofL2.toLinearMap).mkContinuous
    (√(bound a)) (norm_mul_le a)

@[simp] theorem leftMul_apply (a : UHF0) (b : L2) : leftMul a b = toL2 (a * ofL2 b) := rfl

theorem leftMul_mul (a b : UHF0) : leftMul (a * b) = leftMul a ∘L leftMul b := by
  ext c; simp [mul_assoc]

theorem leftMul_add (a b : UHF0) : leftMul (a + b) = leftMul a + leftMul b := by
  ext c; simp [add_mul]

theorem leftMul_smul (r : ℂ) (a : UHF0) : leftMul (r • a) = r • leftMul a := by
  ext c; simp

theorem leftMul_one : leftMul 1 = 1 := by
  ext c; simp

theorem inner_toL2_mul (a : UHF0) (x y : L2) :
    ⟪toL2 (a * ofL2 x), y⟫_ℂ = ⟪x, toL2 (star a * ofL2 y)⟫_ℂ := by
  simp [inner_def, mul_assoc]

end L2

open UniformSpace Completion ContinuousLinearMap

/-- The Hilbert space `L²(R, τ)`, the Hausdorff completion of `L2`.
Representatives differing at trace-seminorm zero are identified in `HR`. In particular, an eventually
zero sequence is zero there even when it is nonzero in the raw sequence algebra `UHF0`. -/
abbrev HR : Type := UniformSpace.Completion L2

/-- The representation of `UHF0` on `HR` by left multiplication. -/
noncomputable def rep : UHF0 →⋆ₐ[ℂ] (HR →L[ℂ] HR) where
  toFun a := (L2.leftMul a).completion
  map_one' := by
    ext c
    induction c using induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih c => simp [L2.leftMul_one]
  map_mul' a b := by
    ext c
    induction c using induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih c => simp [L2.leftMul_mul]
  map_zero' := by
    ext c
    induction c using induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih c => simp [Completion.coe_zero]
  map_add' a b := by
    ext c
    induction c using induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih c => simp [L2.leftMul_add, Completion.coe_add]
  commutes' r := by
    ext c
    induction c using induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih c => simp [Algebra.algebraMap_eq_smul_one, L2.leftMul_smul, L2.leftMul_one]
  map_star' a := by
    refine (eq_adjoint_iff (L2.leftMul (star a)).completion (L2.leftMul a).completion).mpr ?_
    intro x y
    induction x, y using induction_on₂ with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x y => simpa using (L2.inner_toL2_mul (star a) x y)

end NonmatricialTrace.Connes
