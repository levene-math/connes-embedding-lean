/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module
public import Mathlib
public import NonmatricialTrace.Connes.Final

@[expose] public section

/-!
# Connes' embedding problem: the classical statement (Solution)

There is a separable II₁ factor which does not embed trace-preservingly into the tracial
ultrapower `R^ω` of the hyperfinite II₁ factor for any nonprincipal ultrafilter `ω` on `ℕ`.
The model is completely explicit: `R` is the double commutant of the left GNS representation of
the CAR algebra, `Ell` consists of bounded sequences in `R`, and the trace condition is imposed
on every representative of every embedded element.  Every Challenge declaration is repeated verbatim below; the proof section transports the
library theorem with no change to the statement or its model.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NonmatricialTrace.ConnesChallenge

/-- The normalised trace `tr_d (m) = Tr (m) / d` of a `d × d` complex matrix. -/
noncomputable def ntr {d : ℕ} (m : Matrix (Fin d) (Fin d) ℂ) : ℂ := (d : ℂ)⁻¹ * m.trace

/-! ## UHF definitions -/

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

theorem ntr_step (n : ℕ) (x : Mat n) : ntr (step n x) = ntr x := by
  unfold ntr
  rw [trace_step]
  push_cast
  rw [pow_succ]
  field_simp

/-- The sequences `x_n ∈ M_{2^n}(ℂ)` with `x_{n+1} = x_n ⊗ 1₂` for all large `n`. This is the
direct limit `A₀` of the matrix algebras. -/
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
    ∃ N, ∀ n, N ≤ n → ntr (x.1 n) = ntr (x.1 N) := by
  obtain ⟨N, hN⟩ := x.2
  refine ⟨N, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [hN n hn, ntr_step, ih]

theorem tendsto_ntr (x : UHF0) :
    Tendsto (fun n => ntr (x.1 n)) atTop (𝓝 (ntr (x.1 (Classical.choose
      (ntr_eventually_const x))))) := by
  apply tendsto_atTop_of_eventually_const (i₀ := Classical.choose (ntr_eventually_const x))
  exact Classical.choose_spec (ntr_eventually_const x)

/-- The trace on `A₀`, the eventual value of the normalised traces. -/
noncomputable def tr (x : UHF0) : ℂ := limUnder atTop (fun n => ntr (x.1 n))

theorem tendsto_tr (x : UHF0) : Tendsto (fun n => ntr (x.1 n)) atTop (𝓝 (tr x)) :=
  by
    have h := tendsto_ntr x
    have h2 : tr x = _ := h.limUnder_eq
    rw [h2]; exact h

theorem ntr_add {d : ℕ} (a b : Matrix (Fin d) (Fin d) ℂ) :
    ntr (a + b) = ntr a + ntr b := by
  simp [ntr, Matrix.trace_add, mul_add]

theorem ntr_smul {d : ℕ} (c : ℂ) (a : Matrix (Fin d) (Fin d) ℂ) :
    ntr (c • a) = c * ntr a := by
  simp [ntr, Matrix.trace_smul]
  ring

theorem ntr_one_pow (n : ℕ) : ntr (1 : Mat n) = 1 := by
  simp [ntr, Matrix.trace_one]

theorem ntr_mul_comm {d : ℕ} (a b : Matrix (Fin d) (Fin d) ℂ) :
    ntr (a * b) = ntr (b * a) := by
  simp [ntr, Matrix.trace_mul_comm a b]

theorem ntr_star_mul_nonneg {d : ℕ} (a : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ ntr (aᴴ * a) := by
  unfold ntr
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

/-! ## Bound definitions -/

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
    ntr x ≤ ntr y := by
  have h1 : (y - x).PosSemidef := Matrix.le_iff.mp h
  have h2 : 0 ≤ ntr (y - x) := by
    unfold ntr
    have hd : (0 : ℂ) ≤ (d : ℂ)⁻¹ := inv_nonneg.mpr (by exact_mod_cast Nat.zero_le d)
    exact mul_nonneg hd h1.trace_nonneg
  have h3 : ntr (y - x) = ntr y - ntr x := by
    unfold ntr; rw [Matrix.trace_sub]; ring
  rw [h3] at h2
  exact sub_nonneg.mp h2

/-- Conjugation bound for the normalised trace. -/
theorem ntr_conj_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (c : ℝ)
    (hA : star A * A ≤ (c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    ntr (star (A * B) * (A * B)) ≤ (c : ℂ) * ntr (star B * B) := by
  have h1 : (((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) - star A * A).PosSemidef :=
    Matrix.le_iff.mp hA
  have h2 := h1.conjTranspose_mul_mul_same B
  have h3 : star (A * B) * (A * B) ≤ (c : ℂ) • (star B * B) := by
    rw [Matrix.le_iff]
    convert h2 using 1
    simp [star_mul, Matrix.mul_sub, Matrix.sub_mul, mul_assoc, Matrix.star_eq_conjTranspose]
  have := ntr_mono h3
  rwa [UHF0.ntr_smul] at this

/-! ## Hilbert definitions -/


open Filter Topology
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace UHF0

theorem ntr_star {d : ℕ} (m : Matrix (Fin d) (Fin d) ℂ) :
    ntr (star m) = star (ntr m) := by
  simp [ntr, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]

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

/-- `UHF0` with the trace inner product `⟨a, b⟩ = tr(a* b)`, a pre-Hilbert space. -/
def L2 : Type := UHF0

namespace L2

instance instAddCommGroup : AddCommGroup L2 := inferInstanceAs (AddCommGroup UHF0)
instance instModuleComplex : Module ℂ L2 := inferInstanceAs (Module ℂ UHF0)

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

noncomputable instance instSeminormedAddCommGroup : SeminormedAddCommGroup L2 :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := core)

noncomputable instance instInnerProductSpaceComplex : InnerProductSpace ℂ L2 :=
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

/-- The Hilbert space `L²(R, τ)` of the hyperfinite II_1 factor. -/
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

/-! ## Hyperfinite definitions -/


open scoped ComplexOrder InnerProductSpace
open UniformSpace

/-- The von Neumann algebra generated by a set of operators, its double commutant. -/
noncomputable def bicommutant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Set (H →L[ℂ] H)) : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ S : Set (H →L[ℂ] H))
  centralizer_centralizer' := by
    simp [Set.centralizer_centralizer_centralizer]

/-- The hyperfinite II_1 factor `R = λ(A₀)''` on `L²(R, τ)`. -/
noncomputable def R : VonNeumannAlgebra HR := bicommutant (Set.range rep)

/-- The cyclic vector, the class of the unit. -/
noncomputable def Ω : HR := ((L2.toL2 1 : L2) : HR)

/-- The vector state `x ↦ ⟨Ω, xΩ⟩`, which restricts to the trace of `R`. -/
noncomputable def τR (x : HR →L[ℂ] HR) : ℂ := ⟪Ω, x Ω⟫_ℂ

theorem τR_rep (a : UHF0) : τR (rep a) = UHF0.tr a := by
  simp [τR, Ω, rep, L2.inner_def]

/-! ## Trace definitions -/


open Filter Topology
open scoped ComplexOrder InnerProductSpace
open UniformSpace Completion

namespace L2

theorem norm_star_eq (x : UHF0) : ‖toL2 (star x)‖ = ‖toL2 x‖ := by
  have h : ‖toL2 (star x)‖ ^ 2 = ‖toL2 x‖ ^ 2 := by
    rw [norm_sq_re, norm_sq_re]
    simp [UHF0.tr_mul_comm (star x) x]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem norm_mul_right_le (a : L2) (b : UHF0) :
    ‖toL2 (ofL2 a * b)‖ ≤ √(bound (star b)) * ‖a‖ := by
  have h1 : ‖toL2 (ofL2 a * b)‖ = ‖toL2 (star b * ofL2 (toL2 (star (ofL2 a))))‖ := by
    rw [← norm_star_eq]; simp
  rw [h1]
  refine (norm_mul_le (star b) _).trans ?_
  have h2 : ‖toL2 (star (ofL2 a))‖ = ‖a‖ := by simpa using norm_star_eq (ofL2 a)
  rw [h2]

/-- Right multiplication by an element of `UHF0` on the pre-Hilbert space. -/
noncomputable def rightMul (b : UHF0) : L2 →L[ℂ] L2 :=
  (toL2.toLinearMap ∘ₗ LinearMap.mulRight ℂ b ∘ₗ ofL2.toLinearMap).mkContinuous
    (√(bound (star b))) (fun a => norm_mul_right_le a b)

@[simp] theorem rightMul_apply (b : UHF0) (a : L2) : rightMul b a = toL2 (ofL2 a * b) := rfl

end L2

/-- Right multiplication by `b ∈ UHF0` on `HR`, which commutes with `R`. -/
noncomputable def ρ (b : UHF0) : HR →L[ℂ] HR := (L2.rightMul b).completion

theorem ρ_coe (b : UHF0) (c : L2) : ρ b (c : HR) = ((L2.toL2 (L2.ofL2 c * b) : L2) : HR) := by
  simp [ρ, ContinuousLinearMap.completion_apply_coe]

theorem rep_coe (a : UHF0) (c : L2) : rep a (c : HR) = ((L2.toL2 (a * L2.ofL2 c) : L2) : HR) := by
  simp [rep, ContinuousLinearMap.completion_apply_coe]

theorem rep_ρ_comm (a b : UHF0) : rep a * ρ b = ρ b * rep a := by
  ext c
  induction c using induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih c => simp [ρ_coe, rep_coe, mul_assoc]

theorem ρ_Ω (b : UHF0) : ρ b Ω = ((L2.toL2 b : L2) : HR) := by
  simp [Ω, ρ_coe]

theorem inner_Ω_ρ (b : UHF0) (ζ : HR) :
    ⟪Ω, ρ b ζ⟫_ℂ = ⟪((L2.toL2 (star b) : L2) : HR), ζ⟫_ℂ := by
  induction ζ using induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih c =>
    simp only [Ω, ρ_coe, Completion.inner_coe, L2.inner_def]
    simp [UHF0.tr_mul_comm b]

theorem ρ_mem_commutant (b : UHF0) :
    ρ b ∈ StarSubalgebra.centralizer ℂ (Set.range rep) := by
  rw [StarSubalgebra.mem_centralizer_iff]
  rintro _ ⟨a, rfl⟩
  exact ⟨rep_ρ_comm a b, by rw [← map_star]; exact rep_ρ_comm _ b⟩

theorem ρ_comm_of_mem {x : HR →L[ℂ] HR} (hx : x ∈ R) (b : UHF0) : x * ρ b = ρ b * x := by
  have h : x ∈ StarSubalgebra.centralizer ℂ
      (StarSubalgebra.centralizer ℂ (Set.range rep) : Set (HR →L[ℂ] HR)) := hx
  rw [StarSubalgebra.mem_centralizer_iff] at h
  exact (h _ (ρ_mem_commutant b)).1.symm

theorem exists_seq (ξ : HR) : ∃ u : ℕ → L2, Tendsto (fun n => (u n : HR)) atTop (𝓝 ξ) := by
  have : ξ ∈ closure (Set.range ((↑) : L2 → HR)) := by
    rw [(Completion.denseRange_coe (α := L2)).closure_eq]; exact Set.mem_univ _
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1 this
  choose u hu using hw
  exact ⟨u, by simpa [hu] using hlim⟩


/-- Approximating `xΩ` and `η` by elements of `UHF0`, `⟨Ω, xη⟩` is the limit of `tr(v_n u_n)`. -/
theorem tendsto_trace {x : HR →L[ℂ] HR} (hx : x ∈ R) (η : HR) (u v : ℕ → L2)
    (hu : Tendsto (fun n => (u n : HR)) atTop (𝓝 (x Ω)))
    (hv : Tendsto (fun n => (v n : HR)) atTop (𝓝 η)) :
    Tendsto (fun n => UHF0.tr (L2.ofL2 (v n) * L2.ofL2 (u n))) atTop (𝓝 ⟪Ω, x η⟫_ℂ) := by
  have h1 : Tendsto (fun n => ⟪Ω, x (v n : HR)⟫_ℂ) atTop (𝓝 ⟪Ω, x η⟫_ℂ) :=
    (continuous_const.inner (x.continuous)).continuousAt.tendsto.comp hv
  have h2 : ∀ n, x (v n : HR) = ρ (L2.ofL2 (v n)) (x Ω) := by
    intro n
    have := congrArg (fun T => T Ω) (ρ_comm_of_mem hx (L2.ofL2 (v n)))
    simp only [mul_apply_eq_comp, ρ_Ω] at this
    simpa using this
  have h3 : ∀ n, ⟪Ω, x (v n : HR)⟫_ℂ - UHF0.tr (L2.ofL2 (v n) * L2.ofL2 (u n)) =
      ⟪((L2.toL2 (star (L2.ofL2 (v n))) : L2) : HR), x Ω - (u n : HR)⟫_ℂ := by
    intro n
    rw [h2, inner_Ω_ρ, inner_sub_right]
    congr 1
    simp [Completion.inner_coe, L2.inner_def]
  have h4 : Tendsto (fun n => ⟪Ω, x (v n : HR)⟫_ℂ - UHF0.tr (L2.ofL2 (v n) * L2.ofL2 (u n)))
      atTop (𝓝 0) := by
    simp_rw [h3]
    have hb : Tendsto (fun n => ‖(v n : HR)‖) atTop (𝓝 ‖η‖) := hv.norm
    have hd : Tendsto (fun n => ‖x Ω - (u n : HR)‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := x Ω)).sub hu |>.norm
    have := hb.mul hd
    rw [mul_zero] at this
    refine squeeze_zero_norm (fun n => ?_) this
    refine (norm_inner_le_norm _ _).trans ?_
    rw [Completion.norm_coe]
    have := L2.norm_star_eq (L2.ofL2 (v n))
    simp only [L2.toL2_ofL2] at this
    rw [this, Completion.norm_coe]
  have := h1.sub h4
  simpa using this

theorem τR_mul_comm {x y : HR →L[ℂ] HR} (hx : x ∈ R) (hy : y ∈ R) :
    τR (x * y) = τR (y * x) := by
  obtain ⟨u, hu⟩ := exists_seq (x Ω)
  obtain ⟨v, hv⟩ := exists_seq (y Ω)
  have h1 := tendsto_trace hx (y Ω) u v hu hv
  have h2 := tendsto_trace hy (x Ω) v u hv hu
  have h3 : (fun n => UHF0.tr (L2.ofL2 (u n) * L2.ofL2 (v n))) =
      fun n => UHF0.tr (L2.ofL2 (v n) * L2.ofL2 (u n)) := by
    ext n; exact UHF0.tr_mul_comm _ _
  rw [h3] at h2
  exact tendsto_nhds_unique h1 h2

theorem τR_star_mul_self_eq_zero {x : HR →L[ℂ] HR} (hx : x ∈ R) (h : τR (star x * x) = 0) :
    x = 0 := by
  have hn : ‖x Ω‖ ^ 2 = 0 := by
    have : τR (star x * x) = ((‖x Ω‖ ^ 2 : ℝ) : ℂ) := by
      simp only [τR, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      simp [inner_self_eq_norm_sq_to_K]
    rw [this] at h; exact_mod_cast h
  have hz : x Ω = 0 := by simpa using hn
  ext ζ
  induction ζ using induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih c =>
    have := congrArg (fun T => T Ω) (ρ_comm_of_mem hx (L2.ofL2 c))
    simp only [mul_apply_eq_comp, ρ_Ω, hz, map_zero] at this
    simpa using this

/-! ## Ultrapower definitions -/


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

noncomputable instance instStarRω (ω : Ultrafilter ℕ) : Star (Rω ω) where
  star := Quotient.map' (fun f : Ell => star f) (by
    intro a b h
    have h' : a - b ∈ nullIdeal ω := (TwoSidedIdeal.rel_iff _ _ _).1 h
    refine (TwoSidedIdeal.rel_iff _ _ _).2 ?_
    have e : star a - star b = star (a - b) := (star_sub a b).symm
    rw [e, mem_nullIdeal]
    refine ((mem_nullIdeal _).1 h').congr (fun n => ?_)
    exact (norm2_star ((a - b).2.1 n)).symm)

/-! ## Statement definitions -/


open Filter Topology
open scoped ComplexOrder InnerProductSpace

/-- A von Neumann algebra `M ⊆ B(H)` with a faithful normal tracial state `τ`, whose center is
trivial and which is infinite dimensional, that is, a II_1 factor. Normality of `τ` is expressed by
the standard form `τ(a) = ∑ₖ ⟨ξₖ, a ξₖ⟩` with `∑ ‖ξₖ‖² < ∞`. -/
structure IsII₁Factor {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℂ) : Prop where
  map_one : τ 1 = 1
  map_add : ∀ a b, τ (a + b) = τ a + τ b
  map_smul : ∀ (c : ℂ) (a : M.toStarSubalgebra), τ (c • a) = c * τ a
  trace : ∀ a b, τ (a * b) = τ (b * a)
  nonneg : ∀ a, 0 ≤ τ (star a * a)
  faithful : ∀ a, τ (star a * a) = 0 → a = 0
  normal : ∃ ξ : ℕ → H, Summable (fun k => ‖ξ k‖ ^ 2) ∧
    ∀ a : M.toStarSubalgebra, HasSum (fun k => ⟪ξ k, (a : H →L[ℂ] H) (ξ k)⟫_ℂ) (τ a)
  factor : ∀ z : H →L[ℂ] H, z ∈ M → (∀ a : M.toStarSubalgebra, z * (a : H →L[ℂ] H) = (a : H →L[ℂ] H) * z) →
    ∃ c : ℂ, z = c • 1
  infinite : ¬ FiniteDimensional ℂ M.toStarSubalgebra

/-- A trace-preserving unital `*`-homomorphism `M → R^ω`, where the trace of `R^ω` is the limit
along `ω` of `τ_R` of any representing sequence. -/
def TracialEmbedding {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℂ) (ω : Ultrafilter ℕ) : Prop :=
  ∃ π : M.toStarSubalgebra →⋆ₐ[ℂ] Rω ω, ∀ (a : M.toStarSubalgebra) (f : Ell),
    ((f : Ell) : (nullIdeal ω).ringCon.Quotient) = π a →
      Tendsto (fun n => τR (f.1 n)) (ω : Filter ℕ) (𝓝 (τ a))

/-! ## Definitional transport from the proved library theorem -/

private noncomputable def ellToLibrary (f : Ell) : NonmatricialTrace.Connes.Ell where
  val := f.1
  property := by
    refine ⟨?_, f.2.2⟩
    intro n
    exact f.2.1 n

private noncomputable def ellFromLibrary (f : NonmatricialTrace.Connes.Ell) : Ell where
  val := f.1
  property := by
    refine ⟨?_, f.2.2⟩
    intro n
    exact f.2.1 n

private theorem norm2_ellToLibrary (f : Ell) (n : ℕ) :
    NonmatricialTrace.Connes.norm2 ((ellToLibrary f).1 n) = norm2 (f.1 n) := rfl

private theorem norm2_ellFromLibrary (f : NonmatricialTrace.Connes.Ell) (n : ℕ) :
    norm2 ((ellFromLibrary f).1 n) = NonmatricialTrace.Connes.norm2 (f.1 n) := rfl

private theorem τR_ellFromLibrary (f : NonmatricialTrace.Connes.Ell) (n : ℕ) :
    τR ((ellFromLibrary f).1 n) = NonmatricialTrace.Connes.τR (f.1 n) := rfl

private noncomputable def rωToLibrary (ω : Ultrafilter ℕ) (x : Rω ω) :
    NonmatricialTrace.Connes.Rω ω :=
  Quotient.map' (fun f : Ell => ellToLibrary f) (by
      intro a b hab
      apply (TwoSidedIdeal.rel_iff _ _ _).2
      rw [NonmatricialTrace.Connes.mem_nullIdeal]
      have h : a - b ∈ nullIdeal ω := (TwoSidedIdeal.rel_iff _ _ _).1 hab
      have ht := (mem_nullIdeal (ω := ω) (a - b)).1 h
      change Tendsto (fun n => NonmatricialTrace.Connes.norm2
        ((ellToLibrary (a - b)).1 n)) (ω : Filter ℕ) (𝓝 0)
      simpa only [norm2_ellToLibrary] using ht) x

private noncomputable def rωFromLibrary (ω : Ultrafilter ℕ)
    (x : NonmatricialTrace.Connes.Rω ω) : Rω ω :=
  Quotient.map' (fun f : NonmatricialTrace.Connes.Ell => ellFromLibrary f) (by
      intro a b hab
      apply (TwoSidedIdeal.rel_iff _ _ _).2
      rw [mem_nullIdeal]
      have h : a - b ∈ NonmatricialTrace.Connes.nullIdeal ω :=
        (TwoSidedIdeal.rel_iff _ _ _).1 hab
      have ht := (NonmatricialTrace.Connes.mem_nullIdeal (ω := ω) (a - b)).1 h
      change Tendsto (fun n => norm2 ((ellFromLibrary (a - b)).1 n))
        (ω : Filter ℕ) (𝓝 0)
      simpa only [norm2_ellFromLibrary] using ht) x

private noncomputable def rωToLibraryHom (ω : Ultrafilter ℕ) :
    Rω ω →⋆ₐ[ℂ] NonmatricialTrace.Connes.Rω ω where
  toFun := rωToLibrary ω
  map_one' := by
    change (((ellToLibrary (1 : Ell) : NonmatricialTrace.Connes.Ell) :
      NonmatricialTrace.Connes.Rω ω)) = ((1 : NonmatricialTrace.Connes.Ell) :
        NonmatricialTrace.Connes.Rω ω)
    rfl
  map_mul' x y := by
    refine Quotient.inductionOn₂' x y ?_
    intro f g
    change (((ellToLibrary (f * g) : NonmatricialTrace.Connes.Ell) :
      NonmatricialTrace.Connes.Rω ω)) =
        (((ellToLibrary f * ellToLibrary g : NonmatricialTrace.Connes.Ell) :
          NonmatricialTrace.Connes.Rω ω))
    rfl
  map_zero' := by
    change (((ellToLibrary (0 : Ell) : NonmatricialTrace.Connes.Ell) :
      NonmatricialTrace.Connes.Rω ω)) = ((0 : NonmatricialTrace.Connes.Ell) :
        NonmatricialTrace.Connes.Rω ω)
    rfl
  map_add' x y := by
    refine Quotient.inductionOn₂' x y ?_
    intro f g
    change (((ellToLibrary (f + g) : NonmatricialTrace.Connes.Ell) :
      NonmatricialTrace.Connes.Rω ω)) =
        (((ellToLibrary f + ellToLibrary g : NonmatricialTrace.Connes.Ell) :
          NonmatricialTrace.Connes.Rω ω))
    rfl
  commutes' r := by
    change (((ellToLibrary (algebraMap ℂ Ell r) : NonmatricialTrace.Connes.Ell) :
      NonmatricialTrace.Connes.Rω ω)) =
        ((algebraMap ℂ NonmatricialTrace.Connes.Ell r : NonmatricialTrace.Connes.Ell) :
          NonmatricialTrace.Connes.Rω ω)
    rfl
  map_star' x := by
    refine Quotient.inductionOn' x ?_
    intro f
    change (((ellToLibrary (star f) : NonmatricialTrace.Connes.Ell) :
      NonmatricialTrace.Connes.Rω ω)) =
        ((star (ellToLibrary f) : NonmatricialTrace.Connes.Ell) :
          NonmatricialTrace.Connes.Rω ω)
    rfl

private theorem rωToLibrary_leftInverse (ω : Ultrafilter ℕ) :
    Function.LeftInverse (rωFromLibrary ω) (rωToLibrary ω) := by
  intro x
  refine Quotient.inductionOn' x ?_
  intro f
  change (((ellFromLibrary (ellToLibrary f) : Ell) : Rω ω)) = ((f : Ell) : Rω ω)
  rfl


/-- **Failure of Connes' embedding conjecture.**  A separable II₁ factor admits no
trace-preserving embedding into `R^ω` for any nonprincipal ultrafilter `ω` on `ℕ`. -/
theorem exists_II1_factor_not_embeddable :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℂ),
      IsII₁Factor M τ ∧
      ∀ ω : Ultrafilter ℕ, (ω : Filter ℕ) ≤ Filter.cofinite → ¬ TracialEmbedding M τ ω :=
by
  obtain ⟨H, _, _, _, _, M, τ, hM, hno⟩ :=
    NonmatricialTrace.Connes.exists_II1_factor_not_embeddable
  refine ⟨H, ‹_›, ‹_›, ‹_›, ‹_›, M, τ, ?_, ?_⟩
  · exact
      { map_one := hM.map_one
        map_add := hM.map_add
        map_smul := hM.map_smul
        trace := hM.trace
        nonneg := hM.nonneg
        faithful := hM.faithful
        normal := hM.normal
        factor := hM.factor
        infinite := hM.infinite }
  · intro ω hω ⟨π, hπ⟩
    apply hno ω hω
    let π' : M.toStarSubalgebra →⋆ₐ[ℂ] NonmatricialTrace.Connes.Rω ω :=
      (rωToLibraryHom ω).comp π
    refine ⟨π', ?_⟩
    intro a f hf
    let f0 : Ell := ellFromLibrary f
    have hf0 : ((f0 : Ell) : Rω ω) = π a := by
      apply (rωToLibrary_leftInverse ω).injective
      change ((f : NonmatricialTrace.Connes.Ell) : NonmatricialTrace.Connes.Rω ω) =
        rωToLibrary ω (π a)
      exact hf
    have ht := hπ a f0 hf0
    simpa only [f0, τR_ellFromLibrary] using ht

end NonmatricialTrace.ConnesChallenge
