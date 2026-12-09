/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene

The density argument for the trace follows the idea of `traceState_mul_comm` in
`MIPRE/Background/Repetition/CommutingRepetition/Tracial/CStarLayer.lean` of MIPRE
(https://github.com/vidick/MIPRE-formalization, commit 5926bdff5db621f44682a101007ef2fe3ae8d970).
That file is vendored in MIPRE from the commuting-repetition project. No text is copied. The GNS construction of MIPRE is used through `GNS.State`, `GNS.lift` and
`stateStrategy`.
-/
module

public import MIPRE.Foundations.Tsirelson.Closed
public import NonmatricialTrace.Tracial.Cone

@[expose] public section

/-!
# GNS realisation of a tracial synchronous cone state

Ordinary one-family cone positivity gives a GNS representation. The additional
pairwise-orthogonality ideal makes its measurements projective, and the linear
commutator constraints make the vector state on the norm-closed operator
algebra tracial. No bipartite representation or Tomita–Takesaki theory is used.

The final section packages the result as a genuine `CommutingStrategy`: the
algebra is the norm closure of the image of the GNS representation, the state is
the cyclic vector state, and the measurement family is the transported
projective family. Its value is the original cone-state value, so every tracial
cone state gives a commuting strategy with the same value.

The GNS construction is that of `MIPRE/Foundations/GNS.lean` through
`MIPRE.Tsirelson.stateStrategy`. MIPRE goes only from a tracial strategy to a
commuting-operator strategy.
-/

noncomputable section

namespace NonmatricialTrace.Tracial

open MIPRE MIPRE.Tsirelson

namespace Tsirelson

open NCPoly ComplexConjugate GNS
open scoped InnerProductSpace

section GNS

variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A]
  {L : NCPoly (SyncGen X A) →ₗ[ℂ] ℂ} (hL : IsTracialConeState L)

/-- Evaluation as a star-algebra homomorphism into bounded operators. -/
def stratEvalStar (S : CommutingOperatorStrategy X Empty A Empty) :
    NCPoly (SyncGen X A) →⋆ₐ[ℂ] (S.H →L[ℂ] S.H) :=
  NCPoly.evalStar (stratEval S) (fun g => (stratEval_isPositive S g).isSelfAdjoint)

/-- The uncompleted GNS operator algebra. -/
def gnsRange (S : CommutingOperatorStrategy X Empty A Empty) :
    StarSubalgebra ℂ (S.H →L[ℂ] S.H) :=
  StarAlgHom.range (stratEvalStar S)

/-- Its norm closure. -/
def gnsCompletion (S : CommutingOperatorStrategy X Empty A Empty) :
    StarSubalgebra ℂ (S.H →L[ℂ] S.H) :=
  (gnsRange S).topologicalClosure

/-- The GNS completion is a unital C*-algebra. -/
noncomputable instance instCStarAlgebraGnsCompletion
    (S : CommutingOperatorStrategy X Empty A Empty) : CStarAlgebra (gnsCompletion S) :=
  StarSubalgebra.cstarAlgebra (gnsCompletion S)
    (h_closed := StarSubalgebra.isClosed_topologicalClosure (gnsRange S))

/-! The ring, star-ring and module structures on the completion inherited from
this C*-algebra structure. They are registered locally so that the trace and the
measurement, which `CommutingStrategy` expects under exactly these instances,
are elaborated with the same instance arguments. -/

/-- The Ring structure of the completion, from its C*-algebra structure. -/
local instance (priority := 10000) instRingGnsCompletion
    (S : CommutingOperatorStrategy X Empty A Empty) : Ring (gnsCompletion S) :=
  (instCStarAlgebraGnsCompletion S).toRing

/-- The Star ring structure of the completion, from its C*-algebra structure. -/
local instance (priority := 10000) instStarRingGnsCompletion
    (S : CommutingOperatorStrategy X Empty A Empty) : StarRing (gnsCompletion S) :=
  (instCStarAlgebraGnsCompletion S).toStarRing

/-- The Module structure of the completion, from its C*-algebra structure. -/
local instance (priority := 10000) instModuleGnsCompletion
    (S : CommutingOperatorStrategy X Empty A Empty) : Module ℂ (gnsCompletion S) :=
  (CStarAlgebra.toNonUnitalCStarAlgebra (gnsCompletion S)).toModule

/-- The GNS form of the cone state. -/
abbrev coneForm : GNS.PSDForm (NCPoly (SyncGen X A)) :=
  hL.toIsConeState.toState.form

/-- The ordinary GNS strategy of a projective synchronous cone state. -/
abbrev coneStrategy : CommutingOperatorStrategy X Empty A Empty :=
  stateStrategy hL.toIsConeState

omit [DecidableEq A] in
/-- The GNS vector `ι v`, typed as an element of the strategy's Hilbert space. -/
def ιc (v : NCPoly (SyncGen X A)) : (coneStrategy hL).H := GNS.ι (coneForm hL) v

omit [DecidableEq A] in
theorem ιc_zero : ιc hL (0 : NCPoly (SyncGen X A)) = 0 :=
  UniformSpace.Completion.coe_zero

omit [DecidableEq A] in
theorem ιc_add (a b : NCPoly (SyncGen X A)) : ιc hL (a + b) = ιc hL a + ιc hL b :=
  GNS.ι_add _ a b

omit [DecidableEq A] in
theorem ιc_smul (c : ℂ) (v : NCPoly (SyncGen X A)) :
    ιc hL (c • v) = c • ιc hL v :=
  UniformSpace.Completion.coe_smul c (GNS.toPre (coneForm hL) v)

omit [DecidableEq A] in
theorem coneStrategy_ψ_c : (coneStrategy hL).ψ = ιc hL (1 : NCPoly (SyncGen X A)) := rfl

omit [DecidableEq A] in
/-- Left multiplication by a generator acts on `ι v` as multiplication of
polynomials. This is the key computation: the GNS lift of multiplication by a
letter is exactly multiplication by that letter in the representation. -/
theorem coneStrategy_E_apply_ι (x : X) (a : A) (v : NCPoly (SyncGen X A)) :
    (coneStrategy hL).E x a (GNS.ι (coneForm hL) v) =
      GNS.ι (coneForm hL) (syncE x a * v) := by
  change GNS.lift (hL.toIsConeState.toState.form)
    (LinearMap.mulLeft ℂ ((hL.toIsConeState.genData).e x a))
    ((hL.toIsConeState.genData).e_bdd x a)
    (GNS.ι (hL.toIsConeState.toState.form) v) =
    GNS.ι (hL.toIsConeState.toState.form) (syncE x a * v)
  rw [GNS.lift_ι]
  rfl

omit [DecidableEq A] in
theorem coneStrategy_E_apply_ιc (x : X) (a : A) (v : NCPoly (SyncGen X A)) :
    (coneStrategy hL).E x a (ιc hL v) = ιc hL (syncE x a * v) :=
  coneStrategy_E_apply_ι hL x a v

omit [Fintype X] [DecidableEq A] in
/-- Evaluation at a normalisation or orthogonality relation is zero on the GNS
form. -/
theorem coneStrategy_relation_null (ρ : NCPoly (SyncGen X A))
    (hρ : ρ ∈ syncRels X A) (s : NCPoly (SyncGen X A)) :
    hL.toIsConeState.toState.form.B (ρ * s) (ρ * s) = 0 := by
  apply hL.toIsConeState.toState.null_of_ideal
  intro u v
  exact hL.map_eq_zero_of_mem_syncRelSpan
    (NCPoly.mul_mem_relSpan (NCPoly.mem_relSpan_of_mem hρ) u v)

omit [DecidableEq A] in
/-- Distinct answers give orthogonal operators in the GNS representation. -/
theorem coneStrategy_E_mul_E_of_ne (x : X) {a b : A} (hab : a ≠ b) :
    (coneStrategy hL).E x a * (coneStrategy hL).E x b = 0 := by
  refine GNS.ext_ι hL.toIsConeState.toState.form ?_
  intro s
  change ((coneStrategy hL).E x a * (coneStrategy hL).E x b) (ιc hL s) =
    (0 : (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H) (ιc hL s)
  rw [mul_apply_eq_comp, coneStrategy_E_apply_ιc, coneStrategy_E_apply_ιc,
    zero_apply, ← mul_assoc]
  exact GNS.ι_eq_zero_of_null _ (coneStrategy_relation_null hL (syncE x a * syncE x b)
    (Or.inr ⟨x, a, b, hab, rfl⟩) s)

omit [DecidableEq A] in
/-- Normalisation and orthogonality make every GNS effect idempotent. -/
theorem coneStrategy_E_mul_self (x : X) (a : A) :
    (coneStrategy hL).E x a * (coneStrategy hL).E x a = (coneStrategy hL).E x a := by
  classical
  calc
    _ = ∑ b : A, (coneStrategy hL).E x b * (coneStrategy hL).E x a := by
      symm
      apply Finset.sum_eq_single a
      · intro b _ hba
        exact coneStrategy_E_mul_E_of_ne hL x hba
      · intro ha
        exact False.elim (ha (Finset.mem_univ a))
    _ = (coneStrategy hL).E x a := by
      rw [← Finset.sum_mul, (coneStrategy hL).E_sum, one_mul]

/-- The unique GNS measurement family is projective. -/
def coneGNSMeasurement : ProjectiveMeasurement X A
    ((coneStrategy hL).H →L[ℂ] (coneStrategy hL).H) where
  M x a := (coneStrategy hL).E x a
  selfAdjoint x a := ((coneStrategy hL).E_pos x a).isSelfAdjoint
  projective x a := coneStrategy_E_mul_self hL x a
  normalized x := (coneStrategy hL).E_sum x

/-! ## The cyclic vector state and the operator action -/

omit [DecidableEq A] in
/-- The GNS strategy has the predicted cyclic vector `ι 1`. -/
theorem coneStrategy_ψ :
    (coneStrategy hL).ψ = GNS.ι (coneForm hL) (1 : NCPoly (SyncGen X A)) := rfl

/-- The vector state of the cyclic GNS vector, as a continuous linear functional on
bounded operators. -/
noncomputable def gnsVecState (S : CommutingOperatorStrategy X Empty A Empty) :
    (S.H →L[ℂ] S.H) →L[ℂ] ℂ :=
  (innerSL ℂ S.ψ).comp (ContinuousLinearMap.apply ℂ S.H S.ψ)

omit [DecidableEq A] in
/-- The vector state, applied. -/
@[simp] theorem gnsVecState_apply (S : CommutingOperatorStrategy X Empty A Empty)
    (T : S.H →L[ℂ] S.H) : gnsVecState S T = ⟪S.ψ, T S.ψ⟫_ℂ := by
  rw [gnsVecState, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply]

omit [Fintype X] [DecidableEq A] in
/-- The inner product of two GNS vectors against the cyclic cone state. -/
theorem coneForm_inner_ι (a b : NCPoly (SyncGen X A)) :
    ⟪GNS.ι (coneForm hL) a, GNS.ι (coneForm hL) b⟫_ℂ = L (star a * b) := by
  simpa using GNS.State.inner_ι (φ := hL.toIsConeState.toState) a b

omit [Fintype X] [DecidableEq A] in
/-- `ι` commutes with complex scalar multiplication. -/
theorem gns_iota_smul (c : ℂ) (v : NCPoly (SyncGen X A)) :
    GNS.ι (coneForm hL) (c • v) = c • GNS.ι (coneForm hL) v := by
  rw [GNS.ι, GNS.ι]
  exact UniformSpace.Completion.coe_smul c (GNS.toPre (coneForm hL) v)

omit [DecidableEq A] in
/-- A generator's lift acts on `ι v` by left multiplication. -/
theorem stratEval_gen_ιc (g : SyncGen X A) (v : NCPoly (SyncGen X A)) :
    stratEval (coneStrategy hL) g (ιc hL v) = ιc hL (NCPoly.gen g * v) := by
  rcases g with ⟨x, a⟩ | ⟨y, b⟩
  · exact coneStrategy_E_apply_ιc hL x a v
  · exact y.elim

omit [DecidableEq A] in
theorem stratEval_single_one_ιc (w : FreeMonoid (SyncGen X A))
    (v : NCPoly (SyncGen X A)) :
    NCPoly.eval (stratEval (coneStrategy hL)) (NCPoly.single w 1) (ιc hL v) =
      ιc hL (NCPoly.single w 1 * v) := by
  induction w using FreeMonoid.inductionOn' with
  | one => rw [← NCPoly.one_def, map_one, one_apply_eq_self, one_mul]
  | of_mul g w ih =>
    rw [NCPoly.single_of_mul, map_mul, NCPoly.eval_gen, mul_apply_eq_comp, ih,
      stratEval_gen_ιc hL, ← mul_assoc]

omit [DecidableEq A] in
theorem eval_mul_ιc (u v : NCPoly (SyncGen X A)) :
    NCPoly.eval (stratEval (coneStrategy hL)) u (ιc hL v) = ιc hL (u * v) := by
  induction u using NCPoly.induction_linear with
  | zero => rw [map_zero, zero_apply, zero_mul, ιc_zero]
  | add a b ha hb =>
    rw [map_add, add_apply, add_mul, ιc_add, ha, hb]
  | single w c =>
    rw [NCPoly.single_eq_smul_single_one, map_smul, smul_apply,
      stratEval_single_one_ιc hL, smul_mul_assoc, ιc_smul hL]

omit [DecidableEq A] in
/-- A generator's lift acts on `ι v` by left multiplication. -/
theorem stratEval_gen_ι (g : SyncGen X A) (v : NCPoly (SyncGen X A)) :
    stratEval (coneStrategy hL) g (GNS.ι (coneForm hL) v) =
      GNS.ι (coneForm hL) (NCPoly.gen g * v) :=
  stratEval_gen_ιc hL g v

omit [DecidableEq A] in
/-- A monomial with coefficient one acts on `ι v` by left multiplication. -/
theorem stratEval_single_one_ι (w : FreeMonoid (SyncGen X A))
    (v : NCPoly (SyncGen X A)) :
    NCPoly.eval (stratEval (coneStrategy hL)) (NCPoly.single w 1)
        (GNS.ι (coneForm hL) v) =
      GNS.ι (coneForm hL) (NCPoly.single w 1 * v) :=
  stratEval_single_one_ιc hL w v

omit [DecidableEq A] in
/-- Evaluation of any polynomial acts on `ι v` by left multiplication. -/
theorem eval_mul_ι (u v : NCPoly (SyncGen X A)) :
    NCPoly.eval (stratEval (coneStrategy hL)) u (GNS.ι (coneForm hL) v) =
      GNS.ι (coneForm hL) (u * v) :=
  eval_mul_ιc hL u v

omit [DecidableEq A] in
theorem stratEvalStar_mul_ιc (u v : NCPoly (SyncGen X A)) :
    stratEvalStar (coneStrategy hL) u (ιc hL v) = ιc hL (u * v) := by
  rw [stratEvalStar, NCPoly.evalStar_apply]
  exact eval_mul_ιc hL u v

omit [DecidableEq A] in
theorem coneForm_inner_ιc (a b : NCPoly (SyncGen X A)) :
    ⟪ιc hL a, ιc hL b⟫_ℂ = L (star a * b) :=
  coneForm_inner_ι hL a b

omit [DecidableEq A] in
/-- The star-algebra evaluation acts on `ι v` by left multiplication. -/
theorem stratEvalStar_mul_ι (u v : NCPoly (SyncGen X A)) :
    stratEvalStar (coneStrategy hL) u (GNS.ι (coneForm hL) v) =
      GNS.ι (coneForm hL) (u * v) :=
  stratEvalStar_mul_ιc hL u v

omit [DecidableEq A] in
/-- The vector state is tracial on the dense image of the representation. -/
theorem gnsVecState_range_comm (u v : NCPoly (SyncGen X A)) :
    gnsVecState (coneStrategy hL)
        (stratEvalStar (coneStrategy hL) u * stratEvalStar (coneStrategy hL) v) =
      gnsVecState (coneStrategy hL)
        (stratEvalStar (coneStrategy hL) v * stratEvalStar (coneStrategy hL) u) := by
  rw [gnsVecState_apply, gnsVecState_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    coneStrategy_ψ_c hL]
  simp only [stratEvalStar_mul_ιc hL, mul_one, coneForm_inner_ιc hL]
  simpa only [star_one, one_mul] using hL.map_mul_comm u v

omit [DecidableEq A] in
/-- The vector state is tracial on the norm closure of the representation. -/
theorem gnsVecState_mul_comm (m n : gnsCompletion (coneStrategy hL)) :
    gnsVecState (coneStrategy hL)
        ((m : (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H) *
          (n : (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H)) =
      gnsVecState (coneStrategy hL)
        ((n : (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H) *
          (m : (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H)) := by
  refine eqOn_closure₂'
    (s := (gnsRange (coneStrategy hL) : Set ((coneStrategy hL).H →L[ℂ] (coneStrategy hL).H)))
    (t := (gnsRange (coneStrategy hL) : Set ((coneStrategy hL).H →L[ℂ] (coneStrategy hL).H)))
    (f := fun x y => gnsVecState (coneStrategy hL) (x * y))
    (g := fun x y => gnsVecState (coneStrategy hL) (y * x)) ?_ ?_ ?_ ?_ ?_
    (m : (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H) m.2
    (n : (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H) n.2
  · intro x hx y hy
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact gnsVecState_range_comm hL u v
  · intro x
    exact (gnsVecState (coneStrategy hL)).continuous.comp
      (continuous_const.mul continuous_id)
  · intro y
    exact (gnsVecState (coneStrategy hL)).continuous.comp
      (continuous_id.mul continuous_const)
  · intro x
    exact (gnsVecState (coneStrategy hL)).continuous.comp
      (continuous_id.mul continuous_const)
  · intro y
    exact (gnsVecState (coneStrategy hL)).continuous.comp
      (continuous_const.mul continuous_id)

/-! ## The C*-algebra and its tracial state -/

/-- The vector state, restricted to the completion. -/
noncomputable def gnsTraceLinear (S : CommutingOperatorStrategy X Empty A Empty) :
    gnsCompletion S →ₗ[ℂ] ℂ where
  toFun x := gnsVecState S (x : S.H →L[ℂ] S.H)
  map_add' x y := by
    rw [show ((x + y : gnsCompletion S) : S.H →L[ℂ] S.H) =
      (x : S.H →L[ℂ] S.H) + (y : S.H →L[ℂ] S.H) from rfl, map_add]
  map_smul' c x := by
    rw [show ((c • x : gnsCompletion S) : S.H →L[ℂ] S.H) =
      c • (x : S.H →L[ℂ] S.H) from rfl, map_smul]
    rfl

omit [DecidableEq A] in
/-- The restricted vector state, applied. -/
@[simp] theorem gnsTraceLinear_apply (S : CommutingOperatorStrategy X Empty A Empty)
    (x : gnsCompletion S) :
    gnsTraceLinear S x = gnsVecState S (x : S.H →L[ℂ] S.H) := rfl

/-- **The normalised positive tracial state on the GNS completion**, given by the
cyclic vector. -/
noncomputable def coneGNSTrace :
    TracialState (gnsCompletion (coneStrategy hL)) where
  toLinearMap := gnsTraceLinear (coneStrategy hL)
  nonneg' m := by
    let : InnerProductSpace ℂ (coneStrategy hL).H := (coneStrategy hL).innerProductSpace
    let x : (coneStrategy hL).H :=
      (m : (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H) (coneStrategy hL).ψ
    have hcoe : (((star m * m : gnsCompletion (coneStrategy hL)) :
        (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H)) =
        star (m : (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H) *
          (m : (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H) := rfl
    have hval : gnsTraceLinear (coneStrategy hL) (star m * m) = ⟪x, x⟫_ℂ := by
      rw [gnsTraceLinear_apply, hcoe, gnsVecState_apply, mul_apply_eq_comp,
        show star (m : (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H) =
          ContinuousLinearMap.adjoint
            (m : (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H) from
          ContinuousLinearMap.star_eq_adjoint _,
        ContinuousLinearMap.adjoint_inner_right]
    rw [hval, Complex.le_def]
    constructor
    · simpa only [Complex.zero_re, RCLike.re_to_complex] using
        inner_self_nonneg (𝕜 := ℂ) (x := x)
    · simpa only [Complex.zero_im, RCLike.im_to_complex] using
        (inner_self_im (𝕜 := ℂ) (x := x)).symm
  map_one' := by
    rw [gnsTraceLinear_apply, gnsVecState_apply]
    have hcoe : (((1 : gnsCompletion (coneStrategy hL)) :
        (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H)) = 1 := rfl
    rw [hcoe, one_apply_eq_self, inner_self_eq_norm_sq_to_K, (coneStrategy hL).ψ_norm]
    norm_num
  map_mul_comm' m n := by
    have hcoe : (((m * n : gnsCompletion (coneStrategy hL)) :
        (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H)) =
        (m : (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H) *
          (n : (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H) := rfl
    have hcoe' : (((n * m : gnsCompletion (coneStrategy hL)) :
        (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H)) =
        (n : (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H) *
          (m : (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H) := rfl
    rw [gnsTraceLinear_apply, gnsTraceLinear_apply, hcoe, hcoe']
    exact gnsVecState_mul_comm hL m n

omit [DecidableEq A] in
/-- The `TracialState` unfolds to the vector state. -/
@[simp] theorem coneGNSTrace_apply (x : gnsCompletion (coneStrategy hL)) :
    coneGNSTrace hL x = gnsVecState (coneStrategy hL)
      (x : (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H) := rfl

/-! ## The measurement in the completion -/

omit [DecidableEq A] in
/-- The GNS effect of a generator lies in the completion. -/
theorem coneGNSMeasurement_mem (x : X) (a : A) :
    (coneGNSMeasurement hL).M x a ∈ gnsCompletion (coneStrategy hL) := by
  refine StarSubalgebra.le_topologicalClosure (gnsRange (coneStrategy hL)) ?_
  exact ⟨syncE x a, by simp [coneGNSMeasurement, stratEvalStar, syncE, stratEval]⟩

/-- The transported projective measurement in the GNS completion. -/
noncomputable def coneGNSCompletionMeasurement :
    ProjectiveMeasurement X A (gnsCompletion (coneStrategy hL)) where
  M x a := ⟨(coneGNSMeasurement hL).M x a, coneGNSMeasurement_mem hL x a⟩
  selfAdjoint x a := by
    apply Subtype.ext
    simpa using (coneGNSMeasurement hL).selfAdjoint x a
  projective x a := by
    apply Subtype.ext
    simpa using (coneGNSMeasurement hL).projective x a
  normalized x := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simpa using (coneGNSMeasurement hL).normalized x

omit [DecidableEq A] in
/-- The coercion of the transported effect is the original GNS effect. -/
@[simp] theorem coneGNSCompletionMeasurement_coe (x : X) (a : A) :
    ((coneGNSCompletionMeasurement hL).M x a :
        (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H) =
      (coneGNSMeasurement hL).M x a := rfl

omit [DecidableEq A] in
/-- The transported measurement acts on `ι v` by left multiplication. -/
theorem coneGNSCompletionMeasurement_apply_ι (x : X) (a : A)
    (v : NCPoly (SyncGen X A)) :
    ((coneGNSCompletionMeasurement hL).M x a :
        (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H) (GNS.ι (coneForm hL) v) =
      GNS.ι (coneForm hL) (syncE x a * v) :=
  coneStrategy_E_apply_ι hL x a v

omit [DecidableEq A] in
theorem coneGNSCompletionMeasurement_apply_ιc (x : X) (a : A)
    (v : NCPoly (SyncGen X A)) :
    ((coneGNSCompletionMeasurement hL).M x a :
        (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H) (ιc hL v) =
      ιc hL (syncE x a * v) :=
  coneStrategy_E_apply_ιc hL x a v

omit [DecidableEq A] in
/-- The trace of a product of two transported effects is the cone state on the
product of the corresponding letters. -/
theorem coneGNSTrace_measurement_mul (x y : X) (a b : A) :
    coneGNSTrace hL ((coneGNSCompletionMeasurement hL).M x a *
        (coneGNSCompletionMeasurement hL).M y b) =
      L (syncE x a * syncE y b) := by
  have hcoe : ((((coneGNSCompletionMeasurement hL).M x a *
      (coneGNSCompletionMeasurement hL).M y b : gnsCompletion (coneStrategy hL)) :
        (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H)) =
      ((coneGNSCompletionMeasurement hL).M x a :
          (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H) *
        ((coneGNSCompletionMeasurement hL).M y b :
          (coneStrategy hL).H →L[ℂ] (coneStrategy hL).H) := rfl
  rw [coneGNSTrace_apply, hcoe, gnsVecState_apply, mul_apply_eq_comp,
    coneStrategy_ψ_c hL, coneGNSCompletionMeasurement_apply_ιc hL (v := (1 : NCPoly (SyncGen X A))),
    mul_one, coneGNSCompletionMeasurement_apply_ιc hL (v := syncE y b), coneForm_inner_ιc hL]
  simp

/-! ## The commuting strategy -/

/-- **The GNS C\*-strategy of a tracial cone state.** -/
noncomputable def coneCommutingStrategy (G : SynchronousGame X A) :
    CommutingStrategy G where
  alg := gnsCompletion (coneStrategy hL)
  cstarAlgebra := instCStarAlgebraGnsCompletion (coneStrategy hL)
  τ := coneGNSTrace hL
  P := coneGNSCompletionMeasurement hL

/-- **The value of the GNS C\*-strategy is the cone-state value.** -/
theorem value_coneCommutingStrategy (G : SynchronousGame X A) :
    (coneCommutingStrategy hL G).value = (L (syncGamePoly G)).re := by
  rw [CommutingStrategy.value]
  change tracialValue G (coneGNSTrace hL) (coneGNSCompletionMeasurement hL) =
    (L (syncGamePoly G)).re
  rw [tracialValue, syncGamePoly, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul, coneGNSTrace_measurement_mul]
  by_cases h : G.D x y a b = true
  · simp [h]
  · simp [h]

end GNS

variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A]
  {L : NCPoly (SyncGen X A) →ₗ[ℂ] ℂ}

/-- **Every tracial cone state is bounded by the commuting value.** The
`tracialConeValue` supremum bound is the `iSup` of this pointwise statement. -/
theorem re_syncGamePoly_le_commValue (hL : IsTracialConeState L)
    (G : SynchronousGame X A) :
    (L (syncGamePoly G)).re ≤ commValue G := by
  rw [← value_coneCommutingStrategy hL G]
  exact le_ciSup (CommutingStrategy.bddAbove_range_value G) (coneCommutingStrategy hL G)

end Tsirelson

end NonmatricialTrace.Tracial

end
