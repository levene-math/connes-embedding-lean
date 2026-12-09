/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
Universal C*-algebras on generators and relations, written by the author for this project.
-/

module
public import Mathlib
public import UnivCStar.Defs

@[expose] public section

/-!
# The universal C*-algebra and its universal property

Source: Murphy 6.1 (enveloping C*-algebra), Blackadar II.8.3.1.
-/

namespace UnivCStar

universe u

variable {ι : Type u}

/-- The enveloping C*-algebra of a *-algebra `A` with a C*-seminorm `p`
(Murphy 6.1): a C*-algebra `E` with a *-homomorphism `i : A → E` of dense range and
`‖i a‖ = p a`. -/
structure Enveloping (A : Type u) [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (p : A → ℝ) where
  /-- The completion. -/
  E : Type u
  [cstar : CStarAlgebra E]
  /-- The canonical map. -/
  i : A →⋆ₐ[ℂ] E
  dense : DenseRange i
  norm_eq : ∀ a, ‖i a‖ = p a

attribute [instance] Enveloping.cstar

lemma cstar_seminorm_zero {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]
    (p : A → ℝ) (hp : IsCStarSeminorm A p) : p 0 = 0 := by
  simpa using hp.smul 0 0

lemma cstar_seminorm_neg {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]
    (p : A → ℝ) (hp : IsCStarSeminorm A p) (a : A) : p (-a) = p a := by
  calc
    p (-a) = p ((-1 : ℂ) • a) := by simp
    _ = ‖(-1 : ℂ)‖ * p a := hp.smul (-1) a
    _ = p a := by simp

lemma cstar_seminorm_nonneg {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]
    (p : A → ℝ) (hp : IsCStarSeminorm A p) (a : A) : 0 ≤ p a := by
  have h := hp.add_le a (-a)
  rw [add_neg_cancel, cstar_seminorm_zero p hp, cstar_seminorm_neg p hp] at h
  linarith

lemma cstar_seminorm_star {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]
    (p : A → ℝ) (hp : IsCStarSeminorm A p) (a : A) : p (star a) = p a := by
  have hle : ∀ x : A, p x ≤ p (star x) := by
    intro x
    by_cases hx : p x = 0
    · rw [hx]
      exact cstar_seminorm_nonneg p hp (star x)
    · have hxpos : 0 < p x := lt_of_le_of_ne (cstar_seminorm_nonneg p hp x) (Ne.symm hx)
      apply le_of_mul_le_mul_right _ hxpos
      calc
        p x * p x = p (star x * x) := by rw [hp.cstar, pow_two]
        _ ≤ p (star x) * p x := hp.mul_le (star x) x
  exact le_antisymm (by simpa using hle (star a)) (hle a)

/-- A C*-seminorm as an additive group seminorm. -/
def cstarAddGroupSeminorm {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]
    (p : A → ℝ) (hp : IsCStarSeminorm A p) : AddGroupSeminorm A where
  toFun := p
  map_zero' := cstar_seminorm_zero p hp
  add_le' := hp.add_le
  neg' := cstar_seminorm_neg p hp

/-- Dividing a *-algebra by the kernel of a C*-seminorm gives a normed *-algebra
satisfying the C*-identity (not yet complete): there is a normed algebra `Q` with `CStarRing Q`
and a *-homomorphism `j : A → Q` onto a dense (indeed all of) `Q` with `‖j a‖ = p a`. Take `Q` to
be the
`SeparationQuotient` of `A` for the seminorm `p`, i.e. `A / p⁻¹(0)` (Murphy 6.1). -/
theorem exists_cstar_quotient (A : Type u) [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (p : A → ℝ) (hp : IsCStarSeminorm A p) :
    ∃ (Q : Type u) (_ : NormedRing Q) (_ : NormedAlgebra ℂ Q) (_ : StarRing Q) (_ : StarModule ℂ Q)
      (_ : CStarRing Q) (j : A →⋆ₐ[ℂ] Q), Function.Surjective j ∧ ∀ a, ‖j a‖ = p a := by
  let : SeminormedRing A :=
    { __ := (inferInstance : Ring A)
      __ := (cstarAddGroupSeminorm p hp).toSeminormedAddCommGroup
      norm_mul_le := hp.mul_le }
  let : NormedAlgebra ℂ A :=
    { (inferInstance : Algebra ℂ A) with
      norm_smul_le := fun c a => (hp.smul c a).le }
  let : NormedStarGroup A :=
    { norm_star_le := fun a => (cstar_seminorm_star p hp a).le }
  let : Star (SeparationQuotient A) :=
    { star := Quotient.map' star fun x y hxy => by
        change Inseparable x y at hxy
        change Inseparable (star x) (star y)
        rw [Metric.inseparable_iff] at hxy ⊢
        rw [dist_star_star]
        exact hxy }
  let : StarRing (SeparationQuotient A) :=
    { star_involutive := SeparationQuotient.surjective_mk.forall.2 fun a =>
        congrArg SeparationQuotient.mk (star_star a)
      star_mul := SeparationQuotient.surjective_mk.forall₂.2 fun a b =>
        congrArg SeparationQuotient.mk (star_mul a b)
      star_add := SeparationQuotient.surjective_mk.forall₂.2 fun a b =>
        congrArg SeparationQuotient.mk (star_add a b) }
  let : StarModule ℂ (SeparationQuotient A) :=
    { star_smul := fun c => SeparationQuotient.surjective_mk.forall.2 fun a =>
        congrArg SeparationQuotient.mk (star_smul c a) }
  let : CStarRing (SeparationQuotient A) :=
    { norm_mul_self_le := SeparationQuotient.surjective_mk.forall.2 fun a => by
        change p a * p a ≤ p (star a * a)
        rw [hp.cstar, pow_two] }
  let j : A →⋆ₐ[ℂ] SeparationQuotient A :=
    { SeparationQuotient.mkRingHom with
      commutes' := fun r => SeparationQuotient.mk_algebraMap r
      map_star' := fun _ => rfl }
  exact ⟨SeparationQuotient A, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, j, SeparationQuotient.surjective_mk, fun _ => rfl⟩

/-- A normed *-algebra with the C*-identity embeds, by an isometric
*-homomorphism with dense range, into a C*-algebra (its completion, `UniformSpace.Completion Q`,
with multiplication and involution extended by continuity; Murphy 6.1). -/
theorem exists_cstar_completion (Q : Type u) [NormedRing Q] [NormedAlgebra ℂ Q] [StarRing Q]
    [StarModule ℂ Q] [CStarRing Q] :
    ∃ (E : Type u) (_ : CStarAlgebra E) (k : Q →⋆ₐ[ℂ] E), DenseRange k ∧ ∀ q, ‖k q‖ = ‖q‖ := by
  let : Dist (UniformSpace.Completion Q) := ⟨UniformSpace.Completion.extension₂ dist⟩
  have h_dist_coe (q r : Q) :
      dist (q : UniformSpace.Completion Q) (r : UniformSpace.Completion Q) = dist q r :=
    UniformSpace.Completion.extension₂_coe_coe uniformContinuous_dist q r
  have h_dist_uc : UniformContinuous fun p : UniformSpace.Completion Q ×
      UniformSpace.Completion Q => dist p.1 p.2 :=
    show UniformContinuous₂ (UniformSpace.Completion.extension₂ (dist : Q → Q → ℝ)) from
      UniformSpace.Completion.uniformContinuous_extension₂ _
  have h_dist_self (x : UniformSpace.Completion Q) : dist x x = 0 := by
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq (h_dist_uc.continuous.comp (continuous_id.prodMk continuous_id))
        continuous_const)
      fun q => ?_
    rw [h_dist_coe, dist_self]
  have h_dist_comm (x y : UniformSpace.Completion Q) : dist x y = dist y x := by
    refine UniformSpace.Completion.induction_on₂ x y
      (isClosed_eq (h_dist_uc.continuous.comp (continuous_fst.prodMk continuous_snd))
        (h_dist_uc.continuous.comp (continuous_snd.prodMk continuous_fst))) fun q r => ?_
    rw [h_dist_coe, h_dist_coe, dist_comm]
  have h_dist_triangle (x y z : UniformSpace.Completion Q) : dist x z ≤ dist x y + dist y z := by
    refine UniformSpace.Completion.induction_on₃ x y z (isClosed_le ?_ ?_) fun q r s => ?_
    · exact h_dist_uc.continuous.comp
        (show Continuous (fun p : UniformSpace.Completion Q × UniformSpace.Completion Q ×
          UniformSpace.Completion Q => (p.1, p.2.2)) by fun_prop)
    · exact (h_dist_uc.continuous.comp
        (show Continuous (fun p : UniformSpace.Completion Q × UniformSpace.Completion Q ×
          UniformSpace.Completion Q => (p.1, p.2.1)) by fun_prop)).add
        (h_dist_uc.continuous.comp
          (show Continuous (fun p : UniformSpace.Completion Q × UniformSpace.Completion Q ×
            UniformSpace.Completion Q => (p.2.1, p.2.2)) by fun_prop))
    · rw [h_dist_coe, h_dist_coe, h_dist_coe]
      exact dist_triangle q r s
  have h_mem_uniformity_dist (s : Set (UniformSpace.Completion Q × UniformSpace.Completion Q)) :
      s ∈ uniformity (UniformSpace.Completion Q) ↔
        ∃ ε > 0, ∀ {a b}, dist a b < ε → (a, b) ∈ s := by
    constructor
    · intro hs
      rcases mem_uniformity_isClosed hs with ⟨t, ht, htc, hts⟩
      have A : {x : Q × Q | (((x.1 : UniformSpace.Completion Q),
          (x.2 : UniformSpace.Completion Q)) ∈ t)} ∈ uniformity Q :=
        uniformContinuous_def.1 (UniformSpace.Completion.uniformContinuous_coe Q) t ht
      rcases Metric.mem_uniformity_dist.1 A with ⟨ε, hε, hεt⟩
      refine ⟨ε, hε, @fun x y hxy => ?_⟩
      have H : ε ≤ dist x y ∨ (x, y) ∈ t := by
        refine UniformSpace.Completion.induction_on₂ x y ?_ fun q r => ?_
        · have heq : {p : UniformSpace.Completion Q × UniformSpace.Completion Q |
              ε ≤ dist p.1 p.2 ∨ p ∈ t} =
              {p : UniformSpace.Completion Q × UniformSpace.Completion Q |
                ε ≤ dist p.1 p.2} ∪ t := by
            ext p
            simp
          rw [heq]
          exact (isClosed_le continuous_const h_dist_uc.continuous).union htc
        · rw [h_dist_coe]
          by_cases hle : ε ≤ dist q r
          · exact Or.inl hle
          · exact Or.inr (hεt (lt_of_not_ge hle))
      simp only [not_le.mpr hxy, false_or] at H
      exact hts H
    · rintro ⟨ε, hε, hεs⟩
      let r : Set (ℝ × ℝ) := {p | dist p.1 p.2 < ε}
      have hr : r ∈ uniformity ℝ := Metric.dist_mem_uniformity hε
      have T := uniformContinuous_def.1 h_dist_uc r hr
      simp only [uniformity_prod_eq_prod, Filter.mem_prod_iff, Filter.mem_map] at T
      rcases T with ⟨t₁, ht₁, t₂, ht₂, ht⟩
      refine Filter.mem_of_superset ht₁ ?_
      have A (a b : UniformSpace.Completion Q) (hab : (a, b) ∈ t₁) : dist a b < ε := by
        have H : ((a, b), (a, a)) ∈ t₁ ×ˢ t₂ := ⟨hab, refl_mem_uniformity ht₂⟩
        exact lt_of_le_of_lt (le_abs_self _)
          (by simpa [r, h_dist_self, h_dist_comm, Real.dist_eq] using ht H)
      grind
  have h_uniformity_dist' : uniformity (UniformSpace.Completion Q) =
      ⨅ ε : {ε : ℝ // 0 < ε}, Filter.principal {p | dist p.1 p.2 < ε.val} := by
    ext s
    rw [Filter.mem_iInf_of_directed]
    · simp [h_mem_uniformity_dist, Set.subset_def]
    · rintro ⟨r, hr⟩ ⟨p, hp⟩
      use ⟨min r p, lt_min hr hp⟩
      simp +contextual
  have h_uniformity_dist : uniformity (UniformSpace.Completion Q) =
      ⨅ ε > 0, Filter.principal {p : UniformSpace.Completion Q × UniformSpace.Completion Q |
        dist p.1 p.2 < ε} := by
    simpa [iInf_subtype] using h_uniformity_dist'
  let : MetricSpace (UniformSpace.Completion Q) :=
    @MetricSpace.ofT0PseudoMetricSpace _
      { dist_self := h_dist_self
        dist_comm := h_dist_comm
        dist_triangle := h_dist_triangle
        dist := dist
        toUniformSpace := inferInstance
        uniformity_dist := h_uniformity_dist } _
  let : Zero (UniformSpace.Completion Q) := ⟨(0 : Q)⟩
  let : Add (UniformSpace.Completion Q) := ⟨UniformSpace.Completion.map₂ (· + ·)⟩
  let : Neg (UniformSpace.Completion Q) := ⟨UniformSpace.Completion.map (-·)⟩
  let : Sub (UniformSpace.Completion Q) := ⟨UniformSpace.Completion.map₂ Sub.sub⟩
  have h_coe_zero : ((0 : Q) : UniformSpace.Completion Q) = 0 := rfl
  have h_coe_add (q r : Q) : ((q + r : Q) : UniformSpace.Completion Q) =
      (q : UniformSpace.Completion Q) + (r : UniformSpace.Completion Q) :=
    (UniformSpace.Completion.map₂_coe_coe q r (· + ·) uniformContinuous_add).symm
  have h_coe_neg (q : Q) : ((-q : Q) : UniformSpace.Completion Q) =
      -(q : UniformSpace.Completion Q) :=
    (UniformSpace.Completion.map_coe uniformContinuous_neg q).symm
  have h_coe_sub (q r : Q) : ((q - r : Q) : UniformSpace.Completion Q) =
      (q : UniformSpace.Completion Q) - (r : UniformSpace.Completion Q) :=
    (UniformSpace.Completion.map₂_coe_coe q r Sub.sub uniformContinuous_sub).symm
  have h_coe_nsmul (n : ℕ) (q : Q) : ((n • q : Q) : UniformSpace.Completion Q) =
      n • (q : UniformSpace.Completion Q) :=
    (UniformSpace.Completion.map_coe (uniformContinuous_const_smul n) q).symm
  have h_coe_zsmul (n : ℤ) (q : Q) : ((n • q : Q) : UniformSpace.Completion Q) =
      n • (q : UniformSpace.Completion Q) :=
    (UniformSpace.Completion.map_coe (uniformContinuous_const_smul n) q).symm
  let : ContinuousAdd (UniformSpace.Completion Q) :=
    ⟨UniformSpace.Completion.continuous_map₂ continuous_fst continuous_snd⟩
  let : ContinuousNeg (UniformSpace.Completion Q) := ⟨UniformSpace.Completion.continuous_map⟩
  let : AddMonoid (UniformSpace.Completion Q) := {
    zero_add x := by
      refine UniformSpace.Completion.induction_on x
        (isClosed_eq (UniformSpace.Completion.continuous_map₂ continuous_const continuous_id)
          continuous_id) fun q => ?_
      show 0 + (q : UniformSpace.Completion Q) = q
      rw [← h_coe_zero, ← h_coe_add, zero_add]
    add_zero x := by
      refine UniformSpace.Completion.induction_on x
        (isClosed_eq (UniformSpace.Completion.continuous_map₂ continuous_id continuous_const)
          continuous_id) fun q => ?_
      show (q : UniformSpace.Completion Q) + 0 = q
      rw [← h_coe_zero, ← h_coe_add, add_zero]
    add_assoc x y z := by
      refine UniformSpace.Completion.induction_on₃ x y z
        (isClosed_eq (by fun_prop) (by fun_prop)) fun q r s => ?_
      show ((q : UniformSpace.Completion Q) + r) + s = q + (r + s)
      rw [← h_coe_add, ← h_coe_add, ← h_coe_add, ← h_coe_add, add_assoc]
    nsmul_zero x := by
      refine UniformSpace.Completion.induction_on x
        (isClosed_eq UniformSpace.Completion.continuous_map continuous_const) fun q => ?_
      show 0 • (q : UniformSpace.Completion Q) = 0
      rw [← h_coe_nsmul, zero_smul]
      exact h_coe_zero
    nsmul_succ n x := by
      refine UniformSpace.Completion.induction_on x
        (isClosed_eq UniformSpace.Completion.continuous_map
          (UniformSpace.Completion.continuous_map₂ UniformSpace.Completion.continuous_map
            continuous_id)) fun q => ?_
      show (n + 1) • (q : UniformSpace.Completion Q) = n • q + q
      rw [← h_coe_nsmul, succ_nsmul, h_coe_add, h_coe_nsmul] }
  let : SubNegMonoid (UniformSpace.Completion Q) := {
    sub_eq_add_neg x y := by
      refine UniformSpace.Completion.induction_on₂ x y
        (isClosed_eq (UniformSpace.Completion.continuous_map₂ continuous_fst continuous_snd)
          (UniformSpace.Completion.continuous_map₂ continuous_fst
            (UniformSpace.Completion.continuous_map.comp continuous_snd))) fun q r => ?_
      rw [← h_coe_sub, ← h_coe_neg, ← h_coe_add, sub_eq_add_neg]
    zsmul_zero' x := by
      refine UniformSpace.Completion.induction_on x
        (isClosed_eq UniformSpace.Completion.continuous_map continuous_const) fun q => ?_
      show (0 : ℤ) • (q : UniformSpace.Completion Q) = 0
      rw [← h_coe_zsmul, zero_smul]
      exact h_coe_zero
    zsmul_succ' n x := by
      refine UniformSpace.Completion.induction_on x
        (isClosed_eq UniformSpace.Completion.continuous_map
          (UniformSpace.Completion.continuous_map₂ UniformSpace.Completion.continuous_map
            continuous_id)) fun q => ?_
      show (n.succ : ℤ) • (q : UniformSpace.Completion Q) = _
      rw [← h_coe_zsmul, show (n.succ : ℤ) • q = (n : ℤ) • q + q from
        SubNegMonoid.zsmul_succ' n q, h_coe_add, h_coe_zsmul]
    zsmul_neg' n x := by
      refine UniformSpace.Completion.induction_on x
        (isClosed_eq UniformSpace.Completion.continuous_map
          (UniformSpace.Completion.continuous_map.comp
            UniformSpace.Completion.continuous_map)) fun q => ?_
      show (Int.negSucc n) • (q : UniformSpace.Completion Q) = _
      rw [← h_coe_zsmul, show (Int.negSucc n) • q = -((n.succ : ℤ) • q) from
        SubNegMonoid.zsmul_neg' n q, h_coe_neg, h_coe_zsmul] }
  let : AddGroup (UniformSpace.Completion Q) := {
    neg_add_cancel x := by
      refine UniformSpace.Completion.induction_on x
        (isClosed_eq (UniformSpace.Completion.continuous_map₂
          UniformSpace.Completion.continuous_map continuous_id) continuous_const) fun q => ?_
      change -(q : UniformSpace.Completion Q) + q = 0
      rw [← h_coe_neg, ← h_coe_add, neg_add_cancel]
      exact h_coe_zero }
  let : AddCommGroup (UniformSpace.Completion Q) :=
    { (inferInstance : AddGroup (UniformSpace.Completion Q)) with
      add_comm x y := by
        refine UniformSpace.Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop))
          fun q r => ?_
        rw [← h_coe_add, ← h_coe_add, add_comm] }
  let : Norm (UniformSpace.Completion Q) := ⟨UniformSpace.Completion.extension Norm.norm⟩
  have h_norm_coe (q : Q) : ‖(q : UniformSpace.Completion Q)‖ = ‖q‖ :=
    UniformSpace.Completion.extension_coe uniformContinuous_norm q
  let : NormedAddCommGroup (UniformSpace.Completion Q) := {
    dist_eq x y := by
      induction x, y using UniformSpace.Completion.induction_on₂ with
      | hp =>
        exact isClosed_eq h_dist_uc.continuous
          (UniformSpace.Completion.continuous_extension.comp
            (UniformSpace.Completion.continuous_map.comp continuous_fst |>.add continuous_snd))
      | ih q r => rw [← h_coe_neg, ← h_coe_add, h_norm_coe, h_dist_coe, dist_eq_norm_neg_add] }
  let : SMul ℂ (UniformSpace.Completion Q) := ⟨fun c => UniformSpace.Completion.map (c • ·)⟩
  have h_coe_smul (c : ℂ) (q : Q) : ((c • q : Q) : UniformSpace.Completion Q) =
      c • (q : UniformSpace.Completion Q) :=
    (UniformSpace.Completion.map_coe (uniformContinuous_const_smul c) q).symm
  let : ContinuousConstSMul ℂ (UniformSpace.Completion Q) :=
    ⟨fun c => UniformSpace.Completion.continuous_map⟩
  have h_smul_cont (c : ℂ) : Continuous (fun x : UniformSpace.Completion Q => c • x) :=
    UniformSpace.Completion.continuous_map
  let : Module ℂ (UniformSpace.Completion Q) := {
    one_smul x := by
      refine UniformSpace.Completion.induction_on x
        (isClosed_eq UniformSpace.Completion.continuous_map continuous_id) fun q => ?_
      rw [← h_coe_smul, one_smul]
    mul_smul c d x := by
      refine UniformSpace.Completion.induction_on x
        (isClosed_eq UniformSpace.Completion.continuous_map
          (UniformSpace.Completion.continuous_map.comp UniformSpace.Completion.continuous_map))
        fun q => ?_
      rw [← h_coe_smul, ← h_coe_smul, ← h_coe_smul, mul_smul]
    smul_zero c := by rw [← h_coe_zero, ← h_coe_smul, smul_zero]
    smul_add c x y := by
      refine UniformSpace.Completion.induction_on₂ x y
        (isClosed_eq ((h_smul_cont c).comp continuous_add)
          (((h_smul_cont c).comp continuous_fst).add ((h_smul_cont c).comp continuous_snd)))
        fun q r => ?_
      rw [← h_coe_add, ← h_coe_smul, ← h_coe_smul, ← h_coe_smul, smul_add, h_coe_add]
    zero_smul x := by
      refine UniformSpace.Completion.induction_on x
        (isClosed_eq UniformSpace.Completion.continuous_map continuous_const) fun q => ?_
      rw [← h_coe_smul, zero_smul]
      exact h_coe_zero
    add_smul c d x := by
      refine UniformSpace.Completion.induction_on x
        (isClosed_eq (h_smul_cont (c + d)) ((h_smul_cont c).add (h_smul_cont d)))
        fun q => ?_
      rw [← h_coe_smul, ← h_coe_smul, ← h_coe_smul, ← h_coe_add, add_smul] }
  let : NormedSpace ℂ (UniformSpace.Completion Q) := {
    norm_smul_le c x := by
      refine UniformSpace.Completion.induction_on x
        (isClosed_le (continuous_norm.comp UniformSpace.Completion.continuous_map)
          (continuous_const.mul continuous_norm)) fun q => ?_
      rw [← h_coe_smul, h_norm_coe, h_norm_coe]
      exact norm_smul_le c q }
  let coeAddHom : Q →+ UniformSpace.Completion Q :=
    { toFun := (↑)
      map_zero' := h_coe_zero
      map_add' := h_coe_add }
  let : One (UniformSpace.Completion Q) := ⟨(1 : Q)⟩
  let : Mul (UniformSpace.Completion Q) :=
    ⟨Function.curry <|
      (UniformSpace.Completion.isDenseInducing_coe.prodMap
        UniformSpace.Completion.isDenseInducing_coe).extend
          ((↑) ∘ Function.uncurry (· * · : Q → Q → Q))⟩
  have h_coe_one : ((1 : Q) : UniformSpace.Completion Q) = 1 := rfl
  have h_coe_mul (q r : Q) : ((q * r : Q) : UniformSpace.Completion Q) =
      (q : UniformSpace.Completion Q) * (r : UniformSpace.Completion Q) :=
    ((UniformSpace.Completion.isDenseInducing_coe.prodMap
      UniformSpace.Completion.isDenseInducing_coe).extend_eq
        ((UniformSpace.Completion.continuous_coe Q).comp continuous_mul) (q, r)).symm
  let : ContinuousMul (UniformSpace.Completion Q) := {
    continuous_mul := by
      let m := (AddMonoidHom.mul : Q →+ Q →+ Q).compr₂ coeAddHom
      have hm : Continuous fun p : Q × Q => m p.1 p.2 :=
        (UniformSpace.Completion.continuous_coe Q).comp continuous_mul
      have di : IsDenseInducing (coeAddHom : Q → UniformSpace.Completion Q) :=
        UniformSpace.Completion.isDenseInducing_coe
      exact di.extend_Z_bilin di hm }
  let : Ring (UniformSpace.Completion Q) :=
    { AddMonoidWithOne.unary, (inferInstance : AddCommGroup (UniformSpace.Completion Q)),
        (inferInstance : Mul (UniformSpace.Completion Q)),
        (inferInstance : One (UniformSpace.Completion Q)) with
      zero_mul x := UniformSpace.Completion.induction_on x
        (isClosed_eq (by fun_prop) continuous_const)
        fun q => by rw [← h_coe_zero, ← h_coe_mul, zero_mul]
      mul_zero x := UniformSpace.Completion.induction_on x
        (isClosed_eq (by fun_prop) continuous_const)
        fun q => by rw [← h_coe_zero, ← h_coe_mul, mul_zero]
      one_mul x := UniformSpace.Completion.induction_on x (isClosed_eq (by fun_prop) continuous_id)
        fun q => by rw [← h_coe_one, ← h_coe_mul, one_mul]
      mul_one x := UniformSpace.Completion.induction_on x (isClosed_eq (by fun_prop) continuous_id)
        fun q => by rw [← h_coe_one, ← h_coe_mul, mul_one]
      mul_assoc x y z := UniformSpace.Completion.induction_on₃ x y z
        (isClosed_eq (by fun_prop) (by fun_prop)) fun q r s => by
          rw [← h_coe_mul, ← h_coe_mul, ← h_coe_mul, ← h_coe_mul, mul_assoc]
      left_distrib x y z := UniformSpace.Completion.induction_on₃ x y z
        (isClosed_eq (by fun_prop) (by fun_prop)) fun q r s => by
          rw [← h_coe_add, ← h_coe_mul, ← h_coe_mul, ← h_coe_mul,
            ← h_coe_add, mul_add]
      right_distrib x y z := UniformSpace.Completion.induction_on₃ x y z
        (isClosed_eq (by fun_prop) (by fun_prop)) fun q r s => by
          rw [← h_coe_add, ← h_coe_mul, ← h_coe_mul, ← h_coe_mul,
            ← h_coe_add, add_mul] }
  let : NormedRing (UniformSpace.Completion Q) :=
    { __ : NormedAddCommGroup (UniformSpace.Completion Q) := inferInstance
      __ : Ring (UniformSpace.Completion Q) := inferInstance
      norm_mul_le x y := by
        induction x, y using UniformSpace.Completion.induction_on₂ with
        | hp => apply isClosed_le <;> fun_prop
        | ih q r => simpa only [← h_coe_mul, h_norm_coe] using norm_mul_le q r }
  let coeHom : Q →+* UniformSpace.Completion Q :=
    { toFun := (↑)
      map_one' := h_coe_one
      map_zero' := h_coe_zero
      map_add' := h_coe_add
      map_mul' := h_coe_mul }
  let : Algebra ℂ (UniformSpace.Completion Q) := {
    algebraMap := coeHom.comp (algebraMap ℂ Q)
    commutes' c x := by
      refine UniformSpace.Completion.induction_on x
        (isClosed_eq (continuous_const_mul _) (continuous_mul_const _)) fun q => ?_
      change ((algebraMap ℂ Q c : Q) : UniformSpace.Completion Q) *
          (q : UniformSpace.Completion Q) =
        (q : UniformSpace.Completion Q) * ((algebraMap ℂ Q c : Q) : UniformSpace.Completion Q)
      rw [← h_coe_mul, ← h_coe_mul]
      exact congrArg ((↑) : Q → UniformSpace.Completion Q) (Algebra.commutes c q)
    smul_def' c x := by
      refine UniformSpace.Completion.induction_on x
        (isClosed_eq (continuous_const_smul _) (continuous_const_mul _)) fun q => ?_
      rw [← h_coe_smul, Algebra.smul_def, h_coe_mul]
      rfl }
  let : NormedAlgebra ℂ (UniformSpace.Completion Q) := { norm_smul_le := norm_smul_le }
  let : Star (UniformSpace.Completion Q) := ⟨UniformSpace.Completion.map (star : Q → Q)⟩
  have h_cont_star : Continuous (star : UniformSpace.Completion Q → UniformSpace.Completion Q) :=
    UniformSpace.Completion.continuous_map
  have h_coe_star (q : Q) :
      ((star q : Q) : UniformSpace.Completion Q) = star (q : UniformSpace.Completion Q) :=
    (UniformSpace.Completion.map_coe star_isometry.uniformContinuous q).symm
  let : StarRing (UniformSpace.Completion Q) :=
    { star_involutive x := by
        refine UniformSpace.Completion.induction_on x
          (isClosed_eq (h_cont_star.comp h_cont_star) continuous_id) fun q => ?_
        rw [← h_coe_star, ← h_coe_star, star_star]
      star_add x y := by
        refine UniformSpace.Completion.induction_on₂ x y
          (isClosed_eq (h_cont_star.comp continuous_add)
            ((h_cont_star.comp continuous_fst).add (h_cont_star.comp continuous_snd))) fun q r => ?_
        rw [← h_coe_add, ← h_coe_star, star_add, h_coe_add, h_coe_star, h_coe_star]
      star_mul x y := by
        refine UniformSpace.Completion.induction_on₂ x y
          (isClosed_eq (h_cont_star.comp continuous_mul)
            ((h_cont_star.comp continuous_snd).mul (h_cont_star.comp continuous_fst))) fun q r => ?_
        rw [← h_coe_mul, ← h_coe_star, star_mul, h_coe_mul, h_coe_star, h_coe_star] }
  let : CStarRing (UniformSpace.Completion Q) :=
    ⟨fun x => by
      refine UniformSpace.Completion.induction_on x (isClosed_le ?_ ?_) fun q => ?_
      · exact continuous_norm.mul continuous_norm
      · exact continuous_norm.comp (h_cont_star.mul continuous_id)
      · rw [← h_coe_star, ← h_coe_mul, h_norm_coe (star q * q), h_norm_coe q]
        exact CStarRing.norm_mul_self_le q⟩
  let : StarModule ℂ (UniformSpace.Completion Q) :=
    ⟨fun c x => by
      refine UniformSpace.Completion.induction_on x (isClosed_eq ?_ ?_) fun q => ?_
      · exact h_cont_star.comp (continuous_const_smul c)
      · exact (continuous_const_smul (star c)).comp h_cont_star
      · rw [← h_coe_smul, ← h_coe_star, star_smul, h_coe_smul, h_coe_star]⟩
  let : CStarAlgebra (UniformSpace.Completion Q) := { }
  let k : Q →⋆ₐ[ℂ] UniformSpace.Completion Q :=
    { coeHom with
      commutes' := fun _ => rfl
      map_star' := h_coe_star }
  refine ⟨UniformSpace.Completion Q, inferInstance, k, ?_, ?_⟩
  · exact UniformSpace.Completion.denseRange_coe
  · exact h_norm_coe

/-- Every C*-seminorm on a *-algebra has an enveloping C*-algebra (Murphy 6.1; the
star must be conjugate-linear, hence `StarModule`). Compose the two lemmas above. -/
theorem nonempty_enveloping (A : Type u) [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (p : A → ℝ) (hp : IsCStarSeminorm A p) : Nonempty (Enveloping A p) := by
  obtain ⟨Q, _, _, _, _, _, j, hj, hn⟩ := exists_cstar_quotient A p hp
  obtain ⟨E, _, k, hk, hkn⟩ := exists_cstar_completion Q
  refine ⟨⟨E, k.comp j, ?_, fun a => ?_⟩⟩
  · have : Function.Surjective j := hj
    simpa [StarAlgHom.comp_apply] using hk.comp this.denseRange (by
      exact (AddMonoidHomClass.isometry_of_norm k hkn).continuous)
  · simp [hkn, hn]

/-- The enveloping data of the universal seminorm, chosen. -/
noncomputable def univEnv (R : Relations ι) (hR : GeneratorsBounded R) :
    Enveloping (FreeStar ι) (univSeminorm R) :=
  Classical.choice (nonempty_enveloping _ _ (isCStarSeminorm_univSeminorm hR))

/-- The universal unital C*-algebra on the generators `ι` with relations `R`
(Blackadar II.8.3.1): the enveloping C*-algebra of the free *-algebra for the universal seminorm. -/
def UnivAlg (R : Relations ι) (hR : GeneratorsBounded R) : Type u := (univEnv R hR).E

noncomputable instance (R : Relations ι) (hR : GeneratorsBounded R) :
    CStarAlgebra (UnivAlg R hR) := (univEnv R hR).cstar

/-- The canonical generators of `UnivAlg R hR`. -/
noncomputable def gen (R : Relations ι) (hR : GeneratorsBounded R) (i : ι) : UnivAlg R hR :=
  (univEnv R hR).i (FreeStar.x ι i)

/-- The star of a generator is the corresponding opposite letter. -/
theorem star_x (i : ι) :
    star (FreeStar.x ι i) =
      MonoidAlgebra.of ℂ (Word ι) (FreeMonoid.of (i, true)) := by
  change FreeStar.star' ι (FreeStar.x ι i) = _
  unfold FreeStar.star'
  change MonoidAlgebra.ofCoeff
      (Finsupp.mapDomain (Word.star ι)
        (Finsupp.mapRange (starRingEnd ℂ) (map_zero _)
          (Finsupp.single (show Word ι from FreeMonoid.of (i, false)) (1 : ℂ)))) =
    MonoidAlgebra.single (show Word ι from FreeMonoid.of (i, true)) (1 : ℂ)
  rw [Finsupp.mapRange_single, Finsupp.mapDomain_single]
  simp [Word.star]
  exact MonoidAlgebra.ofCoeff_single _ _

/-- Evaluating a word polynomial at the generators is the canonical map. -/
theorem evalAlg_gen (R : Relations ι) (hR : GeneratorsBounded R) (a : FreeStar ι) :
    evalAlg ι (gen R hR) a = (univEnv R hR).i a := by
  have h : evalAlg ι (gen R hR) = (univEnv R hR).i.toAlgHom := by
    rw [MonoidAlgebra.lift_unique' (univEnv R hR).i.toAlgHom]
    unfold evalAlg
    congr 1
    apply FreeMonoid.hom_eq
    rintro ⟨i, b⟩
    cases b with
    | false => rfl
    | true =>
      change star ((univEnv R hR).i (FreeStar.x ι i)) =
        (univEnv R hR).i
          (MonoidAlgebra.of ℂ (Word ι) (FreeMonoid.of (i, true)))
      rw [← map_star, star_x]
  exact DFunLike.congr_fun h a

/-- The generators satisfy the relations. -/
theorem gen_satisfies (R : Relations ι) (hR : GeneratorsBounded R) :
    ∀ pr ∈ R, ‖evalAlg ι (gen R hR) pr.1‖ ≤ (pr.2 : ℝ) := by
  intro pr hpr
  calc
    ‖evalAlg ι (gen R hR) pr.1‖ = ‖(univEnv R hR).i pr.1‖ :=
      congrArg (fun x : UnivAlg R hR => ‖x‖) (evalAlg_gen R hR pr.1)
    _ = univSeminorm R pr.1 := (univEnv R hR).norm_eq pr.1
    _ ≤ (pr.2 : ℝ) := Real.iSup_le (fun r : Representation R => r.sat pr hpr) pr.2.coe_nonneg

/-- The universal algebra with its generators is a representation of `(ι | R)`. -/
noncomputable def univRep (R : Relations ι) (hR : GeneratorsBounded R) : Representation R where
  B := UnivAlg R hR
  y := gen R hR
  sat := gen_satisfies R hR

lemma evalAlg_mem_adjoin {ι B : Type u} [CStarAlgebra B] (y : ι → B) (a : FreeStar ι) :
    evalAlg ι y a ∈ StarAlgebra.adjoin ℂ (Set.range y) := by
  induction a using MonoidAlgebra.induction_on with
  | of w =>
      have h_eval : evalAlg ι y (MonoidAlgebra.of ℂ (Word ι) w) =
          (FreeMonoid.lift (fun p : ι × Bool => if p.2 then star (y p.1) else y p.1) :
            FreeMonoid (ι × Bool) →* B) w :=
        MonoidAlgebra.lift_of _ _
      rw [h_eval]
      clear h_eval
      induction w using FreeMonoid.inductionOn with
      | one =>
          rw [map_one]
          exact one_mem _
      | of p =>
          rw [FreeMonoid.lift_eval_of]
          split_ifs
          · exact star_mem (StarAlgebra.subset_adjoin ℂ (Set.range y) ⟨p.1, rfl⟩)
          · exact StarAlgebra.subset_adjoin ℂ (Set.range y) ⟨p.1, rfl⟩
      | mul v w hv hw =>
          rw [map_mul]
          exact mul_mem hv hw
  | add a b ha hb => simpa only [map_add] using add_mem ha hb
  | smul c a ha =>
      rw [map_smul]
      exact SMulMemClass.smul_mem c ha

/-- The generators generate `UnivAlg R hR` as a C*-algebra. -/
theorem adjoin_gen_dense (R : Relations ι) (hR : GeneratorsBounded R) :
    (StarAlgebra.adjoin ℂ (Set.range (gen R hR))).topologicalClosure = ⊤ := by
  have hsub : Set.range (univEnv R hR).i ⊆
      (StarAlgebra.adjoin ℂ (Set.range (gen R hR)) : Set (UnivAlg R hR)) := by
    rintro y ⟨a, rfl⟩
    rw [← evalAlg_gen R hR a]
    exact evalAlg_mem_adjoin (gen R hR) a
  refine top_unique fun x _ => ?_
  exact closure_mono hsub ((univEnv R hR).dense x)

/-- The universal property: every representation `r` of `(ι | R)` gives a
unique unital *-homomorphism `UnivAlg R hR → r.B` sending each generator to its image. -/
theorem exists_unique_lift (R : Relations ι) (hR : GeneratorsBounded R) (r : Representation R) :
    ∃! φ : UnivAlg R hR →⋆ₐ[ℂ] r.B, ∀ i, φ (gen R hR i) = r.y i := by
  let f : FreeStar ι →ₗ[ℂ] r.B := (evalAlg ι r.y).toLinearMap
  let e : FreeStar ι →ₗ[ℂ] UnivAlg R hR := (univEnv R hR).i.toLinearMap
  have h_bound : ∃ C : ℝ, ∀ a : FreeStar ι, ‖f a‖ ≤ C * ‖e a‖ := by
    refine ⟨1, fun a => ?_⟩
    calc
      ‖f a‖ ≤ univSeminorm R a := norm_evalAlg_le_univSeminorm hR r a
      _ = ‖e a‖ := ((univEnv R hR).norm_eq a).symm
      _ = 1 * ‖e a‖ := (one_mul _).symm
  let φc : UnivAlg R hR →L[ℂ] r.B := f.extendOfNorm e
  have hφ (a : FreeStar ι) : φc ((univEnv R hR).i a) = evalAlg ι r.y a :=
    LinearMap.extendOfNorm_eq (univEnv R hR).dense h_bound a
  have hone : φc 1 = 1 := by
    calc
      φc 1 = φc ((univEnv R hR).i 1) := congrArg φc (map_one (univEnv R hR).i).symm
      _ = evalAlg ι r.y 1 := hφ 1
      _ = 1 := map_one _
  have hmul : ∀ x y : UnivAlg R hR, φc (x * y) = φc x * φc y := by
    intro x y
    refine DenseRange.induction_on₂ (univEnv R hR).dense
      (isClosed_eq (φc.continuous.comp continuous_mul)
        ((φc.continuous.comp continuous_fst).mul (φc.continuous.comp continuous_snd)))
      (fun a b => ?_) x y
    calc
      φc ((univEnv R hR).i a * (univEnv R hR).i b) =
          φc ((univEnv R hR).i (a * b)) := by rw [map_mul]
      _ = evalAlg ι r.y (a * b) := hφ _
      _ = evalAlg ι r.y a * evalAlg ι r.y b := map_mul _ _ _
      _ = φc ((univEnv R hR).i a) * φc ((univEnv R hR).i b) := by rw [hφ, hφ]
  have hstar : ∀ x : UnivAlg R hR, φc (star x) = star (φc x) := by
    intro x
    refine DenseRange.induction_on (univEnv R hR).dense x
      (isClosed_eq (φc.continuous.comp continuous_star) (continuous_star.comp φc.continuous))
      (fun a => ?_)
    calc
      φc (star ((univEnv R hR).i a)) = φc ((univEnv R hR).i (star a)) :=
        congrArg φc (map_star (univEnv R hR).i a).symm
      _ = evalAlg ι r.y (star a) := hφ _
      _ = star (evalAlg ι r.y a) := evalAlg_star ι r.y a
      _ = star (φc ((univEnv R hR).i a)) := by rw [hφ]
  let φ : UnivAlg R hR →⋆ₐ[ℂ] r.B :=
    { toFun := φc
      map_one' := hone
      map_mul' := hmul
      map_zero' := φc.map_zero
      map_add' := φc.map_add
      commutes' := fun c => by
        calc
          φc (algebraMap ℂ (UnivAlg R hR) c) =
              φc ((univEnv R hR).i (algebraMap ℂ (FreeStar ι) c)) :=
            congrArg φc ((univEnv R hR).i.commutes c).symm
          _ = evalAlg ι r.y (algebraMap ℂ (FreeStar ι) c) := hφ _
          _ = algebraMap ℂ r.B c := (evalAlg ι r.y).commutes c
      map_star' := hstar }
  refine ⟨φ, fun i => ?_, ?_⟩
  · calc
      φ (gen R hR i) = evalAlg ι r.y (FreeStar.x ι i) := hφ _
      _ = r.y i := evalAlg_x ι r.y i
  · intro ψ hψ
    have hev : ψ.toAlgHom.comp (evalAlg ι (gen R hR)) = evalAlg ι r.y := by
      rw [MonoidAlgebra.lift_unique' (ψ.toAlgHom.comp (evalAlg ι (gen R hR)))]
      unfold evalAlg
      congr 1
      apply FreeMonoid.hom_eq
      rintro ⟨i, b⟩
      cases b with
      | false =>
          change ψ ((evalAlg ι (gen R hR))
            (MonoidAlgebra.of ℂ (Word ι) (FreeMonoid.of (i, false)))) = r.y i
          rw [show (MonoidAlgebra.of ℂ (Word ι) (FreeMonoid.of (i, false)) : FreeStar ι) =
            FreeStar.x ι i from rfl, evalAlg_x]
          exact hψ i
      | true =>
          change ψ ((evalAlg ι (gen R hR))
            (MonoidAlgebra.of ℂ (Word ι) (FreeMonoid.of (i, true)))) = star (r.y i)
          rw [show (MonoidAlgebra.of ℂ (Word ι) (FreeMonoid.of (i, true)) : FreeStar ι) =
            star (FreeStar.x ι i) from (star_x i).symm, evalAlg_star, evalAlg_x, map_star, hψ]
    have hψcont : Continuous ψ := AddMonoidHomClass.continuous_of_bound ψ 1 (fun x => by
      simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le ψ x)
    apply StarAlgHom.ext
    intro x
    refine DenseRange.induction_on (univEnv R hR).dense x
      (isClosed_eq hψcont φc.continuous) (fun a => ?_)
    calc
      ψ ((univEnv R hR).i a) = ψ (evalAlg ι (gen R hR) a) := by rw [evalAlg_gen]
      _ = evalAlg ι r.y a := DFunLike.congr_fun hev a
      _ = φ ((univEnv R hR).i a) := (hφ a).symm

end UnivCStar
