/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
Universal C*-algebras on generators and relations, written by the author for this project.
-/

module
public import Mathlib

@[expose] public section

/-!
# Universal unital C*-algebras on generators and relations

Definitions and statements. Source: Blackadar,
*Operator Algebras*, II.8.3 (definitions); Murphy, *C\*-algebras and operator theory*, 6.1
(enveloping C*-algebra of a C*-seminorm); Brown and Ozawa, *C*-algebras and finite-dimensional
approximations*, GSM 88, Prop. 2.5.2 (full group C*-algebra).

Encoding decisions:
* Generators `ι : Type u`; the free unital *-algebra is `MonoidAlgebra ℂ (Word ι)`, with words in
  the letters `(i, false) = x_i` and `(i, true) = x_i^*`. The unit is the empty word.
* Relations are a set of pairs `(p, η)` with `p` in the free *-algebra and `η : ℝ≥0`, read as the
  norm inequality `‖p(x)‖ ≤ η`. Equations are `η = 0`.
* Representations are tuples in unital C*-algebras `B : Type u`, with `B` ranging over `Type u`.
  The sup over all of them is a real number.
-/

namespace UnivCStar

universe u

variable (ι : Type u)

/-- Words in the letters `x_i` (`(i, false)`) and `x_i^*` (`(i, true)`). -/
def Word := FreeMonoid (ι × Bool)

instance : Monoid (Word ι) := inferInstanceAs (Monoid (FreeMonoid (ι × Bool)))

/-- The involution on words: reverse and flip every letter. -/
def Word.star (w : Word ι) : Word ι :=
  FreeMonoid.ofList ((FreeMonoid.toList w).reverse.map fun p => (p.1, !p.2))

/-- The free unital *-algebra on `ι`. -/
abbrev FreeStar := MonoidAlgebra ℂ (Word ι)

/-- The involution of the free *-algebra: conjugate coefficients and apply
`Word.star` to the words. -/
noncomputable def FreeStar.star' (a : FreeStar ι) : FreeStar ι :=
  MonoidAlgebra.ofCoeff
    (Finsupp.mapDomain (Word.star ι) (Finsupp.mapRange (starRingEnd ℂ) (map_zero _) a.coeff))

lemma word_star_involutive (w : Word ι) : Word.star ι (Word.star ι w) = w := by
  simp [Word.star, List.map_map, Function.comp_def]
  exact FreeMonoid.ofList_toList w

lemma word_star_mul (v w : Word ι) :
    Word.star ι (v * w) = Word.star ι w * Word.star ι v := by
  have h : FreeMonoid.toList (v * w) = FreeMonoid.toList v ++ FreeMonoid.toList w :=
    FreeMonoid.toList_mul v w
  simp only [Word.star]
  rw [h, List.reverse_append, List.map_append, FreeMonoid.ofList_append]
  rfl

lemma freestar_star_add (a b : FreeStar ι) :
    FreeStar.star' ι (a + b) = FreeStar.star' ι a + FreeStar.star' ι b := by
  simp only [FreeStar.star', MonoidAlgebra.coeff_add, Finsupp.mapRange_add',
    Finsupp.mapDomain_add, MonoidAlgebra.ofCoeff_add]

lemma freestar_star_single (v : Word ι) (c : ℂ) :
    FreeStar.star' ι (MonoidAlgebra.single v c) =
      MonoidAlgebra.single (Word.star ι v) (starRingEnd ℂ c) := by
  simp only [FreeStar.star', MonoidAlgebra.coeff_single, Finsupp.mapRange_single,
    Finsupp.mapDomain_single, MonoidAlgebra.ofCoeff_single]

/-- The involution of the free *-algebra is involutive. -/
theorem FreeStar.star'_involutive (a : FreeStar ι) : FreeStar.star' ι (FreeStar.star' ι a) = a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [FreeStar.star']
  | add a b ha hb => simp only [freestar_star_add, ha, hb]
  | single w c => simp [FreeStar.star', word_star_involutive]

/-- The involution is additive. -/
theorem FreeStar.star'_add (a b : FreeStar ι) :
    FreeStar.star' ι (a + b) = FreeStar.star' ι a + FreeStar.star' ι b :=
  freestar_star_add ι a b

/-- The involution reverses products. -/
theorem FreeStar.star'_mul (a b : FreeStar ι) :
    FreeStar.star' ι (a * b) = FreeStar.star' ι b * FreeStar.star' ι a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [FreeStar.star']
  | add x y hx hy =>
      rw [add_mul, freestar_star_add, hx, hy, freestar_star_add, mul_add]
  | single v c =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp [FreeStar.star']
      | add x y hx hy =>
          rw [mul_add, freestar_star_add, hx, hy, freestar_star_add, add_mul]
      | single w d =>
          rw [MonoidAlgebra.single_mul_single, freestar_star_single,
            freestar_star_single, freestar_star_single,
            MonoidAlgebra.single_mul_single, word_star_mul, map_mul]
          exact congrArg (MonoidAlgebra.single (Word.star ι w * Word.star ι v)) (mul_comm _ _)

/-- The involution is conjugate-linear. -/
theorem FreeStar.star'_smul (c : ℂ) (a : FreeStar ι) :
    FreeStar.star' ι (c • a) = (starRingEnd ℂ c) • FreeStar.star' ι a := by
  apply MonoidAlgebra.coeff_injective
  change Finsupp.mapDomain (Word.star ι)
      (Finsupp.mapRange (starRingEnd ℂ) (map_zero _) (c • a.coeff)) =
    (starRingEnd ℂ c) • Finsupp.mapDomain (Word.star ι)
      (Finsupp.mapRange (starRingEnd ℂ) (map_zero _) a.coeff)
  rw [Finsupp.mapRange_smul' c (starRingEnd ℂ c) a.coeff (by
    intro x
    simp only [smul_eq_mul, map_mul]),
    Finsupp.mapDomain_smul]

noncomputable instance : StarRing (FreeStar ι) where
  star := FreeStar.star' ι
  star_involutive := FreeStar.star'_involutive ι
  star_mul := FreeStar.star'_mul ι
  star_add := FreeStar.star'_add ι

instance : StarModule ℂ (FreeStar ι) := ⟨FreeStar.star'_smul ι⟩

/-- The generator `x_i` as an element of the free *-algebra. -/
noncomputable def FreeStar.x (i : ι) : FreeStar ι :=
  MonoidAlgebra.of ℂ (Word ι) (FreeMonoid.of (i, false))

/-- Evaluation of the free *-algebra at a tuple `y` in a unital C*-algebra: the unital
algebra homomorphism sending `x_i` to `y i` and `x_i^*` to `(y i)^*`. -/
noncomputable def evalAlg {B : Type u} [CStarAlgebra B] (y : ι → B) : FreeStar ι →ₐ[ℂ] B :=
  MonoidAlgebra.lift ℂ B (Word ι)
    (FreeMonoid.lift fun p : ι × Bool => if p.2 then star (y p.1) else y p.1)

lemma eval_letter {B : Type u} [CStarAlgebra B] (y : ι → B) (p : ι × Bool) :
    (if !p.2 then star (y p.1) else y p.1) =
      star (if p.2 then star (y p.1) else y p.1) := by
  cases p with
  | mk i b => cases b <;> simp

lemma eval_word {B : Type u} [CStarAlgebra B] (y : ι → B) (w : Word ι) :
    (FreeMonoid.lift fun p : ι × Bool => if p.2 then star (y p.1) else y p.1)
        (Word.star ι w) =
      star ((FreeMonoid.lift fun p : ι × Bool => if p.2 then star (y p.1) else y p.1) w) := by
  rw [Word.star, FreeMonoid.lift_ofList]
  rw [show (FreeMonoid.lift fun p : ι × Bool => if p.2 then star (y p.1) else y p.1) w =
      ((FreeMonoid.toList w).map fun p : ι × Bool =>
        if p.2 then star (y p.1) else y p.1).prod from
    FreeMonoid.lift_apply _ w]
  generalize FreeMonoid.toList w = l
  induction l with
  | nil => simp
  | cons p l ih =>
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.prod_append, List.prod_cons, List.prod_nil, mul_one, star_mul]
      rw [ih, eval_letter]

/-- Evaluation is a *-homomorphism. -/
theorem evalAlg_star {B : Type u} [CStarAlgebra B] (y : ι → B) (a : FreeStar ι) :
    evalAlg ι y (star a) = star (evalAlg ι y a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [star_add, map_add, ha, hb]
  | single w c =>
      change evalAlg ι y (FreeStar.star' ι (MonoidAlgebra.single w c)) = _
      simp only [FreeStar.star', MonoidAlgebra.coeff_single, Finsupp.mapRange_single,
        Finsupp.mapDomain_single, MonoidAlgebra.ofCoeff_single, evalAlg]
      calc
        (MonoidAlgebra.lift ℂ B (Word ι)
            (FreeMonoid.lift fun p : ι × Bool => if p.2 then star (y p.1) else y p.1))
            (MonoidAlgebra.single (Word.star ι w) ((starRingEnd ℂ) c)) =
            (starRingEnd ℂ c) •
              (FreeMonoid.lift fun p : ι × Bool =>
                if p.2 then star (y p.1) else y p.1) (Word.star ι w) :=
          MonoidAlgebra.lift_single _ _ _
        _ = star c • star
              ((FreeMonoid.lift fun p : ι × Bool =>
                if p.2 then star (y p.1) else y p.1) w) := by rw [eval_word, Complex.star_def]
        _ = star (c • (FreeMonoid.lift fun p : ι × Bool =>
                if p.2 then star (y p.1) else y p.1) w) := (star_smul _ _).symm
        _ = star ((MonoidAlgebra.lift ℂ B (Word ι)
            (FreeMonoid.lift fun p : ι × Bool => if p.2 then star (y p.1) else y p.1))
            (MonoidAlgebra.single w c)) :=
          congrArg star (MonoidAlgebra.lift_single _ _ _).symm

/-- Evaluation sends the generator `x_i` to `y i`. -/
theorem evalAlg_x {B : Type u} [CStarAlgebra B] (y : ι → B) (i : ι) :
    evalAlg ι y (FreeStar.x ι i) = y i := by
  calc
    evalAlg ι y (FreeStar.x ι i) =
        (FreeMonoid.lift fun p : ι × Bool => if p.2 then star (y p.1) else y p.1)
          (FreeMonoid.of (i, false)) := MonoidAlgebra.lift_of _ _
    _ = y i := rfl

/-- A relation system: pairs `(p, η)` with `η ≥ 0`, read as `‖p(x)‖ ≤ η`. -/
abbrev Relations := Set (FreeStar ι × NNReal)

variable {ι}

/-- A representation of `(ι | R)`: a tuple in a unital C*-algebra satisfying
every relation. -/
structure Representation (R : Relations ι) where
  /-- The target algebra. -/
  B : Type u
  [cstar : CStarAlgebra B]
  /-- The images of the generators. -/
  y : ι → B
  /-- Every relation holds. -/
  sat : ∀ pr ∈ R, ‖evalAlg ι y pr.1‖ ≤ (pr.2 : ℝ)

attribute [instance] Representation.cstar

/-- The relations bound every generator: the generator norms are bounded over
all representations. This is Blackadar's requirement that the relations place an upper bound on the
norm of each generator. -/
def GeneratorsBounded (R : Relations ι) : Prop :=
  ∀ i : ι, ∃ c : ℝ, ∀ r : Representation R, ‖r.y i‖ ≤ c

/-- The universal seminorm: the supremum of the norms of an element over all
representations. It is meaningful when `GeneratorsBounded R` (see `univSeminorm_bddAbove`); the
family is never empty, since the zero algebra with `y = 0` satisfies every relation. Inconsistent
relations therefore give the zero algebra, which is correct. -/
noncomputable def univSeminorm (R : Relations ι) (a : FreeStar ι) : ℝ :=
  ⨆ r : Representation R, ‖evalAlg ι r.y a‖

lemma norm_word_le {ι : Type u} {B : Type u} [CStarAlgebra B]
    (y : ι → B) (c : ι → ℝ) (hy : ∀ i, ‖y i‖ ≤ c i) (w : Word ι) :
    ‖FreeMonoid.lift (fun p : ι × Bool => if p.2 then star (y p.1) else y p.1) w‖ ≤
      ((FreeMonoid.toList w).map fun p => c p.1).prod := by
  change FreeMonoid (ι × Bool) at w
  rw [FreeMonoid.lift_apply]
  generalize FreeMonoid.toList w = l
  induction l with
  | nil =>
      cases subsingleton_or_nontrivial B with
      | inl h => simp [Subsingleton.elim (1 : B) 0]
      | inr h => simp
  | cons p l ih =>
      simp only [List.map_cons, List.prod_cons]
      have hp : ‖if p.2 then star (y p.1) else y p.1‖ ≤ c p.1 := by
        cases h : p.2 <;> simp [hy p.1]
      exact (norm_mul_le _ _).trans
        (mul_le_mul hp ih (norm_nonneg _) ((norm_nonneg _).trans (hy p.1)))

/-- Under `GeneratorsBounded R` the family of norms is bounded above, so the
supremum is a genuine supremum. -/
theorem univSeminorm_bddAbove {R : Relations ι} (hR : GeneratorsBounded R) (a : FreeStar ι) :
    BddAbove (Set.range fun r : Representation R => ‖evalAlg ι r.y a‖) := by
  classical
  choose c hc using hR
  let d : ι → ℝ := fun i => max (c i) 0
  refine ⟨a.coeff.sum fun w z =>
    ‖z‖ * ((FreeMonoid.toList w).map fun p => d p.1).prod, ?_⟩
  rintro _ ⟨r, rfl⟩
  have hd (i : ι) : ‖r.y i‖ ≤ d i := (hc i r).trans (le_max_left _ _)
  calc
    ‖evalAlg ι r.y a‖ = ‖a.coeff.sum fun w z => z •
        FreeMonoid.lift (fun p : ι × Bool => if p.2 then star (r.y p.1) else r.y p.1) w‖ :=
      congrArg (fun x : r.B => ‖x‖) (MonoidAlgebra.lift_apply _ _)
    _ ≤ a.coeff.sum fun w z => ‖z •
          FreeMonoid.lift (fun p : ι × Bool => if p.2 then star (r.y p.1) else r.y p.1) w‖ := by
            apply norm_sum_le
    _ ≤ a.coeff.sum fun w z =>
        ‖z‖ * ((FreeMonoid.toList w).map fun p => d p.1).prod := by
          apply Finset.sum_le_sum
          intro w hw
          exact (norm_smul (a.coeff w)
            (FreeMonoid.lift
              (fun p : ι × Bool => if p.2 then star (r.y p.1) else r.y p.1) w)).trans_le
              (mul_le_mul_of_nonneg_left (norm_word_le r.y d hd w) (norm_nonneg _))

/-- Every representation is dominated: `‖a(y)‖ ≤ univSeminorm R a`. -/
theorem norm_evalAlg_le_univSeminorm {R : Relations ι} (hR : GeneratorsBounded R)
    (r : Representation R) (a : FreeStar ι) :
    ‖evalAlg ι r.y a‖ ≤ univSeminorm R a := by
  exact le_ciSup (univSeminorm_bddAbove hR a) r

/-- A C*-seminorm on a *-algebra over `ℂ` (Murphy 6.1). Nonnegativity, `p 0 = 0` and
`p (star a) = p a` follow from the fields. -/
structure IsCStarSeminorm (A : Type*) [Ring A] [Algebra ℂ A] [StarRing A] (p : A → ℝ) : Prop where
  add_le : ∀ a b, p (a + b) ≤ p a + p b
  smul : ∀ (c : ℂ) a, p (c • a) = ‖c‖ * p a
  mul_le : ∀ a b, p (a * b) ≤ p a * p b
  cstar : ∀ a, p (star a * a) = p a ^ 2

lemma freeStar_star_add {ι : Type u} (a b : FreeStar ι) :
    FreeStar.star' ι (a + b) = FreeStar.star' ι a + FreeStar.star' ι b := by
  unfold FreeStar.star'
  rw [MonoidAlgebra.coeff_add, Finsupp.mapRange_add', Finsupp.mapDomain_add,
    MonoidAlgebra.ofCoeff_add]

lemma evalAlg_star_direct {ι B : Type u} [CStarAlgebra B] (y : ι → B) (a : FreeStar ι) :
    evalAlg ι y (star a) = star (evalAlg ι y a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
      change evalAlg ι y (FreeStar.star' ι 0) = _
      simp only [FreeStar.star', MonoidAlgebra.coeff_zero, Finsupp.mapRange_zero,
        Finsupp.mapDomain_zero, MonoidAlgebra.ofCoeff_zero, map_zero, star_zero]
  | add a b ha hb =>
      change evalAlg ι y (FreeStar.star' ι (a + b)) = _
      rw [freeStar_star_add, map_add]
      change evalAlg ι y (star a) + evalAlg ι y (star b) = star (evalAlg ι y (a + b))
      rw [ha, hb, map_add, star_add]
  | single w c =>
      change evalAlg ι y (FreeStar.star' ι (MonoidAlgebra.single w c)) = _
      simp only [FreeStar.star', MonoidAlgebra.coeff_single, Finsupp.mapRange_single,
        Finsupp.mapDomain_single, MonoidAlgebra.ofCoeff_single, evalAlg]
      calc
        (MonoidAlgebra.lift ℂ B (Word ι)
            (FreeMonoid.lift fun p : ι × Bool => if p.2 then star (y p.1) else y p.1))
            (MonoidAlgebra.single (Word.star ι w) ((starRingEnd ℂ) c)) =
            (starRingEnd ℂ c) •
              (FreeMonoid.lift fun p : ι × Bool =>
                if p.2 then star (y p.1) else y p.1) (Word.star ι w) :=
          MonoidAlgebra.lift_single _ _ _
        _ = star c • star
              ((FreeMonoid.lift fun p : ι × Bool =>
                if p.2 then star (y p.1) else y p.1) w) := by
          rw [eval_word, Complex.star_def]
        _ = star (c • (FreeMonoid.lift fun p : ι × Bool =>
                if p.2 then star (y p.1) else y p.1) w) := (star_smul _ _).symm
        _ = star ((MonoidAlgebra.lift ℂ B (Word ι)
            (FreeMonoid.lift fun p : ι × Bool => if p.2 then star (y p.1) else y p.1))
            (MonoidAlgebra.single w c)) :=
          congrArg star (MonoidAlgebra.lift_single _ _ _).symm

lemma univSeminorm_nonneg {ι : Type u} {R : Relations ι} (a : FreeStar ι) :
    0 ≤ univSeminorm R a :=
  Real.iSup_nonneg fun r : Representation R => norm_nonneg (evalAlg ι r.y a)

/-- The universal seminorm is a C*-seminorm. -/
theorem isCStarSeminorm_univSeminorm {R : Relations ι} (hR : GeneratorsBounded R) :
    IsCStarSeminorm (FreeStar ι) (univSeminorm R) := by
  refine { add_le := ?_, smul := ?_, mul_le := ?_, cstar := ?_ }
  · intro a b
    apply Real.iSup_le
    · intro r
      calc
        ‖evalAlg ι r.y (a + b)‖ = ‖evalAlg ι r.y a + evalAlg ι r.y b‖ := by rw [map_add]
        _ ≤ ‖evalAlg ι r.y a‖ + ‖evalAlg ι r.y b‖ := norm_add_le _ _
        _ ≤ univSeminorm R a + univSeminorm R b :=
          add_le_add (norm_evalAlg_le_univSeminorm hR r a)
            (norm_evalAlg_le_univSeminorm hR r b)
    · exact add_nonneg (univSeminorm_nonneg a) (univSeminorm_nonneg b)
  · intro c a
    cases isEmpty_or_nonempty (Representation R)
    · simp [univSeminorm, iSup_of_empty', Real.sSup_empty]
    · simp only [univSeminorm, map_smul, norm_smul,
        ← Real.mul_iSup_of_nonneg (norm_nonneg c)]
  · intro a b
    apply Real.iSup_le
    · intro r
      rw [map_mul]
      calc
        ‖evalAlg ι r.y a * evalAlg ι r.y b‖ ≤ ‖evalAlg ι r.y a‖ * ‖evalAlg ι r.y b‖ :=
          norm_mul_le _ _
        _ ≤ univSeminorm R a * univSeminorm R b :=
          mul_le_mul (norm_evalAlg_le_univSeminorm hR r a)
            (norm_evalAlg_le_univSeminorm hR r b) (norm_nonneg _)
            ((norm_nonneg _).trans (norm_evalAlg_le_univSeminorm hR r a))
    · exact mul_nonneg (univSeminorm_nonneg a) (univSeminorm_nonneg b)
  · intro a
    cases isEmpty_or_nonempty (Representation R)
    · simp [univSeminorm, iSup_of_empty', Real.sSup_empty]
    · simp only [univSeminorm, map_mul, evalAlg_star_direct,
        CStarRing.norm_star_mul_self, ← pow_two]
      exact (Real.iSup_pow (fun r : Representation R => norm_nonneg (evalAlg ι r.y a)) 2).symm

end UnivCStar
