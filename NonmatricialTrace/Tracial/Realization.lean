/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene

The construction of a state of the cone from a strategy follows the idea of `stateOf` and
`isConeState_stateOf` in `MIPRE/Foundations/Tsirelson/Algebra.lean` of MIPRE
(https://github.com/vidick/MIPRE-formalization, commit 5926bdff5db621f44682a101007ef2fe3ae8d970),
in the setting of a C*-algebra with a tracial state. No text is copied.
-/
module

public import MIPRE.Foundations.TracialCommuting
public import NonmatricialTrace.Tracial.Certificate

@[expose] public section

/-!
# Tracial C*-strategies and one-family cone states

The game's two players use the same PVM family against a tracial state. Pulling
that state back along the free-polynomial evaluation gives a state of the
one-family linear-commutator cone. The one-family restriction is essential:
there is no additional two-sided commutator ideal or cross-player relation to
kill.
-/

noncomputable section

namespace NonmatricialTrace.Tracial

open MIPRE MIPRE.Tsirelson

namespace Tsirelson

open NCPoly ComplexConjugate

open scoped ComplexOrder

/-- Normalised self-adjoint idempotents in a C*-algebra are pairwise orthogonal.
The original `ProjectiveMeasurement` structure deliberately leaves this
consequence to the C*-setting. -/
theorem ProjectiveMeasurement.orthogonal {𝒜 X A : Type} [CStarAlgebra 𝒜]
    [Fintype A] [DecidableEq A] (P : ProjectiveMeasurement X A 𝒜)
    (x : X) {a b : A} (hab : a ≠ b) : P.M x a * P.M x b = 0 := by
  let : PartialOrder 𝒜 := CStarAlgebra.spectralOrder 𝒜
  have : StarOrderedRing 𝒜 := CStarAlgebra.spectralOrderedRing 𝒜
  have hstar (a : A) : star (P.M x a) = P.M x a := P.selfAdjoint x a
  have hidem (a : A) : P.M x a * P.M x a = P.M x a := P.projective x a
  have hcomp (c : A) : P.M x b * (P.M x c * P.M x b) =
      star (P.M x c * P.M x b) * (P.M x c * P.M x b) := by
    rw [star_mul, hstar, hstar, mul_assoc (P.M x b) (P.M x c) (P.M x c * P.M x b),
      ← mul_assoc (P.M x c) (P.M x c) (P.M x b), hidem]
  have hpos (c : A) : 0 ≤ P.M x b * (P.M x c * P.M x b) := by
    rw [hcomp]
    exact star_mul_self_nonneg _
  have hall : ∑ c, P.M x b * (P.M x c * P.M x b) = P.M x b := by
    rw [← Finset.mul_sum, ← Finset.sum_mul, P.normalized, one_mul, hidem]
  have hrest : ∑ c ∈ Finset.univ.erase b, P.M x b * (P.M x c * P.M x b) = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at hall
    rw [hidem, hidem] at hall
    simpa using hall
  have hba : P.M x b * (P.M x a * P.M x b) = 0 :=
    le_antisymm ((Finset.single_le_sum (fun c _ => hpos c)
      (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)).trans hrest.le) (hpos a)
  have hzero : P.M x a * P.M x b = 0 :=
    ((CStarRing.star_mul_self_eq_zero_iff _).mp ((hcomp a).symm.trans hba))
  have hcomp' : P.M x b * P.M x a = 0 := by
    rw [← star_eq_zero]
    rw [star_mul, hstar, hstar, hzero]
  calc
    P.M x a * P.M x b = star (P.M x b * P.M x a) := by rw [star_mul, hstar, hstar]
    _ = 0 := by rw [hcomp', star_zero]

end Tsirelson

namespace CommutingStrategy

open Tsirelson NCPoly ComplexConjugate

open scoped ComplexOrder

variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A]

/-- Evaluation of the one-family algebra in a synchronous C*-strategy. -/
def polyEvalStar {G : SynchronousGame X A} (S : CommutingStrategy G) :
    NCPoly (SyncGen X A) →⋆ₐ[ℂ] S.alg :=
  NCPoly.evalStar
    (fun g => match g with
      | Sum.inl p => S.P.M p.1 p.2
      | Sum.inr p => p.1.elim)
    (fun g => by
      rcases g with ⟨x, a⟩ | ⟨y, b⟩
      · exact S.P.selfAdjoint x a
      · exact y.elim)

/-- The pullback of the strategy's tracial state to the free one-family
algebra. -/
def stateOf {G : SynchronousGame X A} (S : CommutingStrategy G) :
    NCPoly (SyncGen X A) →ₗ[ℂ] ℂ :=
  S.τ.toLinearMap.comp (CommutingStrategy.polyEvalStar S).toLinearMap

/-- The pullback is unital (Hermitian-ness is `stateOf_star`). -/
@[simp] theorem stateOf_one {G : SynchronousGame X A} (S : CommutingStrategy G) :
    (CommutingStrategy.stateOf S) 1 = 1 := by simp [stateOf]

/-- Evaluation commutes with the star. -/
theorem stateOf_star {G : SynchronousGame X A} (S : CommutingStrategy G)
    (z : NCPoly (SyncGen X A)) :
    (CommutingStrategy.stateOf S) (star z) = conj ((CommutingStrategy.stateOf S) z) := by
  show S.τ ((CommutingStrategy.polyEvalStar S) (star z)) =
    conj (S.τ ((CommutingStrategy.polyEvalStar S) z))
  rw [map_star, S.τ.map_star]

/-- Ordinary one-family relations are identities in the strategy algebra. The
second-family relations are vacuous. -/
theorem polyEval_eq_zero_of_mem_rels {G : SynchronousGame X A} (S : CommutingStrategy G)
    {ρ : NCPoly (SyncGen X A)} (hρ : ρ ∈ syncRels X A) :
    (CommutingStrategy.polyEvalStar S) ρ = 0 := by
  rcases hρ with hrel | ⟨x, a, b, hab, rfl⟩
  · rcases hrel with (⟨x, rfl⟩ | ⟨y, rfl⟩) | ⟨p, rfl⟩
    · simp [polyEvalStar, eG, S.P.normalized]
    · exact y.elim
    · exact p.2.1.elim
  · simp [polyEvalStar, syncE, ProjectiveMeasurement.orthogonal S.P x hab]

/-- An ideal monomial for the ordinary normalisation relations has zero state. -/
theorem stateOf_idealMonomial {G : SynchronousGame X A} (S : CommutingStrategy G)
    (c : ℂ) (w : FreeMonoid (SyncGen X A)) (ρ : {ρ // ρ ∈ syncRels X A})
    (w' : FreeMonoid (SyncGen X A)) :
    (CommutingStrategy.stateOf S) (c • (single w 1 * ρ.1 * single w' 1)) = 0 := by
  simp [stateOf, (CommutingStrategy.polyEval_eq_zero_of_mem_rels S) ρ.2]

/-- Positivity on one hermitian square. The optional second-family generator is
vacuous; an ordinary generator is an idempotent projection. -/
theorem stateOf_sos_nonneg {G : SynchronousGame X A} (S : CommutingStrategy G)
    (g : Option (SyncGen X A)) (s : NCPoly (SyncGen X A)) :
    0 ≤ ((CommutingStrategy.stateOf S) (star s * g.elim 1 gen * s)).re := by
  rcases g with _ | ⟨x, a⟩ | ⟨y, b⟩
  · have h := S.τ.star_mul_self_nonneg ((CommutingStrategy.polyEvalStar S) s)
    have e : (CommutingStrategy.stateOf S) (star s * (none : Option (SyncGen X A)).elim 1 gen * s) =
        S.τ (star ((CommutingStrategy.polyEvalStar S) s) *
          (CommutingStrategy.polyEvalStar S) s) := by
      simp [stateOf, map_mul, map_star]
    rw [e]
    exact (Complex.le_def.mp h).1
  · have heval : (CommutingStrategy.polyEvalStar S) (gen (Sum.inl (x, a))) = S.P.M x a := by
      simp [polyEvalStar]
    have he : star (S.P.M x a * (CommutingStrategy.polyEvalStar S) s) *
          (S.P.M x a * (CommutingStrategy.polyEvalStar S) s) =
        (CommutingStrategy.polyEvalStar S) (star s * gen (Sum.inl (x, a)) * s) := by
      rw [star_mul, S.P.selfAdjoint, map_mul, map_mul, map_star, heval]
      rw [mul_assoc (star ((CommutingStrategy.polyEvalStar S) s)) (S.P.M x a)
          (S.P.M x a * (CommutingStrategy.polyEvalStar S) s),
        ← mul_assoc (S.P.M x a) (S.P.M x a) ((CommutingStrategy.polyEvalStar S) s),
        S.P.projective x a,
        mul_assoc (star ((CommutingStrategy.polyEvalStar S) s)) (S.P.M x a)
          ((CommutingStrategy.polyEvalStar S) s)]
    have h := S.τ.star_mul_self_nonneg (S.P.M x a * (CommutingStrategy.polyEvalStar S) s)
    rw [he] at h
    exact (Complex.le_def.mp h).1
  · exact y.elim

/-- The pullback vanishes on the ordinary ideal. -/
theorem stateOf_idealPoly {G : SynchronousGame X A} (S : CommutingStrategy G)
    (ι : List (ℂ × FreeMonoid (SyncGen X A) × {ρ // ρ ∈ syncRels X A} ×
      FreeMonoid (SyncGen X A))) : (CommutingStrategy.stateOf S) (idealPoly ι) = 0 := by
  induction ι with
  | nil => simp [stateOf]
  | cons t ι ih =>
    rw [idealPoly_cons, map_add, (CommutingStrategy.stateOf_idealMonomial S), ih, add_zero]

/-- The pullback vanishes on scalar-linear commutators. -/
theorem stateOf_wordCommutatorPoly {G : SynchronousGame X A} (S : CommutingStrategy G)
    (γ : List (ℂ × FreeMonoid (SyncGen X A) × FreeMonoid (SyncGen X A))) :
    (CommutingStrategy.stateOf S) (wordCommutatorPoly γ) = 0 := by
  induction γ with
  | nil => simp [stateOf]
  | cons t γ ih =>
    rw [wordCommutatorPoly_cons, map_add, ih, add_zero]
    rw [map_smul, smul_eq_mul, stateOf, LinearMap.comp_apply, map_sub, map_sub]
    change t.1 * (S.τ ((CommutingStrategy.polyEvalStar S) (single t.2.1 1 * single t.2.2 1)) -
      S.τ ((CommutingStrategy.polyEvalStar S) (single t.2.2 1 * single t.2.1 1))) = 0
    rw [map_mul (CommutingStrategy.polyEvalStar S), map_mul (CommutingStrategy.polyEvalStar S),
      S.τ.map_mul_comm, sub_self, mul_zero]

/-- Positivity on a sum of hermitian squares. -/
theorem stateOf_sosPoly_nonneg {G : SynchronousGame X A} (S : CommutingStrategy G)
    (σ : List (Option (SyncGen X A) × NCPoly (SyncGen X A))) :
    0 ≤ ((CommutingStrategy.stateOf S) (sosPoly σ)).re := by
  induction σ with
  | nil => simp [stateOf]
  | cons p σ ih =>
    rw [sosPoly_cons, map_add, Complex.add_re]
    exact add_nonneg ((CommutingStrategy.stateOf_sos_nonneg S) p.1 p.2) ih

/-- **Every tracial C*-strategy pulls back to a state of the tracial cone.** -/
theorem isTracialConeState_stateOf {G : SynchronousGame X A}
    (S : CommutingStrategy G) : IsTracialConeState (CommutingStrategy.stateOf S) where
  map_one := (CommutingStrategy.stateOf_one S)
  re_nonneg m hm := by
    obtain ⟨σ, ι, γ, a, ha, rfl⟩ := exists_decomp_of_mem_tracialCone hm
    have hs := (CommutingStrategy.stateOf_sosPoly_nonneg S) σ
    have ha0 : ((CommutingStrategy.stateOf S) a).re = 0 := by
      have h := (CommutingStrategy.stateOf_star S) a
      rw [ha, map_neg] at h
      have h2 := congrArg Complex.re h
      rw [Complex.neg_re, Complex.conj_re] at h2
      linarith
    rw [map_add, map_add, map_add, (CommutingStrategy.stateOf_idealPoly S),
      (CommutingStrategy.stateOf_wordCommutatorPoly S),
      add_zero, add_zero, Complex.add_re]
    linarith

/-- Evaluation of the synchronous game polynomial gives exactly the strategy
value. -/
theorem stateOf_syncGamePoly {G : SynchronousGame X A} (S : CommutingStrategy G) :
    ((CommutingStrategy.stateOf S) (syncGamePoly G)).re = S.value := by
  unfold CommutingStrategy.value tracialValue syncGamePoly
  simp only [stateOf, LinearMap.comp_apply, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e : ∀ (x : X) (a : A), (CommutingStrategy.polyEvalStar S) (syncE x a) = S.P.M x a := by
    intro x a; simp [polyEvalStar, syncE]
  show (S.τ.toLinearMap ((CommutingStrategy.polyEvalStar S) _)).re = _
  rw [map_smul, map_smul, smul_eq_mul, map_mul (CommutingStrategy.polyEvalStar S), e, e]
  split_ifs with h <;> simp

end CommutingStrategy

namespace Tsirelson

open NCPoly ComplexConjugate

open scoped ComplexOrder

section Nonempty

variable {X A : Type} [Fintype X] [Fintype A]

/-- The one-family tracial cone state space is inhabited. -/
theorem nonempty_tracialConeState [DecidableEq A] [Nonempty A]
    (G : SynchronousGame X A) :
    Nonempty {L : NCPoly (SyncGen X A) →ₗ[ℂ] ℂ // IsTracialConeState L} := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  -- the deterministic scalar strategy that always answers `a₀`
  let S : CommutingStrategy G :=
    { alg := ℂ
      τ :=
        { toLinearMap := LinearMap.id
          nonneg' := fun m => by simpa using (star_mul_self_nonneg m)
          map_one' := rfl
          map_mul_comm' := fun m n => mul_comm m n }
      P :=
        { M := fun _ a => if a = a₀ then 1 else 0
          selfAdjoint := by intro x a; split_ifs <;> simp
          projective := by intro x a; split_ifs <;> simp
          normalized := by
            intro x
            exact Fintype.sum_ite_eq' a₀ (fun _ => (1 : ℂ)) } }
  exact ⟨CommutingStrategy.stateOf S, CommutingStrategy.isTracialConeState_stateOf S⟩

end Nonempty

section Comparison

variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A]

/-- Every tracial C*-strategy has value at most the tracial cone-state
supremum. -/
theorem commValue_le_tracialConeValue (G : SynchronousGame X A) :
    commValue G ≤ tracialConeValue G := by
  refine Real.iSup_le (fun S => ?_) (tracialConeValue_nonneg G)
  rw [← (CommutingStrategy.stateOf_syncGamePoly S)]
  exact re_map_gamePoly_le_tracialConeValue (CommutingStrategy.isTracialConeState_stateOf S) G

end Comparison

end Tsirelson

end NonmatricialTrace.Tracial

end
