/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module

public import MIPRE.Foundations.GuardSorryFree
public import Mathlib
public import NonmatricialTrace.Connes.Final
public import NonmatricialTrace.ConnesSolution
public import NonmatricialTrace.Connes.SanityRFactor

@[expose] public section

/-!
Axiom checks for the bicommutant theorem, Kaplansky density and the positive control on the
hyperfinite algebra `R`.

`routeK_of_kaplansky` proves `MatricialOfTracialEmbedding` from `KaplanskySelfAdjoint` as an
explicit hypothesis. `kaplansky_selfAdjoint`, `bicommutant_strongApprox` and `extreme_gns_factor`
are proved; the `#print axioms` commands below expose the dependencies of the main results. The
hypothesis `ExtremeGNSFactor` in `exists_II1_factor_not_embeddable_of_kaplansky_gns` is unnecessary
but harmless.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NonmatricialTrace.Connes

theorem routeK_of_kaplansky (hK : KaplanskySelfAdjoint) : MatricialOfTracialEmbedding := by
  intro B _ H _ _ _ M τ hM ω hω hemb π φ hφ _m e
  exact matricial_of_tracialEmbedding_K_of hK hM ω hω hemb π φ hφ e

/-- `KaplanskySelfAdjoint` unfolds to a `∀` statement. -/
example : KaplanskySelfAdjoint =
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H →L[ℂ] H),
      x ∈ StarSubalgebra.centralizer ℂ
        (StarSubalgebra.centralizer ℂ (A : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H)) →
      IsSelfAdjoint x → StrongApprox {a | a ∈ A ∧ IsSelfAdjoint a ∧ ‖a‖ ≤ ‖x‖} x := rfl

/-- The statement of `extreme_gns_factor`, as a Prop. -/
def ExtremeGNSFactor : Prop :=
  ∀ {B : Type} [CStarAlgebra B] [TopologicalSpace.SeparableSpace B]
    (φ : B →ₗ[ℂ] ℂ) (_ : φ ∈ (tracialStates B).extremePoints ℝ),
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℂ)
      (π : B →⋆ₐ[ℂ] M.toStarSubalgebra), IsFiniteFactor M τ ∧ ∀ b, τ (π b) = φ b

example : type_of% @extreme_gns_factor = ExtremeGNSFactor := rfl

/-- The assembly of `Core.lean` from explicit Kaplansky and extreme-factor hypotheses. -/
theorem exists_II1_factor_not_embeddable_of_kaplansky_gns (hK : KaplanskySelfAdjoint)
    (hG : ExtremeGNSFactor) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℂ),
      IsII₁Factor M τ ∧
      ∀ ω : Ultrafilter ℕ, (ω : Filter ℕ) ≤ Filter.cofinite → ¬ TracialEmbedding M τ ω := by
  obtain ⟨B, _, _, τ, m, e, hτ⟩ := exists_separable_not_matricial
  obtain ⟨φ, hφ, hnm⟩ := exists_extreme_not_matricial τ m e hτ
  obtain ⟨H, _, _, _, _, M, τM, π, hM, hπ⟩ := hG φ hφ
  have hinf : ¬ FiniteDimensional ℂ M.toStarSubalgebra := fun hfin =>
    hnm (matricial_of_finiteDimensional hM hfin π φ hπ e)
  exact ⟨H, ‹_›, ‹_›, ‹_›, ‹_›, M, τM, hM.isII₁Factor hinf, fun ω hω hemb =>
    hnm (routeK_of_kaplansky hK hM ω hω hemb π φ hπ e)⟩

end NonmatricialTrace.Connes

#guard_sorry_free NonmatricialTrace.Connes.extreme_gns_factor
#guard_sorry_free NonmatricialTrace.Connes.bicommutant_strongApprox
#guard_sorry_free NonmatricialTrace.Connes.kaplansky_selfAdjoint
#guard_sorry_free NonmatricialTrace.Connes.routeK
#guard_sorry_free NonmatricialTrace.Connes.exists_II1_factor_not_embeddable
#guard_sorry_free NonmatricialTrace.ConnesChallenge.exists_II1_factor_not_embeddable
#guard_sorry_free NonmatricialTrace.Connes.isII₁Factor_R

#print axioms NonmatricialTrace.Connes.exists_II1_factor_not_embeddable_of_kaplansky_gns
#print axioms NonmatricialTrace.Connes.routeK_of_kaplansky
#print axioms NonmatricialTrace.Connes.exists_II1_factor_not_embeddable_of
#print axioms NonmatricialTrace.Connes.extreme_gns_factor
#print axioms NonmatricialTrace.Connes.routeK
#print axioms NonmatricialTrace.Connes.kaplanskySelfAdjoint
#print axioms NonmatricialTrace.Connes.exists_II1_factor_not_embeddable
#print axioms NonmatricialTrace.ConnesChallenge.exists_II1_factor_not_embeddable
#print axioms NonmatricialTrace.Connes.isII₁Factor_R
