/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module

public import Mathlib
public import NonmatricialTrace.Connes.Route

@[expose] public section

/-!
The route-neutral core. `MatricialOfTracialEmbedding` is the statement of `lem:embed-matricial`
Step 4, and `exists_II1_factor_not_embeddable_of` is the assembly from it. Each route proves the
Prop in its own file, and a final file applies the assembly to that proof.

This file imports no route.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NonmatricialTrace.Connes

open Filter Topology NonmatricialTrace.Challenge
open scoped ComplexOrder InnerProductSpace

/-- `lem:embed-matricial` Step 4. If a finite factor embeds into `R^ω`, then every tracial state
that factors through it has matricial moments. -/
def MatricialOfTracialEmbedding : Prop :=
  ∀ {B : Type} [CStarAlgebra B] {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {τ : M.toStarSubalgebra → ℂ} (_hM : IsFiniteFactor M τ) (ω : Ultrafilter ℕ)
    (_hω : (ω : Filter ℕ) ≤ Filter.cofinite) (_hemb : TracialEmbedding M τ ω)
    (π : B →⋆ₐ[ℂ] M.toStarSubalgebra) (φ : B →ₗ[ℂ] ℂ) (_hφ : ∀ b, τ (π b) = φ b)
    {m : ℕ} (e : Fin m → B), IsMatricial φ e

/-- The assembly, from any proof of `MatricialOfTracialEmbedding`. -/
theorem exists_II1_factor_not_embeddable_of (h : MatricialOfTracialEmbedding) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℂ),
      IsII₁Factor M τ ∧
      ∀ ω : Ultrafilter ℕ, (ω : Filter ℕ) ≤ Filter.cofinite → ¬ TracialEmbedding M τ ω := by
  obtain ⟨B, _, _, τ, m, e, hτ⟩ := exists_separable_not_matricial
  obtain ⟨φ, hφ, hnm⟩ := exists_extreme_not_matricial τ m e hτ
  obtain ⟨H, _, _, _, _, M, τM, π, hM, hπ⟩ := extreme_gns_factor φ hφ
  have hinf : ¬ FiniteDimensional ℂ M.toStarSubalgebra := fun hfin =>
    hnm (matricial_of_finiteDimensional hM hfin π φ hπ e)
  exact ⟨H, ‹_›, ‹_›, ‹_›, ‹_›, M, τM, hM.isII₁Factor hinf, fun ω hω hemb =>
    hnm (h hM ω hω hemb π φ hπ e)⟩

end NonmatricialTrace.Connes
