/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module

public import Mathlib
public import NonmatricialTrace.Connes.Ultrapower

@[expose] public section

/-!
Connes' embedding problem in its original form: there is a separable II_1 factor that does not embed,
trace-preservingly, into the tracial ultrapower `R^ω` of the hyperfinite II_1 factor, for any
nonprincipal ultrafilter `ω` on `ℕ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NonmatricialTrace.Connes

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

end NonmatricialTrace.Connes
