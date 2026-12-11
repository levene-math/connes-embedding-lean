/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module

public import Mathlib
public import NonmatricialTrace.Connes.Core
public import NonmatricialTrace.Connes.KaplanskyRoute

@[expose] public section

/-!
The final statement of Connes' embedding problem, proved using the bicommutant theorem and self-adjoint Kaplansky density.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NonmatricialTrace.Connes

/-- **Failure of Connes' embedding conjecture** through extreme tracial states, GNS, bicommutant and Kaplansky density. -/
theorem exists_II1_factor_not_embeddable :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℂ),
      IsII₁Factor M τ ∧
      ∀ ω : Ultrafilter ℕ, (ω : Filter ℕ) ≤ Filter.cofinite → ¬ TracialEmbedding M τ ω :=
  exists_II1_factor_not_embeddable_of routeK

end NonmatricialTrace.Connes
