/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Modifications copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick, Rupert Levene

This file is a modification of `MIPRE/Foundations/Tsirelson/Algebra.lean`,
`MIPRE/Foundations/Tsirelson/Positivstellensatz.lean` of MIPRE
(https://github.com/vidick/MIPRE-formalization, commit 5926bdff5db621f44682a101007ef2fe3ae8d970,
Apache 2.0). Changes: every declaration is adapted from the cone of MIPRE to the tracial cone, from
`isConeState_complexify`, `exists_isConeState_of_not_mem`, `cone_archimedean`,
`re_map_smul_one_sub_gamePoly` (inlined) and `sub_gamePoly_mem_cone_of_lt`. The proof of
`isTracialConeState_complexify` applies `isConeState_complexify` of MIPRE.
-/
module

public import NonmatricialTrace.Tracial.Cone

@[expose] public section

/-!
# A Positivstellensatz for tracial game values

The tracial cone contains the ordinary game cone, so it is Archimedean. The same
Riesz-separation argument as in the commuting-operator case therefore applies.
The additional linear commutator terms enforce traciality of the complexified
separating functional, without imposing commutativity on its GNS operators.

This file adapts `sub_gamePoly_mem_cone_of_lt` of
`MIPRE/Foundations/Tsirelson/Positivstellensatz.lean` to the tracial cone.
-/

noncomputable section

namespace NonmatricialTrace.Tracial

open MIPRE MIPRE.Tsirelson

namespace Tsirelson

open NCPoly ComplexConjugate

section Separation

variable {X A : Type*} [Fintype A]

/-- The tracial cone is Archimedean because the ordinary game cone is contained
in it. -/
theorem tracialCone_archimedean (y : NCPoly (SyncGen X A)) :
    ∃ N : ℝ, N • (1 : NCPoly (SyncGen X A)) + y ∈ tracialCone X A := by
  obtain ⟨N, hN⟩ := cone_archimedean y
  exact ⟨N, cone_le_tracialCone X A hN⟩

/-- Complexification of a real functional nonnegative on the tracial cone. -/
theorem isTracialConeState_complexify {L₀ : NCPoly (SyncGen X A) →ₗ[ℝ] ℝ}
    (h1 : L₀ 1 = 1) (hM : ∀ m ∈ tracialCone X A, 0 ≤ L₀ m) :
    IsTracialConeState (complexify L₀) where
  map_one :=
    (isConeState_complexify (Y := Empty) (B := Empty) h1
      fun m hm => hM m (cone_le_tracialCone X A hm)).map_one
  re_nonneg m hm := by rw [re_complexify]; exact hM m hm

/-- Separation by a tracial cone state. -/
theorem exists_tracialConeState_of_not_mem {h : NCPoly (SyncGen X A)}
    (hh : h ∉ tracialCone X A) :
    ∃ L : NCPoly (SyncGen X A) →ₗ[ℂ] ℂ,
      IsTracialConeState L ∧ (L h).re ≤ 0 := by
  obtain ⟨L₀, h1, hM, hLh⟩ :=
    exists_separating_functional_of_archimedean (tracialCone X A)
      (1 : NCPoly (SyncGen X A)) tracialCone_archimedean
      (cone_le_tracialCone X A NCPoly.one_mem_qmod) h hh
  exact ⟨complexify L₀, isTracialConeState_complexify h1 hM, by rw [re_complexify]; exact hLh⟩

end Separation

section Value

variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]

/-- **The tracial Positivstellensatz.** Whenever every tracial cone state
assigns value strictly below `r`, the difference `r·1 - W_G` has a tracial-cone
certificate. -/
lemma sub_gamePoly_mem_tracialCone_of_forall_lt (G : SynchronousGame X A) {r : ℝ}
    (h : ∀ L : NCPoly (SyncGen X A) →ₗ[ℂ] ℂ, IsTracialConeState L →
      (L (syncGamePoly G)).re < r) :
    r • (1 : NCPoly (SyncGen X A)) - syncGamePoly G ∈ tracialCone X A := by
  by_contra hh
  obtain ⟨L, hL, hLh⟩ := exists_tracialConeState_of_not_mem hh
  have hr : r • (1 : NCPoly (SyncGen X A)) = ((r : ℝ) : ℂ) • 1 := rfl
  rw [hr, map_sub, map_smul, hL.map_one, smul_eq_mul, mul_one, Complex.sub_re,
    Complex.ofReal_re] at hLh
  have hW := h L hL
  linarith

end Value

end Tsirelson

end NonmatricialTrace.Tracial

end
