/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Modifications copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick, Rupert Levene

This file is a modification of `MIPRE/Foundations/Tsirelson/Closed.lean` of MIPRE
(https://github.com/vidick/MIPRE-formalization, commit 5926bdff5db621f44682a101007ef2fe3ae8d970,
Apache 2.0). Changes: the declarations on the space of tracial-cone states, `tracialStateSpace` and
its closedness and compactness, are adapted from `stateSpace` and its lemmas. The attainment
theorems are new or follow the idea of `Separation.lean`.
-/
module
public import MIPRE.Foundations.Tsirelson.Closed
public import NonmatricialTrace.Tracial.Certificate
public import NonmatricialTrace.Tracial.Realization
public import NonmatricialTrace.Tracial.Completion
public import MIPRE.Tactics

@[expose] public section

/-!
# Attainment of the synchronous commuting value

For a synchronous game on a nonempty answer alphabet, the commuting (tracial)
value `commValue G` is attained by a `CommutingStrategy`.

The tracial cone states of the one-family algebra, read through their values on words, form a
closed subset of a product of closed unit disks (`isCompact_tracialStateSpace`): the bound
`‖L w‖ ≤ 1` is that of the underlying cone state (`IsTracialConeState.toIsConeState`), and the
defining conditions are closed. The payoff `φ ↦ Re φ(payoff polynomial)` is continuous, so it
attains its maximum, which is `tracialConeValue G`. The GNS strategy of the maximiser
(`coneCommutingStrategy`) has that value, and `commValue G` is at least that value and at most
`tracialConeValue G` (`commValue_le_tracialConeValue`).

## Main declarations

* `Tsirelson.isCompact_tracialStateSpace`;
* `Tsirelson.exists_tracialConeState_value_eq`;
* `exists_commutingStrategy_value_eq_commValue`.

The compactness argument adapts `MIPRE/Foundations/Tsirelson/Closed.lean` to the tracial cone
states.
-/

noncomputable section

namespace NonmatricialTrace.Tracial

open MIPRE MIPRE.Tsirelson

namespace Tsirelson

section StateSpace

variable (X A : Type*) [Fintype A]

/-- **The tracial state space of the one-family algebra**, in coordinates: the word values
`φ : FreeMonoid (SyncGen X A) → ℂ` whose linear extension is a tracial cone state. -/
def tracialStateSpace : Set (FreeMonoid (SyncGen X A) → ℂ) :=
  {φ | IsTracialConeState (extend φ)}

variable {X A}

/-- Membership in the tracial state space, unfolded. -/
theorem mem_tracialStateSpace_iff {φ : FreeMonoid (SyncGen X A) → ℂ} :
    φ ∈ tracialStateSpace X A ↔
      extend φ 1 = 1 ∧ ∀ m ∈ tracialCone X A, 0 ≤ (extend φ m).re :=
  ⟨fun h => ⟨h.map_one, h.re_nonneg⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The tracial state space is closed in the product topology. -/
theorem isClosed_tracialStateSpace : IsClosed (tracialStateSpace X A) := by
  have h : tracialStateSpace X A = {φ | extend φ 1 = 1} ∩
      ⋂ m ∈ tracialCone X A, {φ | 0 ≤ (extend φ m).re} := by
    ext φ
    simp only [mem_tracialStateSpace_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  exact (isClosed_eq (continuous_extend_apply 1) continuous_const).inter
    (isClosed_biInter fun m _ => isClosed_le continuous_const
      (Complex.continuous_re.comp (continuous_extend_apply m)))

/-- The tracial state space lies in the product of closed unit disks. -/
theorem tracialStateSpace_subset_pi :
    tracialStateSpace X A ⊆ Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1 := by
  intro φ hφ w _
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := IsConeState.norm_map_single_one_le hφ.toIsConeState w
  rwa [extend_single_one] at h

/-- **The tracial state space is compact**: a closed subset of a product of closed disks. -/
theorem isCompact_tracialStateSpace : IsCompact (tracialStateSpace X A) :=
  (isCompact_univ_pi fun _ => isCompact_closedBall 0 1).of_isClosed_subset
    isClosed_tracialStateSpace tracialStateSpace_subset_pi

end StateSpace

section Attainment

variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] [Nonempty A]

/-- **The tracial cone value is attained** by a tracial cone state. -/
theorem exists_tracialConeState_value_eq (G : SynchronousGame X A) :
    ∃ L : NCPoly (SyncGen X A) →ₗ[ℂ] ℂ,
      IsTracialConeState L ∧ (L (syncGamePoly G)).re = tracialConeValue G := by
  have hnon := nonempty_tracialConeState G
  have hne : (tracialStateSpace X A).Nonempty := by
    obtain ⟨⟨L, hL⟩⟩ := hnon
    refine ⟨fun w => L (NCPoly.single w 1), ?_⟩
    change IsTracialConeState (extend _)
    rwa [extend_apply_single_one]
  obtain ⟨φ, hφ, hmax⟩ := isCompact_tracialStateSpace.exists_isMaxOn hne
    (Complex.continuous_re.comp (continuous_extend_apply (syncGamePoly G))).continuousOn
  refine ⟨extend φ, hφ, le_antisymm (re_map_gamePoly_le_tracialConeValue hφ G) ?_⟩
  refine ciSup_le fun L => ?_
  have hmem : (fun w => L.1 (NCPoly.single w 1)) ∈ tracialStateSpace X A := by
    change IsTracialConeState (extend _)
    rw [extend_apply_single_one]
    exact L.2
  have := hmax hmem
  simpa [extend_apply_single_one] using this

end Attainment

end Tsirelson

section Commuting

variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] [Nonempty A]

/-- **The commuting value of a synchronous game is attained** by a tracial strategy. -/
theorem exists_commutingStrategy_value_eq_commValue (G : SynchronousGame X A) :
    ∃ S : CommutingStrategy G, S.value = commValue G := by
  obtain ⟨L, hL, hval⟩ := Tsirelson.exists_tracialConeState_value_eq G
  refine ⟨Tsirelson.coneCommutingStrategy hL G, le_antisymm ?_ ?_⟩
  · exact le_ciSup (CommutingStrategy.bddAbove_range_value G) _
  · rw [Tsirelson.value_coneCommutingStrategy hL G, hval]
    exact Tsirelson.commValue_le_tracialConeValue G

end Commuting

end NonmatricialTrace.Tracial

end
