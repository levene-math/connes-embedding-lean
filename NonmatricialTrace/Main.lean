/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module
public import MIPRE.Tsirelson
public import NonmatricialTrace.Tracial.SyncSeparation
public import NonmatricialTrace.Tracial.Attainment
public import NonmatricialTrace.Tracial.CodedSemantics
public import NonmatricialTrace.PSSTW.UniversalTrace
public import NonmatricialTrace.KPS.ApproxMatricial

@[expose] public section

/-!
# Synchronous separation and the synchronous tracial witness

Downstream of `MIPRE.Tsirelson`. These results build on MIPRE (Vidick et al.), the formalisation
of MIP* = RE by Ji, Natarajan, Vidick, Wright and Yuen.
-/

namespace NonmatricialTrace.Tracial

open MIPRE MIPRE.Tsirelson

open HaltingGameValue (GameData) in
/-- **Synchronous separation**: some described game `G` has `val*(G) ≤ 1/2` and synchronous
tracial value `commValue G.syncGame = 1`. The value `1` is attained: see
`separation_tracial_attained`. -/
theorem separation_tracial :
    ∃ d : GameData, quantumValue d.game ≤ 1 / 2 ∧ commValue d.syncGame = 1 := by
  obtain ⟨g, hg, h⟩ := Halting.halting_reduction_both_of MIPRE.gapCompression Cost.selfUniversal
  exact exists_quantumValue_le_half_commValue_eq_one_of g hg
    (fun c hc => ((h c).1 hc).1) (fun c hc => ((h c).2 hc).2) tracialUpperRE

open HaltingGameValue (GameData) in
/-- **Synchronous separation with an attained strategy**: some described game `G` has
`val*(G) ≤ 1/2`, and a tracial strategy of value exactly `1`. -/
theorem separation_tracial_attained :
    ∃ d : GameData, quantumValue d.game ≤ 1 / 2 ∧
      ∃ S : CommutingStrategy d.syncGame, S.value = 1 := by
  obtain ⟨d, hq, h1⟩ := separation_tracial
  obtain ⟨S, hS⟩ := exists_commutingStrategy_value_eq_commValue d.syncGame
  exact ⟨d, hq, S, hS.trans h1⟩

open HaltingGameValue (GameData) in
/-- **A synchronous tracial witness outside `C_qa`**: some
described game `d` has `val*(d) ≤ 1/2`, and a commuting strategy `S` (a tracial state on a unital
C*-algebra with a projective measurement per question) of value `1` whose correlation
`p(a,b|x,y) = Re τ(M^x_a M^y_b)` lies in `C_qc`, is not in `C_qa`, and satisfies
`p(a,b|x,x) = 0` for `a ≠ b` and every question `x`. No positivity of the diagonal is needed. -/
theorem exists_sync_tracial_witness :
    ∃ d : GameData, quantumValue d.game ≤ 1 / 2 ∧
      ∃ S : CommutingStrategy d.syncGame, S.value = 1 ∧
        (fun x y a b => (S.τ (S.P.M x a * S.P.M y b)).re) ∈
            Cqc (Fin (d.nX + 1)) (Fin (d.nX + 1)) (Fin (d.nA + 1)) (Fin (d.nA + 1)) ∧
        (fun x y a b => (S.τ (S.P.M x a * S.P.M y b)).re) ∉
            Cqa (Fin (d.nX + 1)) (Fin (d.nX + 1)) (Fin (d.nA + 1)) (Fin (d.nA + 1)) ∧
        ∀ x a b, a ≠ b → (S.τ (S.P.M x a * S.P.M x b)).re = 0 := by
  obtain ⟨d, hq, S, hS⟩ := separation_tracial_attained
  have hcorr : S.toCommutingOperatorStrategy.correlation =
      fun x y a b => (S.τ (S.P.M x a * S.P.M y b)).re := by
    funext x y a b
    exact S.correlation_toCommutingOperatorStrategy x y a b
  refine ⟨d, hq, S, hS, hcorr ▸ ⟨S.toCommutingOperatorStrategy, rfl⟩, fun hqa => ?_,
    fun x a b hab => by rw [ProjectiveMeasurement.consistency S.P S.τ x hab]; simp⟩
  have hle := payoff_le_quantumValue_of_mem_Cqa d.game hqa
  have hpay : d.game.payoff (fun x y a b => (S.τ (S.P.M x a * S.P.M y b)).re) = 1 := by
    rw [← hcorr, ← CommutingOperatorStrategy.value_eq_payoff]
    exact (S.value_toCommutingOperatorStrategy).trans hS
  linarith

end NonmatricialTrace.Tracial

end
