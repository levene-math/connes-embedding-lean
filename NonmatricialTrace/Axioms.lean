/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module
public import MIPRE.Foundations.GuardSorryFree
public import NonmatricialTrace.Bridge
public import NonmatricialTrace.Main
public import NonmatricialTrace.MatricialMoments
public import NonmatricialTrace.Solution

/-!
# Sorry guards for the NonmatricialTrace chain

`#guard_sorry_free` fails the build if any named declaration depends on `sorryAx`.
The names are the declarations behind the blueprint nodes in `blueprint/src/content/`, with the
node label in a comment.
-/

-- blueprint `lem:tracial-cone-value-eq-comm`
#guard_sorry_free NonmatricialTrace.Tracial.CommutingStrategy.isTracialConeState_stateOf,
  NonmatricialTrace.Tracial.Tsirelson.re_syncGamePoly_le_commValue,
  NonmatricialTrace.Tracial.Tsirelson.commValue_le_tracialConeValue,
  NonmatricialTrace.Tracial.Tsirelson.tracialConeValue_eq_commValue,
  NonmatricialTrace.Tracial.Tsirelson.tracialConeValue_lt_of_certificate,
  NonmatricialTrace.Tracial.Tsirelson.exists_tracialCertificate_of_lt

-- blueprint `thm:separation-tracial`
#guard_sorry_free NonmatricialTrace.Tracial.Tsirelson.checkTracialUpper_sound,
  NonmatricialTrace.Tracial.Tsirelson.checkTracialUpper_complete,
  NonmatricialTrace.Tracial.Tsirelson.checkTracialUpper_iff,
  NonmatricialTrace.Tracial.Tsirelson.Coded.primrecRel_checkTracialUpper,
  NonmatricialTrace.Tracial.tracialUpperRE

-- blueprint `thm:separation-tracial`
#guard_sorry_free NonmatricialTrace.Tracial.commValue_le_one_game,
  NonmatricialTrace.Tracial.exists_quantumValue_le_half_commValue_eq_one_of,
  NonmatricialTrace.Tracial.separation_tracial

-- blueprint `cor:sync-witness`
#guard_sorry_free NonmatricialTrace.Tracial.Tsirelson.isCompact_tracialStateSpace,
  NonmatricialTrace.Tracial.Tsirelson.exists_tracialConeState_value_eq,
  NonmatricialTrace.Tracial.exists_commutingStrategy_value_eq_commValue,
  NonmatricialTrace.Tracial.separation_tracial_attained

-- blueprint `cor:sync-witness`
#guard_sorry_free NonmatricialTrace.Tracial.exists_sync_tracial_witness

-- blueprint `def:universal-pvm`, `lem:universal-trace-cqc`
#guard_sorry_free NonmatricialTrace.PSSTW.TracialState.comap
#guard_sorry_free NonmatricialTrace.PSSTW.UniversalPVM.exists_pullback_trace
#guard_sorry_free NonmatricialTrace.PSSTW.UniversalPVM.correlation_mem_Cqc

-- blueprint `thm:pvm-deformation`, `thm:approx-matricial-cqa`
#guard_sorry_free NonmatricialTrace.KPS.pvm_deformation_kps
#guard_sorry_free NonmatricialTrace.KPS.correlation_mem_Cqa_of_approxMatricial

-- positive self-test, bridge, master statement
#guard_sorry_free NonmatricialTrace.matricialMomentsAt_of_hom
#guard_sorry_free NonmatricialTrace.approxMatricial_of_matricialMomentsAt
#guard_sorry_free NonmatricialTrace.exists_not_matricialMoments

-- Main theorem, including the transport in `Solution.lean`
#guard_sorry_free NonmatricialTrace.Challenge.exists_nonmatricial_tracial_state
#guard_sorry_free NonmatricialTrace.Challenge.not_all_matricial
