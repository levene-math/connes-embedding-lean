/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import NonmatricialTrace.Solution
public import NonmatricialTrace.SanityChallenge

@[expose] public section

/-!
# Positive boundary self-tests

The main theorem asserts that some moments are not matricial.  It is useful to check that the
public predicate is also inhabited in elementary noncommutative examples.  This file uses the
declarations of `NonmatricialTrace.Challenge`, as repeated in `Solution`.
-/

namespace NonmatricialTrace.SelfTest

open scoped ComplexOrder Matrix.Norms.L2Operator
open Filter Topology

/-- The dimension-normalized trace on a matrix algebra, packaged using the public Challenge
`TracialState` structure.  The underlying construction and its state proofs come from MIPRE. -/
noncomputable def matrixTracialState {d : ℕ} (hd : 0 < d) :
    Challenge.TracialState (Matrix (Fin d) (Fin d) ℂ) :=
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  { τ := (MIPRE.normalizedTrace (Fin d)).toLinearMap
    nonneg := (MIPRE.normalizedTrace (Fin d)).nonneg'
    map_one := (MIPRE.normalizedTrace (Fin d)).map_one'
    map_mul_comm := (MIPRE.normalizedTrace (Fin d)).map_mul_comm' }

/-- `matrixTracialState` is the normalised trace defined in the public Challenge. -/
@[simp] theorem matrixTracialState_apply {d : ℕ} (hd : 0 < d)
    (a : Matrix (Fin d) (Fin d) ℂ) :
    (matrixTracialState hd).τ a = Challenge.ntr a := by
  simp [matrixTracialState, Challenge.ntr, MIPRE.normalizedTrace_apply]

/-- **Positive self-test at the public boundary.**  Every finite family of matrices, in any
positive dimension, has matricial moments under the normalised trace.  The witness uses the same
matrices at every index, so all word limits are constant. -/
theorem normalizedTrace_isMatricial {m d : ℕ} (hd : 0 < d)
    (e : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    Challenge.IsMatricial (matrixTracialState hd).τ e := by
  refine ⟨pure 0, fun _ => d, fun _ => e, fun _ => hd, fun w => ?_⟩
  change Tendsto (fun _i : ℕ => Challenge.ntr (Challenge.wordEval e w))
    (pure 0) (𝓝 ((matrixTracialState hd).τ (Challenge.wordEval e w)))
  rw [matrixTracialState_apply]
  exact tendsto_const_nhds

end NonmatricialTrace.SelfTest
