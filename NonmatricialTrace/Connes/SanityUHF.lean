/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module

public import Mathlib
public import NonmatricialTrace.Connes.Embed
public import NonmatricialTrace.Connes.Sanity3

@[expose] public section

/-!
# Elementary positive controls for the UHF embeddings

The matrix embeddings into `UHF0` are checked to be injective, their identity matrices are checked
to represent the identity operator, and the vector state on their images is checked to be the
normalised matrix trace. The latter is defined locally so that the controls do not expose the
challenge module's normalised-trace definition.
-/

namespace NonmatricialTrace.Connes

/-- The normalised trace `Tr(a) / d` of a `d × d` complex matrix. -/
noncomputable def normalizedMatrixTrace {d : ℕ} (a : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  (d : ℂ)⁻¹ * a.trace

/-- Evaluation at level `n` is a left inverse of the level-`n` matrix embedding. -/
theorem emb_injective (n : ℕ) : Function.Injective (emb n) := by
  intro a b h
  have h' := congrArg (fun x : UHF0 => x.1 n) h
  simpa only [emb_apply, embSeq_self] using h'

/-- The identity matrix embedded at any level represents the identity operator on `HR`. -/
theorem rep_emb_one (n : ℕ) : rep (emb n 1) = 1 := by
  rw [← map_one rep]
  apply rep_eq_of_eventually_eq (N := n)
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp [emb_apply, embSeq_self]
  | succ m hm ih =>
      rw [emb_apply, embSeq_succ n 1 hm, ← emb_apply, ih]
      simpa using step_one m

/-- The vector state restricts to the normalised matrix trace on every embedded matrix algebra. -/
theorem τR_rep_emb (n : ℕ) (a : Mat n) :
    τR (rep (emb n a)) = normalizedMatrixTrace a := by
  rw [τR_rep, tr_emb]
  rfl

end NonmatricialTrace.Connes
