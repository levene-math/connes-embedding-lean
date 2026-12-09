/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Modifications copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick, Rupert Levene

This file is a modification of `MIPRE/Foundations/Tsirelson/Separation.lean` of MIPRE
(https://github.com/vidick/MIPRE-formalization, commit 5926bdff5db621f44682a101007ef2fe3ae8d970,
Apache 2.0). Changes: `exists_quantumValue_le_half_commValue_eq_one_of` is adapted from
`exists_quantumValue_le_half_commutingOperatorValue_eq_one`, from the commuting-operator value of a
bipartite game to the tracial value of a synchronous game. `commValue_le_one_game` is new.
-/
module
public import Mathlib.Computability.PartrecCode
public import NonmatricialTrace.Tracial.CodedSemantics
public import MIPRE.Tactics

@[expose] public section

/-!
# The Kleene fixed-point separation for the synchronous tracial value

Let `g` be a computable map from machines to described games with
synchronous value `1` when the machine halts and quantum value at most `1/2` when it does not.
The predicate `c ↦ commValue (g c).syncGame < 1` is r.e. by
`NonmatricialTrace.Tracial.tracialUpperRE`, so
Kleene's recursion theorem gives a code `e` that halts exactly when that predicate holds. If `e`
halted, the synchronous value of `g e` would be `1`, and so would its tracial value, a
contradiction. So `e` does not halt, whence `val*(g e) ≤ 1/2` and `commValue (g e).syncGame = 1`.

This is the one-family counterpart of `exists_quantumValue_le_half_commutingOperatorValue_eq_one`
in `MIPRE.Foundations.Tsirelson.Separation`. The value `1` is a supremum over tracial
strategies. Attainment is `NonmatricialTrace.Tracial.exists_commutingStrategy_value_eq_commValue`.

## Main declarations

* `NonmatricialTrace.Tracial.exists_quantumValue_le_half_commValue_eq_one_of`.
-/

namespace NonmatricialTrace.Tracial

open MIPRE MIPRE.Tsirelson

open HaltingGameValue (GameData HaltsOnEmptyInput)
open Nat.Partrec (Code)

/-- **The tracial value is at most `1`.** -/
theorem commValue_le_one_game (d : GameData) : commValue d.syncGame ≤ 1 :=
  (commValue_le_commutingOperatorValue d.syncGame).trans (commutingOperatorValue_le_one _)

/-- **The fixed-point game for the synchronous tracial value**: given a halting reduction with
synchronous value `1` on halting machines and quantum value at most `1/2` on the others, and
the upper semidecider `tracialUpperRE`, some described game has quantum value at most `1/2` and
tracial (synchronous commuting) value `1`. -/
theorem exists_quantumValue_le_half_commValue_eq_one_of
    (g : Code → GameData) (hg : Computable g)
    (hhalt : ∀ c, HaltsOnEmptyInput c → HaltingGameValue.gameValue (g c).toGame = 1)
    (hnot : ∀ c, ¬ HaltsOnEmptyInput c → quantumValue (g c).game ≤ 1 / 2)
    (hU : TracialUpperRE) :
    ∃ d : GameData, quantumValue d.game ≤ 1 / 2 ∧ commValue d.syncGame = 1 := by
  have hP : REPred fun c : Code =>
      commValue (g c).syncGame < ((1 : ℕ) : ℝ) / (1 : ℕ) :=
    Partrec.comp hU (hg.pair (Computable.const ((1, 1) : ℕ × ℕ)))
  have hf : Partrec₂ fun (c : Code) (_ : ℕ) =>
      (Part.assert (commValue (g c).syncGame < ((1 : ℕ) : ℝ) / (1 : ℕ))
        fun _ => Part.some ()).map fun _ => (0 : ℕ) :=
    Partrec.map (hP.comp Computable.fst) (Computable.const (0 : ℕ)).to₂
  obtain ⟨e, he⟩ := Nat.Partrec.Code.fixed_point₂ hf
  have hdom : HaltsOnEmptyInput e ↔ commValue (g e).syncGame < 1 := by
    show (e.eval 0).Dom ↔ _
    rw [he]
    simp only [Part.map_Dom]
    show (∃ _ : _ < _, (Part.some ()).Dom) ↔ _
    simp
  have hne : ¬ HaltsOnEmptyInput e := by
    intro h
    have h1 := hhalt e h
    rw [HaltingGameValue.GameData.gameValue_eq_syncValue] at h1
    have h2 := hdom.1 h
    have := syncValue_le_commValue (g e).syncGame
    linarith
  exact ⟨g e, hnot e hne,
    le_antisymm (commValue_le_one_game _) (not_lt.1 fun h => hne (hdom.2 h))⟩

end NonmatricialTrace.Tracial

end
