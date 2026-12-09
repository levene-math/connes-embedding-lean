/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Modifications copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick, Rupert Levene

This file is a modification of `MIPRE/Foundations/Tsirelson/Certificate.lean` of MIPRE
(https://github.com/vidick/MIPRE-formalization, commit 5926bdff5db621f44682a101007ef2fe3ae8d970,
Apache 2.0). Changes: `wordCommutatorPoly` and its lemmas `wordCommutatorPoly_nil`, `_cons`,
`_append` and `_map_mul` are adapted from `idealPoly` and its lemmas. The expansion of commutators
into word commutators is new.
-/
module

public import MIPRE.Foundations.Tsirelson.Certificate

@[expose] public section

/-!
# Commutators expanded into words

A scalar-linear commutator certificate cannot round only its outer coefficient
while retaining arbitrary polynomial factors: those factors need not have
Gaussian-integer coefficients. Bilinearity gives the exact replacement by
commutators of words, which can be coded directly after rounding just the outer
coefficients.
-/

noncomputable section

namespace NonmatricialTrace.Tracial

open MIPRE MIPRE.Tsirelson

namespace Tsirelson

open NCPoly

variable {G : Type*}

/-- A finite scalar combination of commutators of words. -/
def wordCommutatorPoly (γ : List (ℂ × FreeMonoid G × FreeMonoid G)) : NCPoly G :=
  (γ.map fun t => t.1 • (single t.2.1 1 * single t.2.2 1 -
    single t.2.2 1 * single t.2.1 1)).sum

@[simp] theorem wordCommutatorPoly_nil :
    wordCommutatorPoly ([] : List (ℂ × FreeMonoid G × FreeMonoid G)) = 0 := rfl

@[simp] theorem wordCommutatorPoly_cons (t : ℂ × FreeMonoid G × FreeMonoid G)
    (γ : List (ℂ × FreeMonoid G × FreeMonoid G)) :
    wordCommutatorPoly (t :: γ) =
      t.1 • (single t.2.1 1 * single t.2.2 1 -
        single t.2.2 1 * single t.2.1 1) + wordCommutatorPoly γ := by
  simp [wordCommutatorPoly]

@[simp] theorem wordCommutatorPoly_append (γ γ' : List (ℂ × FreeMonoid G × FreeMonoid G)) :
    wordCommutatorPoly (γ ++ γ') = wordCommutatorPoly γ + wordCommutatorPoly γ' := by
  simp [wordCommutatorPoly]

/-- Scaling the outer coefficients of a word-commutator expression. -/
theorem wordCommutatorPoly_map_mul (c : ℂ) (γ : List (ℂ × FreeMonoid G × FreeMonoid G)) :
    wordCommutatorPoly (γ.map fun t => (c * t.1, t.2)) = c • wordCommutatorPoly γ := by
  induction γ with
  | nil => simp
  | cons t γ ih => simp [ih, smul_add, mul_smul]

/-- Every commutator of two noncommutative polynomials is a finite sum of
commutators of monomials with unit coefficients. -/
theorem exists_wordCommutatorPoly (u v : NCPoly G) :
    ∃ γ : List (ℂ × FreeMonoid G × FreeMonoid G),
      wordCommutatorPoly γ = u * v - v * u := by
  induction u using NCPoly.induction_linear with
  | zero => exact ⟨[], by simp⟩
  | add u₁ u₂ h₁ h₂ =>
    obtain ⟨γ₁, e₁⟩ := h₁
    obtain ⟨γ₂, e₂⟩ := h₂
    exact ⟨γ₁ ++ γ₂, by rw [wordCommutatorPoly_append, e₁, e₂, add_mul, mul_add]; abel⟩
  | single w c =>
    induction v using NCPoly.induction_linear with
    | zero => exact ⟨[], by simp⟩
    | add v₁ v₂ h₁ h₂ =>
      obtain ⟨γ₁, e₁⟩ := h₁
      obtain ⟨γ₂, e₂⟩ := h₂
      exact ⟨γ₁ ++ γ₂, by
        rw [wordCommutatorPoly_append, e₁, e₂, mul_add, add_mul]
        abel⟩
    | single w' c' =>
      refine ⟨[(c * c', w, w')], ?_⟩
      simp [single_mul_single, smul_sub, mul_comm]

/-- An arbitrary scalar multiple of a commutator has an exact word expansion. -/
theorem exists_wordCommutatorPoly_smul (c : ℂ) (u v : NCPoly G) :
    ∃ γ : List (ℂ × FreeMonoid G × FreeMonoid G),
      wordCommutatorPoly γ = c • (u * v - v * u) := by
  obtain ⟨γ, hγ⟩ := exists_wordCommutatorPoly u v
  refine ⟨γ.map fun t => (c * t.1, t.2), ?_⟩
  rw [wordCommutatorPoly_map_mul, hγ]

end Tsirelson

end NonmatricialTrace.Tracial

end
