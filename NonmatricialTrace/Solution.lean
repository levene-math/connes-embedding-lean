/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module
public import Mathlib
public import NonmatricialTrace.MatricialMoments

@[expose] public section

/-!
# NonmatricialTrace: the Solution

The same declarations as `NonmatricialTrace/Challenge.lean`, proved.  Every definition of the Challenge is
repeated here verbatim, so that this file declares them itself and imports no file that does.
The two files must therefore not be imported together.  The theorem is proved by transport from the library:
`not_all_matricial` from `NonmatricialTrace.exists_not_matricialMoments`, through its existential form
`exists_nonmatricial_tracial_state`, taking `B = PVMAlgebra n k`,
the tracial state that fails `MatricialMomentsAt`, and the `n * k` generators `PVMAlgebra.e`, indexed by
`finProdFinEquiv`.
The transport is the section marked "Transport".
-/

namespace NonmatricialTrace.Challenge

open scoped ComplexOrder
open Filter Topology

/-- The normalised trace `tr_d (m) = Tr (m) / d` of a `d × d` complex matrix. -/
noncomputable def ntr {d : ℕ} (m : Matrix (Fin d) (Fin d) ℂ) : ℂ := (d : ℂ)⁻¹ * m.trace

/-- A letter of a word in `m` generators: a generator `j` and a flag, `true` meaning the
adjoint. -/
abbrev Letter (m : ℕ) := Fin m × Bool

/-- Evaluate a word at a family `y` of ring elements, reading `true` letters as adjoints. -/
def wordEval {R : Type*} [Semiring R] [Star R] {m : ℕ} (y : Fin m → R) :
    List (Letter m) → R
  | [] => 1
  | l :: w => (if l.2 then star (y l.1) else y l.1) * wordEval y w

/-- A tracial state on a unital C*-algebra: a linear functional that is positive on `m* m`,
unital and tracial. -/
structure TracialState (B : Type*) [CStarAlgebra B] where
  τ : B →ₗ[ℂ] ℂ
  nonneg : ∀ m : B, 0 ≤ τ (star m * m)
  map_one : τ 1 = 1
  map_mul_comm : ∀ m n : B, τ (m * n) = τ (n * m)

/-- The functional `τ` with generators `e` is matricial in moment form. -/
def IsMatricial {B : Type*} [CStarAlgebra B] {m : ℕ} (τ : B →ₗ[ℂ] ℂ) (e : Fin m → B) : Prop :=
  ∃ (ω : Ultrafilter ℕ) (d : ℕ → ℕ) (y : ∀ i, Fin m → Matrix (Fin (d i)) (Fin (d i)) ℂ),
    (∀ i, 0 < d i) ∧ ∀ w : List (Letter m),
      Tendsto (fun i => ntr (wordEval (y i) w)) (ω : Filter ℕ) (𝓝 (τ (wordEval e w)))

/-! ## Transport to the library -/

section Transport

/-- Relabel a letter of `Fin (n * k)` as a letter of `Letter n k`. -/
def relabel (n k : ℕ) (l : Letter (n * k)) : NonmatricialTrace.Letter n k :=
  ((finProdFinEquiv.symm l.1).1, (finProdFinEquiv.symm l.1).2, l.2)

theorem wordEval_eq {R : Type*} [Semiring R] [Star R] {n k : ℕ} (f : Fin (n * k) → R)
    (w : List (Letter (n * k))) :
    wordEval f w = NonmatricialTrace.wordEval (fun x a => f (finProdFinEquiv (x, a))) (w.map (relabel n k)) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    simp only [wordEval, NonmatricialTrace.wordEval, List.map_cons, relabel, ih, Prod.mk.eta,
      Equiv.apply_symm_apply]

theorem ntr_eq {d : ℕ} (m : Matrix (Fin d) (Fin d) ℂ) : ntr m = NonmatricialTrace.KPS.ntrFin m := rfl

end Transport

/-- The existential form: there are a unital C*-algebra `B`, a tracial state on `B` and finitely many
elements of `B` whose moments are not matricial. -/
theorem exists_nonmatricial_tracial_state :
    ∃ (m : ℕ) (B : Type) (_ : CStarAlgebra B) (τ : TracialState B) (e : Fin m → B),
      ¬ IsMatricial τ.τ e := by
  obtain ⟨n, k, hn⟩ := NonmatricialTrace.exists_not_matricialMoments
  unfold NonmatricialTrace.MatricialMoments at hn
  push Not at hn
  obtain ⟨σ, hσ⟩ := hn
  refine ⟨n * k, UnivCStar.PVMAlgebra n k, inferInstance,
    ⟨σ.toLinearMap, σ.nonneg', σ.map_one', σ.map_mul_comm'⟩,
    fun i => UnivCStar.PVMAlgebra.e n k (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2, ?_⟩
  rintro ⟨ω, d, y, hd, h⟩
  refine hσ ⟨ω, d, fun i x a => y i (finProdFinEquiv (x, a)), hd, fun w => ?_⟩
  have hid : (relabel n k) ∘ (fun l : NonmatricialTrace.Letter n k => (finProdFinEquiv (l.1, l.2.1), l.2.2))
      = id := funext fun l => by simp [relabel]
  have := h (w.map fun l => (finProdFinEquiv (l.1, l.2.1), l.2.2))
  simp only [ntr_eq, wordEval_eq, List.map_map, hid, List.map_id] at this
  simpa using this

/-- **Main theorem.**  Not every tracial state on a unital C*-algebra has matricial moments. -/
theorem not_all_matricial :
    ¬ ∀ (B : Type) [CStarAlgebra B] (τ : TracialState B) (m : ℕ) (e : Fin m → B),
      IsMatricial τ.τ e := by
  intro hall
  obtain ⟨m, B, _, τ, e, h⟩ := exists_nonmatricial_tracial_state
  exact h (hall B τ m e)

end NonmatricialTrace.Challenge
