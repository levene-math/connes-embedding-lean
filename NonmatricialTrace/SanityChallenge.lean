/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import NonmatricialTrace.Solution

@[expose] public section

/-!
# Sanity checks for the Challenge predicate `IsMatricial`

`Challenge.IsMatricial τ e` is stated for an arbitrary linear functional `τ`, with no tracial,
unital or positivity hypothesis.  This file checks that the predicate nevertheless forces these
properties, that it does not depend on the choice of ultrafilter, and that it agrees with the
internal predicate `MatricialMomentsAt` used by `Solution`.  Declarations of the Challenge are
used as repeated in `Solution`.
-/

namespace NonmatricialTrace.SanityChallenge

open scoped ComplexOrder Matrix.Norms.L2Operator
open Filter Topology

/-! ## Matrix facts -/

theorem ntr_one {d : ℕ} (hd : 0 < d) :
    Challenge.ntr (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  simp [Challenge.ntr, Matrix.trace_one, this]

theorem ntr_mul_comm {d : ℕ} (a b : Matrix (Fin d) (Fin d) ℂ) :
    Challenge.ntr (a * b) = Challenge.ntr (b * a) := by
  simp [Challenge.ntr, Matrix.trace_mul_comm a b]

theorem ntr_star_mul_self_nonneg {d : ℕ} (a : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ Challenge.ntr (star a * a) := by
  unfold Challenge.ntr
  have h1 : (0 : ℂ) ≤ (d : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.2 (by positivity)
  have h2 : (0 : ℂ) ≤ (star a * a).trace := by
    rw [Matrix.star_eq_conjTranspose]
    exact (Matrix.posSemidef_conjTranspose_mul_self a).trace_nonneg
  exact mul_nonneg h1 h2

/-- (F) The normalised trace is faithful on `m* m`. -/
theorem eq_zero_of_ntr_star_mul_self_eq_zero {d : ℕ} (hd : 0 < d)
    (a : Matrix (Fin d) (Fin d) ℂ) (h : Challenge.ntr (star a * a) = 0) : a = 0 := by
  have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have h' : (star a * a).trace = 0 := by
    unfold Challenge.ntr at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (inv_eq_zero.1 h) this
    · exact h
  rw [Matrix.star_eq_conjTranspose] at h'
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h'

/-- (F) The Challenge normalised trace is the one used in the library. -/
theorem ntr_eq_ntrFin {d : ℕ} (a : Matrix (Fin d) (Fin d) ℂ) :
    Challenge.ntr a = NonmatricialTrace.KPS.ntrFin a := rfl

/-- (F) The Challenge normalised trace is the MIPRE normalised trace. -/
theorem ntr_eq_normalizedTrace {d : ℕ} [Nonempty (Fin d)] (a : Matrix (Fin d) (Fin d) ℂ) :
    Challenge.ntr a = MIPRE.normalizedTrace (Fin d) a := by
  simp [Challenge.ntr, MIPRE.normalizedTrace_apply]

theorem wordEval_append {R : Type*} [Semiring R] [Star R] {m : ℕ} (y : Fin m → R)
    (u v : List (Challenge.Letter m)) :
    Challenge.wordEval y (u ++ v) = Challenge.wordEval y u * Challenge.wordEval y v := by
  induction u with
  | nil => simp [Challenge.wordEval]
  | cons l u ih => simp [Challenge.wordEval, ih, mul_assoc]

/-! ## (B) Unitality, tracial property and positivity are forced -/

/-- (B) A matricial functional is unital (empty word). -/
theorem isMatricial_map_one {B : Type*} [CStarAlgebra B] {m : ℕ} {τ : B →ₗ[ℂ] ℂ}
    {e : Fin m → B} (h : Challenge.IsMatricial τ e) : τ 1 = 1 := by
  obtain ⟨ω, d, y, hd, hw⟩ := h
  have h0 := hw []
  have h1 : (fun i => Challenge.ntr (Challenge.wordEval (y i) [])) = fun _ => 1 :=
    funext fun i => ntr_one (hd i)
  rw [h1] at h0
  have : τ (Challenge.wordEval e []) = τ 1 := rfl
  rw [this] at h0
  exact (tendsto_nhds_unique tendsto_const_nhds h0).symm

/-- (A, general form) A matricial functional is tracial on words: cyclic rotation of a word does
not change the moment. -/
theorem isMatricial_comm {B : Type*} [CStarAlgebra B] {m : ℕ} {τ : B →ₗ[ℂ] ℂ}
    {e : Fin m → B} (h : Challenge.IsMatricial τ e) (u v : List (Challenge.Letter m)) :
    τ (Challenge.wordEval e (u ++ v)) = τ (Challenge.wordEval e (v ++ u)) := by
  obtain ⟨ω, d, y, hd, hw⟩ := h
  have h1 := hw (u ++ v)
  have h2 := hw (v ++ u)
  have : (fun i => Challenge.ntr (Challenge.wordEval (y i) (u ++ v))) =
      fun i => Challenge.ntr (Challenge.wordEval (y i) (v ++ u)) :=
    funext fun i => by simp only [wordEval_append, ntr_mul_comm]
  rw [this] at h1
  exact tendsto_nhds_unique h1 h2

/-- (B, general form) A matricial functional is nonnegative on `(e j)* (e j)`. -/
theorem isMatricial_nonneg_letter {B : Type*} [CStarAlgebra B] {m : ℕ} {τ : B →ₗ[ℂ] ℂ}
    {e : Fin m → B} (h : Challenge.IsMatricial τ e) (j : Fin m) :
    0 ≤ τ (star (e j) * e j) := by
  obtain ⟨ω, d, y, hd, hw⟩ := h
  have h1 := hw [(j, true), (j, false)]
  have h2 : Challenge.wordEval e [(j, true), (j, false)] = star (e j) * e j := by
    simp [Challenge.wordEval]
  rw [h2] at h1
  refine ge_of_tendsto' h1 fun i => ?_
  have h3 : Challenge.wordEval (y i) [(j, true), (j, false)] = star (y i j) * y i j := by
    simp [Challenge.wordEval]
  rw [h3]
  exact ntr_star_mul_self_nonneg _

/-! ## (A) A non-tracial functional is not matricial -/

/-- The matrix unit `E₁₂`. -/
def E12 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- The matrix unit `E₂₁`. -/
def E21 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- The corner functional `a ↦ a₀₀`: linear, unital and positive, but not tracial. -/
def corner : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ where
  toFun a := a 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem corner_apply (a : Matrix (Fin 2) (Fin 2) ℂ) : corner a = a 0 0 := rfl

/-- (A) Negative control for traciality: `τ (E₁₂ E₂₁) = 1` but `τ (E₂₁ E₁₂) = 0`, whereas every
matrix model has `tr (y₀ y₁) = tr (y₁ y₀)`. -/
theorem not_isMatricial_corner : ¬ Challenge.IsMatricial corner ![E12, E21] := by
  intro h
  have := isMatricial_comm h [((0 : Fin 2), false)] [((1 : Fin 2), false)]
  simp [Challenge.wordEval, E12, E21] at this

/-! ## (B) Positivity negative control -/

/-- The functional `(a, b) ↦ 2a - b` on `ℂ × ℂ`. -/
def twoMinus : (ℂ × ℂ) →ₗ[ℂ] ℂ :=
  (2 : ℂ) • LinearMap.fst ℂ ℂ ℂ - LinearMap.snd ℂ ℂ ℂ

/-- (B) Positivity negative control: `τ (e* e) = -1` for `e = (0, 1)`. -/
theorem not_isMatricial_twoMinus :
    ¬ Challenge.IsMatricial twoMinus (fun _ : Fin 1 => ((0 : ℂ), (1 : ℂ))) := by
  intro h
  have := isMatricial_nonneg_letter h 0
  simp [twoMinus] at this
  rw [Complex.le_def] at this
  norm_num at this

/-! ## (C) Independence of the ultrafilter -/

/-- (C) The ultrafilter in `IsMatricial` may be taken free (below the cofinite filter).  A
principal ultrafilter at `i₀` forces `tr (w (y i₀)) = τ (w (e))` exactly, so the constant
sequence `y i₀` is a witness along any ultrafilter. -/
theorem isMatricial_iff_free {B : Type*} [CStarAlgebra B] {m : ℕ} (τ : B →ₗ[ℂ] ℂ)
    (e : Fin m → B) :
    Challenge.IsMatricial τ e ↔
      ∃ (ω : Ultrafilter ℕ) (d : ℕ → ℕ)
        (y : ∀ i, Fin m → Matrix (Fin (d i)) (Fin (d i)) ℂ),
        (ω : Filter ℕ) ≤ cofinite ∧ (∀ i, 0 < d i) ∧ ∀ w : List (Challenge.Letter m),
          Tendsto (fun i => Challenge.ntr (Challenge.wordEval (y i) w)) (ω : Filter ℕ)
            (𝓝 (τ (Challenge.wordEval e w))) := by
  constructor
  · rintro ⟨ω, d, y, hd, hw⟩
    rcases ω.le_cofinite_or_eq_pure with hf | ⟨a, rfl⟩
    · exact ⟨ω, d, y, hf, hd, hw⟩
    · refine ⟨Ultrafilter.of (cofinite : Filter ℕ), fun _ => d a, fun _ => y a,
        Ultrafilter.of_le _, fun _ => hd a, fun w => ?_⟩
      have h1 := hw w
      rw [Ultrafilter.coe_pure] at h1
      have h2 : Challenge.ntr (Challenge.wordEval (y a) w) = τ (Challenge.wordEval e w) :=
        tendsto_nhds_unique
          (tendsto_pure_left.2 fun s hs => mem_of_mem_nhds hs :
            Tendsto (fun i => Challenge.ntr (Challenge.wordEval (y i) w)) (pure a)
              (𝓝 (Challenge.ntr (Challenge.wordEval (y a) w)))) h1
      show Tendsto (fun _ : ℕ => Challenge.ntr (Challenge.wordEval (y a) w)) _ _
      rw [h2]
      exact tendsto_const_nhds
  · rintro ⟨ω, d, y, -, hd, hw⟩
    exact ⟨ω, d, y, hd, hw⟩

/-! ## (D) The dimension condition is redundant for unital functionals -/

/-- `IsMatricial` without the condition `∀ i, 0 < d i`. -/
def IsMatricialAnyDim {B : Type*} [CStarAlgebra B] {m : ℕ} (τ : B →ₗ[ℂ] ℂ) (e : Fin m → B) :
    Prop :=
  ∃ (ω : Ultrafilter ℕ) (d : ℕ → ℕ) (y : ∀ i, Fin m → Matrix (Fin (d i)) (Fin (d i)) ℂ),
    ∀ w : List (Challenge.Letter m),
      Tendsto (fun i => Challenge.ntr (Challenge.wordEval (y i) w)) (ω : Filter ℕ)
        (𝓝 (τ (Challenge.wordEval e w)))

/-- (D) For `τ 1 = 1`, dropping `∀ i, 0 < d i` gives an equivalent notion. -/
theorem isMatricialAnyDim_iff {B : Type*} [CStarAlgebra B] {m : ℕ} (τ : B →ₗ[ℂ] ℂ)
    (e : Fin m → B) (h1 : τ 1 = 1) :
    IsMatricialAnyDim τ e ↔ Challenge.IsMatricial τ e := by
  constructor
  · rintro ⟨ω, d, y, hw⟩
    have hev : ∀ᶠ i in (ω : Filter ℕ), 0 < d i := by
      by_contra hne
      have hz : ∀ᶠ i in (ω : Filter ℕ), ¬ 0 < d i := Ultrafilter.eventually_not.2 hne
      have h0 := hw []
      have hq : τ (Challenge.wordEval e []) = 1 := h1
      rw [hq] at h0
      have h00 : Tendsto (fun i => Challenge.ntr (Challenge.wordEval (y i) []))
          (ω : Filter ℕ) (𝓝 0) :=
        (tendsto_const_nhds (x := (0 : ℂ))).congr' (hz.mono fun i hi => by
          have hdi : d i = 0 := Nat.eq_zero_of_not_pos hi
          show (0 : ℂ) = Challenge.ntr (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ)
          simp [Challenge.ntr, hdi])
      exact zero_ne_one (tendsto_nhds_unique h00 h0)
    let S : ∀ i, Σ n : ℕ, (Fin m → Matrix (Fin n) (Fin n) ℂ) := fun i =>
      if h : 0 < d i then ⟨d i, y i⟩ else ⟨1, fun _ => 0⟩
    refine ⟨ω, fun i => (S i).1, fun i => (S i).2, fun i => ?_, fun w => ?_⟩
    · by_cases h : 0 < d i
      · simp [S, h]
      · simp [S, h]
    · refine (hw w).congr' (hev.mono fun i hi => ?_)
      have hS : S i = ⟨d i, y i⟩ := by simp [S, hi]
      show Challenge.ntr (Challenge.wordEval (y i) w) = Challenge.ntr (Challenge.wordEval (S i).2 w)
      rw [hS]
  · rintro ⟨ω, d, y, -, hw⟩
    exact ⟨ω, d, y, hw⟩

/-! ## (E) The Challenge predicate and `MatricialMomentsAt` agree on `PVMAlgebra` -/

/-- (E) For `PVMAlgebra n k` with the `n * k` generators indexed by `finProdFinEquiv`, the Challenge
predicate is equivalent to the internal `MatricialMomentsAt`.  `Solution` uses only the forward
direction of the contrapositive transport; this shows the transport loses nothing. -/
theorem isMatricial_iff_matricialMomentsAt {n k : ℕ}
    (σ : MIPRE.TracialState (UnivCStar.PVMAlgebra n k)) :
    Challenge.IsMatricial σ.toLinearMap
        (fun i => UnivCStar.PVMAlgebra.e n k (finProdFinEquiv.symm i).1
          (finProdFinEquiv.symm i).2) ↔
      NonmatricialTrace.MatricialMomentsAt σ := by
  constructor
  · rintro ⟨ω, d, y, hd, h⟩
    refine ⟨ω, d, fun i x a => y i (finProdFinEquiv (x, a)), hd, fun w => ?_⟩
    have hid : (Challenge.relabel n k) ∘
        (fun l : NonmatricialTrace.Letter n k => (finProdFinEquiv (l.1, l.2.1), l.2.2)) = id :=
      funext fun l => by simp [Challenge.relabel]
    have := h (w.map fun l => (finProdFinEquiv (l.1, l.2.1), l.2.2))
    simp only [Challenge.ntr_eq, Challenge.wordEval_eq, List.map_map, hid, List.map_id] at this
    simpa using this
  · rintro ⟨ω, d, y, hd, h⟩
    refine ⟨ω, d, fun i j => y i (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2, hd,
      fun w => ?_⟩
    have := h (w.map (Challenge.relabel n k))
    rw [Challenge.wordEval_eq (fun j => UnivCStar.PVMAlgebra.e n k (finProdFinEquiv.symm j).1
      (finProdFinEquiv.symm j).2) w]
    simp only [Challenge.ntr_eq, Challenge.wordEval_eq, Equiv.symm_apply_apply]
    simpa using this

end NonmatricialTrace.SanityChallenge
