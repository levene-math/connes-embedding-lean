/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module
public import NonmatricialTrace.Bridge
public import NonmatricialTrace.Main

@[expose] public section

/-!
# Matricial moments for the universal algebra

`MatricialMoments n k` says that every tracial state on `A(n,k)` has matricial moments: it is an
ultralimit of normalised traces of words in matrices, one matrix per generator `e_{xa}`.
No relations, bounds or quotient enter.
The master statement `exists_not_matricialMoments` is existential: the witness comes from a game
with `nX + 1` questions and `nA + 1` answers, so `n = nX + 1` and `k = nA + 1`.  It cannot hold
for all `n, k`, since `MatricialMoments 1 k`, `MatricialMoments n 1` and `MatricialMoments 2 2`
hold (mathematically, not formalised here).
Nothing here formalises failure of the Connes embedding property for II₁ factors.  That would
need GNS von Neumann algebras, ultraproducts of matrix algebras and II₁ factors in Lean.
-/

open MIPRE UnivCStar Filter Topology
open NonmatricialTrace.KPS NonmatricialTrace.PSSTW NonmatricialTrace.Tracial
  NonmatricialTrace.Tracial.Tsirelson
open scoped ComplexOrder MatrixOrder BigOperators
namespace NonmatricialTrace

section ClipSec
open Matrix


lemma clip_sub_abs_le (t : ℝ) :
    |min (max t 0) 1 - t| ≤ |t ^ 2 - t| := by
  by_cases ht0 : t ≤ 0
  · rw [max_eq_right ht0]
    norm_num
    rw [abs_of_nonpos ht0, abs_of_nonneg (by nlinarith [sq_nonneg t])]
    nlinarith [sq_nonneg t]
  · by_cases ht1 : 1 ≤ t
    · have ht0' : 0 ≤ t := zero_le_one.trans ht1
      rw [max_eq_left ht0', min_eq_right ht1]
      rw [abs_of_nonpos (sub_nonpos.mpr ht1),
        abs_of_nonneg (by nlinarith [mul_nonneg ht0' (sub_nonneg.mpr ht1)])]
      nlinarith [sq_nonneg (t - 1)]
    · have ht0' : 0 ≤ t := le_of_not_ge ht0
      have ht1' : t ≤ 1 := le_of_not_ge ht1
      simp [max_eq_left ht0', min_eq_left ht1']

lemma clip_sq_sub_abs_le (t : ℝ) :
    |min (max t 0) 1 * min (max t 0) 1 - min (max t 0) 1| ≤ |t ^ 2 - t| := by
  by_cases ht0 : t ≤ 0
  · simp [max_eq_right ht0]
  · by_cases ht1 : 1 ≤ t
    · have ht0' : 0 ≤ t := zero_le_one.trans ht1
      simp [max_eq_left ht0', min_eq_right ht1]
    · have ht0' : 0 ≤ t := le_of_not_ge ht0
      have ht1' : t ≤ 1 := le_of_not_ge ht1
      simp [max_eq_left ht0', min_eq_left ht1', pow_two]

theorem clip_hermitian {d : ℕ} (h : Matrix (Fin d) (Fin d) ℂ) (hh : h.IsHermitian) :
  ∃ a : Matrix (Fin d) (Fin d) ℂ, a.PosSemidef ∧ (1 - a).PosSemidef ∧
    hs2 (a - h) ≤ hs2 (h * h - h) ∧ hs2 (a * a - a) ≤ hs2 (h * h - h) := by
  classical
  let U := hh.eigenvectorUnitary
  let Φ := Unitary.conjStarAlgAut ℂ _ U
  let t : Fin d → ℝ := hh.eigenvalues
  let D : Matrix (Fin d) (Fin d) ℂ := diagonal (fun i => (t i : ℂ))
  have hhD : h = Φ D := hh.spectral_theorem
  let r : Fin d → ℝ := fun i => min (max (t i) 0) 1
  let R : Matrix (Fin d) (Fin d) ℂ := diagonal (fun i => (r i : ℂ))
  have hr0 (i : Fin d) : 0 ≤ r i := by
    exact le_min (le_max_right _ _) zero_le_one
  have hr1 (i : Fin d) : r i ≤ 1 := min_le_right _ _
  have hR0 : R.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast hr0 i
  have h1R : (1 : Matrix (Fin d) (Fin d) ℂ) - R =
      diagonal (fun i => ((1 - r i : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [R, Matrix.diagonal]
    · simp [R, Matrix.diagonal, hij]
  have h1R0 : (1 - R).PosSemidef := by
    rw [h1R, Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast sub_nonneg.mpr (hr1 i)
  refine ⟨Φ R, ?_, ?_, ?_, ?_⟩
  · have hR0' := hR0
    rw [← Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff
      (U := (U : Matrix (Fin d) (Fin d) ℂ))] at hR0'
    exact hR0'
  · have hone : 1 - Φ R = Φ (1 - R) := by rw [map_sub, map_one]
    have h1R0' := h1R0
    rw [← Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff
      (U := (U : Matrix (Fin d) (Fin d) ℂ))] at h1R0'
    rw [hone]
    exact h1R0'
  · have hsub : Φ R - h = Φ (R - D) := by rw [hhD, ← map_sub]
    have hsq : Φ D * Φ D - Φ D = Φ (D * D - D) := by rw [← map_mul, ← map_sub]
    have hsubD : R - D = diagonal (fun i => ((r i - t i : ℝ) : ℂ)) := by
      simp only [D, R, Complex.ofReal_sub, Matrix.diagonal_sub]
    have hsqD : D * D - D = diagonal (fun i => ((t i * t i - t i : ℝ) : ℂ)) := by
      simp only [D, Matrix.diagonal_mul_diagonal, Complex.ofReal_sub,
        Complex.ofReal_mul, Matrix.diagonal_sub]
    rw [hsub, hs2_conj_unitary_range_aux, hsubD, hs2_diagonal_range_aux,
      hhD, hsq, hs2_conj_unitary_range_aux, hsqD, hs2_diagonal_range_aux]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    have hi := (sq_le_sq₀ (abs_nonneg (r i - t i))
      (abs_nonneg (t i * t i - t i))).mpr (by
        simpa only [pow_two] using clip_sub_abs_le (t i))
    simpa only [sq_abs] using hi
  · have hsqa : Φ R * Φ R - Φ R = Φ (R * R - R) := by rw [← map_mul, ← map_sub]
    have hsq : Φ D * Φ D - Φ D = Φ (D * D - D) := by rw [← map_mul, ← map_sub]
    have hsqR : R * R - R = diagonal (fun i => ((r i * r i - r i : ℝ) : ℂ)) := by
      simp only [R, Matrix.diagonal_mul_diagonal, Complex.ofReal_sub,
        Complex.ofReal_mul, Matrix.diagonal_sub]
    have hsqD : D * D - D = diagonal (fun i => ((t i * t i - t i : ℝ) : ℂ)) := by
      simp only [D, Matrix.diagonal_mul_diagonal, Complex.ofReal_sub,
        Complex.ofReal_mul, Matrix.diagonal_sub]
    rw [hsqa, hs2_conj_unitary_range_aux, hsqR, hs2_diagonal_range_aux,
      hhD, hsq, hs2_conj_unitary_range_aux, hsqD, hs2_diagonal_range_aux]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    have hi := (sq_le_sq₀ (abs_nonneg (r i * r i - r i))
      (abs_nonneg (t i * t i - t i))).mpr (by
        simpa only [pow_two] using clip_sq_sub_abs_le (t i))
    simpa only [sq_abs] using hi

end ClipSec


/-- A letter of a word: a generator `(x, a)` and a flag, `true` meaning the adjoint. -/
abbrev Letter (n k : ℕ) := Fin n × Fin k × Bool

/-- Evaluate a word at a family `y` of ring elements, reading `true` letters as adjoints. -/
def wordEval {R : Type*} [Semiring R] [Star R] {n k : ℕ} (y : Fin n → Fin k → R) :
    List (Letter n k) → R
  | [] => 1
  | l :: w => (if l.2.2 then star (y l.1 l.2.1) else y l.1 l.2.1) * wordEval y w

/-- A tracial state `τ` on `A(n,k)` has matricial moments.  The condition `∀ i, 0 < d i` does not
change which `τ` qualify (the empty word forces `0 < d i` for `ω`-most `i`).  It supplies
`NeZero (d i)` for the proofs. -/
def MatricialMomentsAt {n k : ℕ} (τ : TracialState (PVMAlgebra n k)) : Prop :=
  ∃ (ω : Ultrafilter ℕ) (d : ℕ → ℕ) (y : ∀ i, Fin n → Fin k → Matrix (Fin (d i)) (Fin (d i)) ℂ),
    (∀ i, 0 < d i) ∧ ∀ w : List (Letter n k),
      Tendsto (fun i => ntrFin (wordEval (y i) w)) (ω : Filter ℕ)
        (𝓝 (τ (wordEval (PVMAlgebra.e n k) w)))

/-- Every tracial state on `A(n,k)` has matricial moments. -/
def MatricialMoments (n k : ℕ) : Prop := ∀ τ : TracialState (PVMAlgebra n k), MatricialMomentsAt τ

/-- Positive self-test: traces that factor through a matrix algebra satisfy the predicate. -/
theorem matricialMomentsAt_of_hom {n k d : ℕ} (hd : 0 < d)
    (ρ : PVMAlgebra n k →⋆ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (τ : TracialState (PVMAlgebra n k)) (hτ : ∀ a, τ a = ntrFin (ρ a)) : MatricialMomentsAt τ := by
  refine ⟨pure 0, fun _ => d, fun _ x a => ρ (PVMAlgebra.e n k x a), fun _ => hd, fun w => ?_⟩
  have key : ∀ w : List (Letter n k),
      ρ (wordEval (PVMAlgebra.e n k) w) = wordEval (fun x a => ρ (PVMAlgebra.e n k x a)) w := by
    intro w
    induction w with
    | nil => simp [wordEval]
    | cons l w ih =>
      simp only [wordEval, map_mul, ih]
      split_ifs <;> simp [map_star]
  rw [hτ, key]
  exact tendsto_const_nhds


/-- The finite algebraic expressions used to expand Hilbert--Schmidt errors. -/
inductive MomentExpr (n k : ℕ) where
  | one : MomentExpr n k
  | gen (x : Fin n) (a : Fin k) (adjoint : Bool) : MomentExpr n k
  | star (t : MomentExpr n k) : MomentExpr n k
  | add (t u : MomentExpr n k) : MomentExpr n k
  | mul (t u : MomentExpr n k) : MomentExpr n k
  | neg (t : MomentExpr n k) : MomentExpr n k
  | smul (c : ℂ) (t : MomentExpr n k) : MomentExpr n k
  | sum {m : ℕ} (f : Fin m → MomentExpr n k) : MomentExpr n k

/-- Evaluate an expression at either the matrix generators or the universal generators. -/
def exprEval {R : Type*} [Ring R] [Star R] [SMul ℂ R] {n k : ℕ}
    (y : Fin n → Fin k → R) : MomentExpr n k → R
  | .one => 1
  | .gen x a b => if b then star (y x a) else y x a
  | .star t => star (exprEval y t)
  | .add t u => exprEval y t + exprEval y u
  | .mul t u => exprEval y t * exprEval y u
  | .neg t => -exprEval y t
  | .smul c t => c • exprEval y t
  | .sum f => ∑ j, exprEval y (f j)

lemma ntrFin_smul' {d : ℕ} (c : ℂ) (m : Matrix (Fin d) (Fin d) ℂ) :
    ntrFin (c • m) = c * ntrFin m := by
  simp [ntrFin, Matrix.trace_smul, mul_assoc, mul_comm]

/-- A finite formal linear combination of words. -/
abbrev MomentPoly (n k : ℕ) := List (ℂ × List (Letter n k))

/-- Evaluate a finite formal linear combination of words. -/
def polyEval {R : Type*} [Ring R] [Star R] [SMul ℂ R] {n k : ℕ}
    (y : Fin n → Fin k → R) : MomentPoly n k → R
  | [] => 0
  | (c, w) :: p => c • wordEval y w + polyEval y p

/-- The word with adjoints taken in reverse order. -/
def polyWordStar {n k : ℕ} : List (Letter n k) → List (Letter n k)
  | [] => []
  | l :: w => polyWordStar w ++ [(l.1, l.2.1, !l.2.2)]

lemma wordEval_append {R : Type*} [Ring R] [Star R] {n k : ℕ}
    (y : Fin n → Fin k → R) (w v : List (Letter n k)) :
    wordEval y (w ++ v) = wordEval y w * wordEval y v := by
  induction w with
  | nil => simp [wordEval]
  | cons l w ih => simp only [List.cons_append, wordEval, ih, mul_assoc]

lemma wordEval_polyWordStar {R : Type*} [Ring R] [StarRing R] {n k : ℕ}
    (y : Fin n → Fin k → R) (w : List (Letter n k)) :
    wordEval y (polyWordStar w) = star (wordEval y w) := by
  induction w with
  | nil => simp [polyWordStar, wordEval]
  | cons l w ih =>
      obtain ⟨x, a, b⟩ := l
      cases b <;>
        simp [polyWordStar, wordEval_append, wordEval, ih, star_mul]

/-- The adjoint of a formal word polynomial. -/
def polyStar {n k : ℕ} : MomentPoly n k → MomentPoly n k
  | [] => []
  | (c, w) :: p => (star c, polyWordStar w) :: polyStar p

/-- The negative of a formal word polynomial. -/
def polyNeg {n k : ℕ} : MomentPoly n k → MomentPoly n k
  | [] => []
  | (c, w) :: p => (-c, w) :: polyNeg p

/-- A scalar multiple of a formal word polynomial. -/
def polySmul {n k : ℕ} (c : ℂ) : MomentPoly n k → MomentPoly n k
  | [] => []
  | (d, w) :: p => (c * d, w) :: polySmul c p

/-- Multiply every term of `q` on the left by the term `c • w`. -/
def polyMulTerm {n k : ℕ} (c : ℂ) (w : List (Letter n k)) : MomentPoly n k → MomentPoly n k
  | [] => []
  | (d, v) :: q => (c * d, w ++ v) :: polyMulTerm c w q

/-- The product of two formal word polynomials. -/
def polyMul {n k : ℕ} : MomentPoly n k → MomentPoly n k → MomentPoly n k
  | [], _ => []
  | (c, w) :: p, q => polyMulTerm c w q ++ polyMul p q

/-- Translate an expression into a formal word polynomial. -/
def exprPoly {n k : ℕ} : MomentExpr n k → MomentPoly n k
  | .one => [(1, [])]
  | .gen x a b => [(1, [(x, a, b)])]
  | .star t => polyStar (exprPoly t)
  | .add t u => exprPoly t ++ exprPoly u
  | .mul t u => polyMul (exprPoly t) (exprPoly u)
  | .neg t => polyNeg (exprPoly t)
  | .smul c t => polySmul c (exprPoly t)
  | .sum f => (List.ofFn fun j => exprPoly (f j)).flatten

lemma polyEval_append {R : Type*} [Ring R] [Star R] [SMul ℂ R] {n k : ℕ}
    (y : Fin n → Fin k → R) (p q : MomentPoly n k) :
    polyEval y (p ++ q) = polyEval y p + polyEval y q := by
  induction p with
  | nil => simp [polyEval]
  | cons cw p ih => simp [polyEval, ih, add_assoc]

section PolyEvalAlgebra
variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]

lemma polyEval_polyStar {n k : ℕ} (y : Fin n → Fin k → R) (p : MomentPoly n k) :
    polyEval y (polyStar p) = star (polyEval y p) := by
  induction p with
  | nil => simp [polyStar, polyEval]
  | cons cw p ih =>
      simp [polyStar, polyEval, ih, wordEval_polyWordStar, star_add, star_smul]

omit [StarModule ℂ R] in
lemma polyEval_polyNeg {n k : ℕ} (y : Fin n → Fin k → R) (p : MomentPoly n k) :
    polyEval y (polyNeg p) = -polyEval y p := by
  induction p with
  | nil => simp [polyNeg, polyEval]
  | cons cw p ih =>
      simp [polyNeg, polyEval, ih, neg_smul]
      abel

omit [StarModule ℂ R] in
lemma polyEval_polySmul {n k : ℕ} (y : Fin n → Fin k → R) (c : ℂ) (p : MomentPoly n k) :
    polyEval y (polySmul c p) = c • polyEval y p := by
  induction p with
  | nil => simp [polySmul, polyEval]
  | cons cw p ih => simp [polySmul, polyEval, ih, smul_add, smul_smul]

omit [StarModule ℂ R] in
lemma polyEval_mul_aux {n k : ℕ} (y : Fin n → Fin k → R) (c : ℂ)
    (w : List (Letter n k)) (q : MomentPoly n k) :
    polyEval y (polyMulTerm c w q) = (c • wordEval y w) * polyEval y q := by
  induction q with
  | nil => simp [polyMulTerm, polyEval]
  | cons dv q ih =>
      obtain ⟨d, v⟩ := dv
      simp [polyMulTerm, polyEval, ih, wordEval_append, mul_add,
        Algebra.mul_smul_comm, smul_smul]
      rw [mul_comm c d]

omit [StarModule ℂ R] in
lemma polyEval_polyMul {n k : ℕ} (y : Fin n → Fin k → R) (p q : MomentPoly n k) :
    polyEval y (polyMul p q) = polyEval y p * polyEval y q := by
  induction p with
  | nil => simp [polyMul, polyEval]
  | cons cw p ih =>
      simp [polyMul, polyEval_append, polyEval_mul_aux, polyEval, ih, add_mul]

omit [StarModule ℂ R] in
lemma polyEval_flatten {n k : ℕ} (y : Fin n → Fin k → R) (ps : List (MomentPoly n k)) :
    polyEval y ps.flatten = (ps.map (polyEval y)).sum := by
  induction ps with
  | nil => simp [polyEval]
  | cons p ps ih => simp [polyEval_append, ih]

omit [StarModule ℂ R] in
lemma polyEval_ofFn_flatten {n k m : ℕ} (y : Fin n → Fin k → R) (p : Fin m → MomentPoly n k) :
    polyEval y (List.ofFn p).flatten = ∑ j, polyEval y (p j) := by
  rw [polyEval_flatten, List.map_ofFn, List.sum_ofFn]
  rfl

end PolyEvalAlgebra

lemma polyEval_exprPoly {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
    {n k : ℕ} (y : Fin n → Fin k → R) (t : MomentExpr n k) :
    polyEval y (exprPoly t) = exprEval y t := by
  induction t with
  | one => simp [exprPoly, polyEval, exprEval, wordEval]
  | gen x a b => cases b <;> simp [exprPoly, polyEval, exprEval, wordEval, *]
  | star t ih => simp only [exprPoly, exprEval, polyEval_polyStar, ih]
  | add t u iht ihu => simp only [exprPoly, exprEval, polyEval_append, iht, ihu]
  | mul t u iht ihu => simp only [exprPoly, exprEval, polyEval_polyMul, iht, ihu]
  | neg t ih => simp only [exprPoly, exprEval, polyEval_polyNeg, ih]
  | smul c t ih => simp only [exprPoly, exprEval, polyEval_polySmul, ih]
  | sum f ih => simp only [exprPoly, exprEval, polyEval_ofFn_flatten, ih]

/-- Moment convergence extends by linearity to finite linear combinations of words. -/
lemma tendsto_polyEval {n k : ℕ} (τ : TracialState (PVMAlgebra n k)) (ω : Ultrafilter ℕ)
    (d : ℕ → ℕ) (y : ∀ i, Fin n → Fin k → Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hm : ∀ w : List (Letter n k),
      Tendsto (fun i => ntrFin (wordEval (y i) w)) (ω : Filter ℕ)
        (𝓝 (τ (wordEval (PVMAlgebra.e n k) w))))
    (p : MomentPoly n k) :
    Tendsto (fun i => ntrFin (polyEval (y i) p)) (ω : Filter ℕ)
      (𝓝 (τ (polyEval (PVMAlgebra.e n k) p))) := by
  induction p with
  | nil =>
      simp [polyEval, ntrFin]
  | cons cw p ih =>
      rcases cw with ⟨c, w⟩
      have ht := ((hm w).const_mul c).add ih
      simpa only [polyEval, ntrFin_add, ntrFin_smul', map_add, map_smul, smul_eq_mul] using ht

/-- Moment convergence extends to all finite algebraic expressions in the generators. -/
lemma tendsto_exprEval {n k : ℕ} (τ : TracialState (PVMAlgebra n k)) (ω : Ultrafilter ℕ)
    (d : ℕ → ℕ) (y : ∀ i, Fin n → Fin k → Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hm : ∀ w : List (Letter n k),
      Tendsto (fun i => ntrFin (wordEval (y i) w)) (ω : Filter ℕ)
        (𝓝 (τ (wordEval (PVMAlgebra.e n k) w))))
    (t : MomentExpr n k) :
    Tendsto (fun i => ntrFin (exprEval (y i) t)) (ω : Filter ℕ)
      (𝓝 (τ (exprEval (PVMAlgebra.e n k) t))) := by
  simpa only [polyEval_exprPoly] using tendsto_polyEval τ ω d y hm (exprPoly t)

/-- The Hermitian part, represented as a finite expression. -/
noncomputable def hermExpr {n k : ℕ} (x : Fin n) (a : Fin k) : MomentExpr n k :=
  .smul (1 / 2 : ℂ) (.add (.gen x a false) (.gen x a true))

/-- Subtraction of expressions. -/
def subExpr {n k : ℕ} (t u : MomentExpr n k) : MomentExpr n k := .add t (.neg u)
/-- The expression `t* t`, whose normalised trace is `hs2 t`. -/
def hs2Expr {n k : ℕ} (t : MomentExpr n k) : MomentExpr n k := .mul (.star t) t

lemma exprEval_hermExpr {n k : ℕ} (x : Fin n) (a : Fin k) :
    exprEval (PVMAlgebra.e n k) (hermExpr x a) = PVMAlgebra.e n k x a := by
  simp only [exprEval, hermExpr, Bool.false_eq_true, ↓reduceIte, e_star]
  rw [← two_smul ℂ (PVMAlgebra.e n k x a), smul_smul]
  norm_num

lemma tendsto_hs2_exprEval {n k : ℕ} (τ : TracialState (PVMAlgebra n k)) (ω : Ultrafilter ℕ)
    (d : ℕ → ℕ) (y : ∀ i, Fin n → Fin k → Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hm : ∀ w : List (Letter n k),
      Tendsto (fun i => ntrFin (wordEval (y i) w)) (ω : Filter ℕ)
        (𝓝 (τ (wordEval (PVMAlgebra.e n k) w))))
    (t : MomentExpr n k) :
    Tendsto (fun i => hs2 (exprEval (y i) t)) (ω : Filter ℕ)
      (𝓝 ((τ (exprEval (PVMAlgebra.e n k) (hs2Expr t))).re)) := by
  exact (Complex.continuous_re.tendsto _).comp (tendsto_exprEval τ ω d y hm (hs2Expr t))

lemma n2_star' {d : ℕ} (m : Matrix (Fin d) (Fin d) ℂ) :
    n2 (star m) = n2 m := by
  unfold n2
  rw [hs2_star]

lemma ntr_norm_mul_le' {d : ℕ} (u v : Matrix (Fin d) (Fin d) ℂ) :
    ‖ntrFin (u * v)‖ ≤ n2 (star u) * n2 v := by
  apply sq_le_of_sq_le (norm_nonneg _) (mul_nonneg (n2_nonneg _) (n2_nonneg _))
  calc
    ‖ntrFin (u * v)‖ ^ 2 ≤ hs2 (star u) * hs2 v := by
      simpa only [star_star] using ntr_cs (star u) v
    _ = (n2 (star u) * n2 v) ^ 2 := by rw [← n2_sq, ← n2_sq]; ring

lemma ntr_mul_sub_norm_le {d : ℕ}
    (u u' v v' : Matrix (Fin d) (Fin d) ℂ) :
    ‖ntrFin (u * v) - ntrFin (u' * v')‖ ≤
      n2 (u - u') * n2 v + n2 u' * n2 (v - v') := by
  have heq : u * v - u' * v' = (u - u') * v + u' * (v - v') := by
    simp only [sub_mul, mul_sub]
    abel
  rw [← ntrFin_sub, heq, ntrFin_add]
  calc
    ‖ntrFin ((u - u') * v) + ntrFin (u' * (v - v'))‖ ≤
        ‖ntrFin ((u - u') * v)‖ + ‖ntrFin (u' * (v - v'))‖ := norm_add_le _ _
    _ ≤ n2 (star (u - u')) * n2 v + n2 (star u') * n2 (v - v') :=
      add_le_add (ntr_norm_mul_le' _ _) (ntr_norm_mul_le' _ _)
    _ = n2 (u - u') * n2 v + n2 u' * n2 (v - v') := by rw [n2_star', n2_star']

/-- Bridge: a moment-form trace is approximately matricial.  Proof idea: the `hs2`
quantities are finite combinations of words, clip the real parts by `c(t) = min (max t 0) 1`
using `|c t - t| ≤ |t^2 - t|` and `|c t ^ 2 - c t| ≤ |t^2 - t|`, then Cauchy-Schwarz. -/
theorem approxMatricial_of_matricialMomentsAt {n k : ℕ} (τ : TracialState (PVMAlgebra n k))
    (h : MatricialMomentsAt τ) :
    ApproxMatricial (pvmUniversal n k) τ := by
  classical
  obtain ⟨ω, d, y, hd, hm⟩ := h
  let : ∀ i, NeZero (d i) := fun i => ⟨(hd i).ne'⟩
  intro ε δ hε hδ
  have hlim (t : MomentExpr n k) := tendsto_hs2_exprEval τ ω d y hm t
  have hzero (t : MomentExpr n k) (ht : exprEval (PVMAlgebra.e n k) t = 0) :
      Tendsto (fun i => hs2 (exprEval (y i) t)) (ω : Filter ℕ) (𝓝 0) := by
    simpa [hs2Expr, exprEval, ht] using hlim t
  have hn2zero (t : MomentExpr n k) (ht : exprEval (PVMAlgebra.e n k) t = 0) :
      Tendsto (fun i => n2 (exprEval (y i) t)) (ω : Filter ℕ) (𝓝 0) := by
    simpa [n2, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp (hzero t ht)
  have hh (i : ℕ) (x : Fin n) (a : Fin k) :
      (exprEval (y i) (hermExpr x a)).IsHermitian := by
    change star (exprEval (y i) (hermExpr x a)) = exprEval (y i) (hermExpr x a)
    simp [hermExpr, exprEval, star_add, star_smul, add_comm]
  let a : ∀ i, Fin n → Fin k → Matrix (Fin (d i)) (Fin (d i)) ℂ :=
    fun i x j => Classical.choose (clip_hermitian _ (hh i x j))
  have ha (i : ℕ) (x : Fin n) (j : Fin k) := Classical.choose_spec (clip_hermitian
    (exprEval (y i) (hermExpr x j)) (hh i x j))
  have hhy (x : Fin n) (j : Fin k) :
      Tendsto (fun i => n2 (exprEval (y i) (hermExpr x j) - y i x j)) (ω : Filter ℕ) (𝓝 0) := by
    have ht : exprEval (PVMAlgebra.e n k) (subExpr (hermExpr x j) (.gen x j false)) = 0 := by
      simp [subExpr, exprEval, exprEval_hermExpr]
    simpa only [subExpr, exprEval, Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg] using
      hn2zero (subExpr (hermExpr x j) (.gen x j false)) ht
  have hdef (x : Fin n) (j : Fin k) :
      Tendsto (fun i => hs2 (exprEval (y i) (hermExpr x j) * exprEval (y i) (hermExpr x j) -
        exprEval (y i) (hermExpr x j))) (ω : Filter ℕ) (𝓝 0) := by
    have ht : exprEval (PVMAlgebra.e n k)
        (subExpr (.mul (hermExpr x j) (hermExpr x j)) (hermExpr x j)) = 0 := by
      simp [subExpr, exprEval, exprEval_hermExpr, e_idem]
    simpa only [subExpr, exprEval, ← sub_eq_add_neg] using hzero
      (subExpr (.mul (hermExpr x j) (hermExpr x j)) (hermExpr x j)) ht
  have hsum (x : Fin n) :
      Tendsto (fun i => n2 ((∑ j, exprEval (y i) (hermExpr x j)) - 1)) (ω : Filter ℕ) (𝓝 0) := by
    have ht : exprEval (PVMAlgebra.e n k)
        (subExpr (.sum fun j : Fin k => hermExpr x j) .one) = 0 := by
      simp [subExpr, exprEval, exprEval_hermExpr, e_sum]
    simpa only [subExpr, exprEval, ← sub_eq_add_neg] using hn2zero
      (subExpr (.sum fun j : Fin k => hermExpr x j) .one) ht
  have haH (x : Fin n) (j : Fin k) :
      Tendsto (fun i => n2 (a i x j - exprEval (y i) (hermExpr x j))) (ω : Filter ℕ) (𝓝 0) := by
    have hs : Tendsto (fun i => hs2 (a i x j - exprEval (y i) (hermExpr x j)))
        (ω : Filter ℕ) (𝓝 0) :=
      squeeze_zero (fun i => hs2_nonneg _) (fun i => (ha i x j).2.2.1) (hdef x j)
    simpa [n2, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hs
  have haApp (x : Fin n) (j : Fin k) :
      Tendsto (fun i => hs2 (a i x j * a i x j - a i x j)) (ω : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun i => hs2_nonneg _) (fun i => (ha i x j).2.2.2) (hdef x j)
  have haY (x : Fin n) (j : Fin k) :
      Tendsto (fun i => n2 (a i x j - y i x j)) (ω : Filter ℕ) (𝓝 0) := by
    have ht : Tendsto (fun i => n2 (a i x j - exprEval (y i) (hermExpr x j)) +
        n2 (exprEval (y i) (hermExpr x j) - y i x j)) (ω : Filter ℕ) (𝓝 0) := by
      simpa using (haH x j).add (hhy x j)
    refine squeeze_zero (fun i => n2_nonneg _) (fun i => ?_) ht
    calc
      n2 (a i x j - y i x j) = n2 ((a i x j - exprEval (y i) (hermExpr x j)) +
          (exprEval (y i) (hermExpr x j) - y i x j)) := by congr 1; abel
      _ ≤ _ := n2_add_le _ _
  have haSum (x : Fin n) :
      Tendsto (fun i => n2 ((∑ j, a i x j) - 1)) (ω : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero (g := fun i => n2 ((∑ j, exprEval (y i) (hermExpr x j)) - 1) +
        ∑ j, n2 (a i x j - exprEval (y i) (hermExpr x j))) (fun i => n2_nonneg _) (fun i => ?_) ?_
    · calc
        n2 ((∑ j, a i x j) - 1) = n2 (((∑ j, exprEval (y i) (hermExpr x j)) - 1) +
            ∑ j, (a i x j - exprEval (y i) (hermExpr x j))) := by
              congr 1
              rw [Finset.sum_sub_distrib]
              abel
        _ ≤ n2 ((∑ j, exprEval (y i) (hermExpr x j)) - 1) +
            n2 (∑ j, (a i x j - exprEval (y i) (hermExpr x j))) := n2_add_le _ _
        _ ≤ n2 ((∑ j, exprEval (y i) (hermExpr x j)) - 1) +
            ∑ j, n2 (a i x j - exprEval (y i) (hermExpr x j)) := by
              gcongr
              simpa using n2_sum_le Finset.univ
                (fun j => a i x j - exprEval (y i) (hermExpr x j))
    · simpa using (hsum x).add (tendsto_finsetSum _ fun j _ => haH x j)
  have hcorr (x z : Fin n) (j l : Fin k) :
      Tendsto (fun i => ‖ntrFin (a i x j * a i z l) - ntrFin (y i x j * y i z l)‖)
        (ω : Filter ℕ) (𝓝 0) := by
    have hyLim : Tendsto (fun i => n2 (y i x j)) (ω : Filter ℕ)
        (𝓝 (Real.sqrt ((τ (exprEval (PVMAlgebra.e n k)
          (hs2Expr (.gen x j false)))).re))) := by
      simpa [n2, exprEval, Function.comp_def] using
        (Real.continuous_sqrt.tendsto _).comp (hlim (.gen x j false))
    let B : ℝ := Real.sqrt ((τ (exprEval (PVMAlgebra.e n k)
      (hs2Expr (.gen x j false)))).re) + 1
    have hyB : ∀ᶠ i in (ω : Filter ℕ), n2 (y i x j) ≤ B := by
      filter_upwards [hyLim.eventually (Iio_mem_nhds (lt_add_one _))] with i hi
      exact hi.le
    have ha2 (i : ℕ) : n2 (a i z l) ≤ 1 := by
      apply sq_le_of_sq_le (n2_nonneg _) zero_le_one
      rw [n2_sq, one_pow]
      exact hs2_pos_contr_le_one _ (ha i z l).1 (ha i z l).2.1
    apply squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _)
    · filter_upwards [hyB] with i hi
      calc
        ‖ntrFin (a i x j * a i z l) - ntrFin (y i x j * y i z l)‖ ≤
            n2 (a i x j - y i x j) * n2 (a i z l) +
              n2 (y i x j) * n2 (a i z l - y i z l) := ntr_mul_sub_norm_le _ _ _ _
        _ ≤ n2 (a i x j - y i x j) + B * n2 (a i z l - y i z l) := by
          have h₁ := mul_le_mul_of_nonneg_left (ha2 i) (n2_nonneg (a i x j - y i x j))
          have h₂ := mul_le_mul_of_nonneg_right hi (n2_nonneg (a i z l - y i z l))
          simpa using add_le_add h₁ h₂
    · simpa using (haY x j).add ((haY z l).const_mul B)
  have evApp : ∀ᶠ i in (ω : Filter ℕ), ∀ x j, hs2 (a i x j * a i x j - a i x j) ≤ δ :=
    Filter.eventually_all.2 fun x => Filter.eventually_all.2 fun j =>
      (haApp x j).eventually (Iio_mem_nhds hδ) |>.mono fun _ hi => hi.le
  have haSumSq (x : Fin n) :
      Tendsto (fun i => hs2 ((∑ j, a i x j) - 1)) (ω : Filter ℕ) (𝓝 0) := by
    simpa [n2_sq] using (haSum x).pow 2
  have evSum : ∀ᶠ i in (ω : Filter ℕ), ∀ x, hs2 ((∑ j, a i x j) - 1) ≤ δ :=
    Filter.eventually_all.2 fun x =>
      (haSumSq x).eventually (Iio_mem_nhds hδ) |>.mono fun _ hi => hi.le
  have evCorr : ∀ᶠ i in (ω : Filter ℕ), ∀ x z j l,
      ‖τ (PVMAlgebra.e n k x j * PVMAlgebra.e n k z l) - ntrFin (a i x j * a i z l)‖ ≤ ε := by
    refine Filter.eventually_all.2 fun x => Filter.eventually_all.2 fun z =>
      Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun l => ?_
    have hmom : Tendsto (fun i => ntrFin (y i x j * y i z l)) (ω : Filter ℕ)
        (𝓝 (τ (PVMAlgebra.e n k x j * PVMAlgebra.e n k z l))) := by
      simpa [exprEval] using tendsto_exprEval τ ω d y hm
        (.mul (.gen x j false) (.gen z l false))
    have hm0 : Tendsto (fun i =>
        ‖τ (PVMAlgebra.e n k x j * PVMAlgebra.e n k z l) - ntrFin (y i x j * y i z l)‖)
        (ω : Filter ℕ) (𝓝 0) := by
      have h0 := ((tendsto_const_nhds
        (x := τ (PVMAlgebra.e n k x j * PVMAlgebra.e n k z l))).sub hmom).norm
      simpa using h0
    filter_upwards [hm0.eventually (Iio_mem_nhds (half_pos hε)),
      (hcorr x z j l).eventually (Iio_mem_nhds (half_pos hε))] with i hi₁ hi₂
    calc
      ‖τ (PVMAlgebra.e n k x j * PVMAlgebra.e n k z l) - ntrFin (a i x j * a i z l)‖ ≤
          ‖τ (PVMAlgebra.e n k x j * PVMAlgebra.e n k z l) - ntrFin (y i x j * y i z l)‖ +
          ‖ntrFin (y i x j * y i z l) - ntrFin (a i x j * a i z l)‖ := by
        rw [show τ (PVMAlgebra.e n k x j * PVMAlgebra.e n k z l) - ntrFin (a i x j * a i z l) =
          (τ (PVMAlgebra.e n k x j * PVMAlgebra.e n k z l) - ntrFin (y i x j * y i z l)) +
          (ntrFin (y i x j * y i z l) - ntrFin (a i x j * a i z l)) by abel]
        exact norm_add_le _ _
      _ = ‖τ (PVMAlgebra.e n k x j * PVMAlgebra.e n k z l) - ntrFin (y i x j * y i z l)‖ +
          ‖ntrFin (a i x j * a i z l) - ntrFin (y i x j * y i z l)‖ := by
        rw [norm_sub_rev (ntrFin (y i x j * y i z l))]
      _ ≤ ε := by linarith
  obtain ⟨i, hiA, hiS, hiC⟩ := (evApp.and (evSum.and evCorr)).exists
  exact ⟨d i, inferInstance, a i, fun x j => ⟨(ha i x j).1, (ha i x j).2.1⟩,
    hiA, hiS, hiC⟩


/-- **Master statement.**  For some `n, k`, the predicate `MatricialMoments n k` is false.
Existential: `MatricialMoments 1 k`, `MatricialMoments n 1` and `MatricialMoments 2 2` hold
(mathematically, not formalised).
Depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. -/
theorem exists_not_matricialMoments : ∃ n k : ℕ, ¬ MatricialMoments n k := by
  obtain ⟨d, -, S, -, -, hnot, -⟩ := exists_sync_tracial_witness
  refine ⟨d.nX + 1, d.nA + 1, fun hmm => hnot ?_⟩
  obtain ⟨τ', hτ'⟩ := UniversalPVM.exists_pullback_trace (pvmUniversal (d.nX + 1) (d.nA + 1)) S
  have hmem := correlation_mem_Cqa_of_approxMatricial (pvmUniversal (d.nX + 1) (d.nA + 1)) τ'
    (approxMatricial_of_matricialMomentsAt τ' (hmm τ'))
  convert hmem using 1
  funext x y a b
  rw [hτ']

end NonmatricialTrace
