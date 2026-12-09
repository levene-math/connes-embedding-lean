/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module
public import NonmatricialTrace.PSSTW.UniversalTrace

@[expose] public section

/-!
# Approximately matricial traces give `C_qa`

The step that turns a trace factoring through `R^ω` into a point of `C_qa`
(compare Kim, Paulsen and Schafhauser, J. Math. Phys. 59 (2018) 032201, Thm III.6, step (3) ⇒ (2),
and the lifting step of Frei, arXiv:2209.07940) is stated here in *sequence form*,
without the ultrapower `R^ω` and without any quotient C*-algebra. A tracial state `τ` on the
universal algebra `A(X, A)` is *approximately matricial on pairs* (`ApproxMatricial`) when, for
every `ε, δ > 0`, there is a matrix tuple `(a x i)` of positive contractions that is a
`δ`-approximate projective measurement in the normalised Hilbert–Schmidt norm and reproduces the
two-letter moments `τ (E_{x,i} E_{y,j})` up to `ε`. A trace that factors through `R^ω` has this
property (a representing sequence is such a tuple for `ω`-most indices); that bridge is a separate
statement, from matricial moments: `NonmatricialTrace.approxMatricial_of_matricialMomentsAt` in
`NonmatricialTrace/MatricialMoments.lean`.

Everything here is proved:

* `ntrFin`, `hs2`: the normalised trace and the squared normalised Hilbert–Schmidt norm.
* `ntr_correlation_mem_Cq`: a matrix PVM tuple gives a `C_q` point with the maximally entangled
  state; the correlation is `Re ntrFin (P_{x,a} P_{y,b})`.
* `spectral_rounding`: a positive contraction is within `2‖a² - a‖₂` of a projection
  (the optimal constant of Frei, Lemma 3.3, in place of the `2√2` of Lemma III.4 of Kim, Paulsen
  and Schafhauser).
* `pvm_deformation_kps`: KPS Lemma III.5 (sum form) as stated there, with near-orthogonality as a
  hypothesis; `approx_orthogonal_of_sum`: near-orthogonality follows from the sum condition;
  `pvm_deformation`: the corollary used below. An approximate projective measurement in `M_d` is
  `ε`-close to an honest one, with `δ` independent of `d`.
* `correlation_mem_Cqa_of_approxMatricial`: the correlation of an approximately matricial trace
  lies in `C_qa`.
-/

namespace NonmatricialTrace.KPS

open MIPRE NonmatricialTrace.PSSTW

open scoped BigOperators ComplexOrder Kronecker
open Matrix

/-- The normalised trace `tr_d`. -/
noncomputable def ntrFin {d : ℕ} (m : Matrix (Fin d) (Fin d) ℂ) : ℂ := (d : ℂ)⁻¹ * m.trace

/-- The squared normalised Hilbert–Schmidt norm `‖m‖₂² = tr_d (m* m)`, as a real number. -/
noncomputable def hs2 {d : ℕ} (m : Matrix (Fin d) (Fin d) ℂ) : ℝ := (ntrFin (star m * m)).re

section Matrix

/-- The maximally entangled vector `d^{-1/2} ∑ₖ eₖ ⊗ eₖ` in `ℂ^d ⊗ ℂ^d`. -/
noncomputable def maxEnt (d : ℕ) : Fin d × Fin d → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0

/-- The maximally entangled vector is a unit vector. -/
lemma maxEnt_unit (d : ℕ) [NeZero d] : star (maxEnt d) ⬝ᵥ maxEnt d = 1 := by
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hs : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hd).ne'
  simp only [dotProduct, maxEnt, Pi.star_apply, Fintype.sum_prod_type]
  have : ∀ i j : Fin d, star (if (i, j).1 = (i, j).2 then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0) *
      (if (i, j).1 = (i, j).2 then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0)
      = if i = j then (d : ℂ)⁻¹ else 0 := by
    intro i j
    by_cases h : i = j
    · simp only [h, ite_true, star_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hd.le]; simp
    · simp [h]
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [Finset.sum_const, Finset.card_univ]

/-- The maximally entangled state computes the normalised trace of a product, the second
factor being transposed. -/
lemma maxEnt_corr {d : ℕ} [NeZero d] (P Q : Matrix (Fin d) (Fin d) ℂ) :
    star (maxEnt d) ⬝ᵥ ((P ⊗ₖ Qᵀ) *ᵥ maxEnt d) = ntrFin (P * Q) := by
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hs : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hd).ne'
  have hss : ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ)⁻¹ = (d : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hd.le]; simp
  have hmv : ∀ i j : Fin d,
      ((P ⊗ₖ Qᵀ) *ᵥ maxEnt d) (i, j) = ((Real.sqrt d : ℝ) : ℂ)⁻¹ * (P * Q) i j := by
    intro i j
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, maxEnt,
      transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Matrix.mul_apply]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  simp only [dotProduct, Fintype.sum_prod_type, hmv, Pi.star_apply, maxEnt]
  have hst : star ((Real.sqrt d : ℝ) : ℂ)⁻¹ = ((Real.sqrt d : ℝ) : ℂ)⁻¹ := by
    simp [star_inv₀]
  have hin : ∀ x x_1 : Fin d, star (if x = x_1 then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0) *
      (((Real.sqrt d : ℝ) : ℂ)⁻¹ * (P * Q) x x_1) =
      if x = x_1 then (d : ℂ)⁻¹ * (P * Q) x x_1 else 0 := by
    intro x y
    by_cases h : x = y
    · simp only [h, ite_true, hst]; rw [← mul_assoc, hss]
    · simp [h]
  simp only [hin, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [ntrFin, Matrix.trace, Finset.mul_sum]


variable {X A : Type} [Fintype A]

/-- `hs2` as an entrywise sum. -/
lemma hs2_eq {d : ℕ} (u : Matrix (Fin d) (Fin d) ℂ) :
    hs2 u = (d : ℝ)⁻¹ * ∑ i, ∑ j, ‖u i j‖ ^ 2 := by
  have h : (star u * u).trace = ((∑ i, ∑ j, ‖u i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Complex.ofReal_sum,
      Complex.ofReal_pow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [RCLike.star_def, Complex.conj_mul']
  simp only [hs2, ntrFin, h]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Cauchy–Schwarz for the normalised Hilbert–Schmidt pairing. -/
lemma ntr_cs {d : ℕ} (u v : Matrix (Fin d) (Fin d) ℂ) :
    ‖ntrFin (star u * v)‖ ^ 2 ≤ hs2 u * hs2 v := by
  have e : ntrFin (star u * v) = (d : ℂ)⁻¹ * ∑ i, ∑ j, star (u j i) * v j i := by
    simp [ntrFin, Matrix.trace, Matrix.mul_apply, Matrix.star_apply]
  have h1 : ‖ntrFin (star u * v)‖ ≤ (d : ℝ)⁻¹ * ∑ p : Fin d × Fin d, ‖u p.1 p.2‖ * ‖v p.1 p.2‖ := by
    rw [e, norm_mul, norm_inv, Complex.norm_natCast]
    gcongr
    refine (norm_sum_le _ _).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul]; simp
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin d × Fin d => ‖u p.1 p.2‖)
    (fun p : Fin d × Fin d => ‖v p.1 p.2‖)
  have h3 : ((d : ℝ)⁻¹ * ∑ p : Fin d × Fin d, ‖u p.1 p.2‖ * ‖v p.1 p.2‖) ^ 2 ≤
      (d : ℝ)⁻¹ ^ 2 *
        ((∑ p : Fin d × Fin d, ‖u p.1 p.2‖ ^ 2) * ∑ p : Fin d × Fin d, ‖v p.1 p.2‖ ^ 2) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  calc ‖ntrFin (star u * v)‖ ^ 2
      ≤ ((d : ℝ)⁻¹ * ∑ p : Fin d × Fin d, ‖u p.1 p.2‖ * ‖v p.1 p.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h3
    _ = hs2 u * hs2 v := by
        rw [hs2_eq, hs2_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]; ring

/-- `hs2` is nonnegative. -/
lemma hs2_nonneg {d : ℕ} (u : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ hs2 u := by
  rw [hs2_eq]; positivity

lemma ntrFin_sub {d : ℕ} (m n : Matrix (Fin d) (Fin d) ℂ) :
    ntrFin (m - n) = ntrFin m - ntrFin n := by
  simp [ntrFin, Matrix.trace_sub, mul_sub]

lemma ntrFin_add {d : ℕ} (m n : Matrix (Fin d) (Fin d) ℂ) :
    ntrFin (m + n) = ntrFin m + ntrFin n := by
  simp [ntrFin, Matrix.trace_add, mul_add]

lemma ntrFin_one {d : ℕ} [NeZero d] : ntrFin (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp [ntrFin, Matrix.trace_one, this]

/-- A projection has `hs2 ≤ 1`. -/
lemma hs2_proj_le_one {d : ℕ} [NeZero d] (P : Matrix (Fin d) (Fin d) ℂ) (hs : star P = P)
    (hi : P * P = P) : hs2 P ≤ 1 := by
  have h1 : hs2 P = (ntrFin P).re := by simp [hs2, hs, hi]
  have h2 : hs2 (1 - P) = 1 - (ntrFin P).re := by
    have : star (1 - P) * (1 - P) = 1 - P := by
      rw [star_sub, star_one, hs, sub_mul, mul_sub, mul_sub, hi]; simp
    unfold hs2; rw [this, ntrFin_sub, ntrFin_one]; simp
  have := hs2_nonneg (1 - P)
  linarith

lemma sq_le_of_sq_le {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (h : x ^ 2 ≤ s ^ 2) : x ≤ s :=
  (pow_le_pow_iff_left₀ hx hs two_ne_zero).mp h

/-- Two projections that are `s`-close in `hs2` to Hermitian matrices have products whose normalised
traces are within `2 s + s²`. -/
lemma ntr_mul_sub_le {d : ℕ} [NeZero d] (P a Q b : Matrix (Fin d) (Fin d) ℂ)
    (hPs : star P = P) (hPi : P * P = P) (hQs : star Q = Q) (hQi : Q * Q = Q)
    (has : star a = a) (hbs : star b = b) {s : ℝ} (hs : 0 ≤ s)
    (h1 : hs2 (P - a) ≤ s ^ 2) (h2 : hs2 (Q - b) ≤ s ^ 2) :
    ‖ntrFin (P * Q) - ntrFin (a * b)‖ ≤ 2 * s + s ^ 2 := by
  have eq : P * Q - a * b = (P - a) * Q + P * (Q - b) - (P - a) * (Q - b) := by noncomm_ring
  have hPa : star (P - a) = P - a := by rw [star_sub, hPs, has]
  have hQb : star (Q - b) = Q - b := by rw [star_sub, hQs, hbs]
  have t1 : ‖ntrFin ((P - a) * Q)‖ ≤ s := by
    have := ntr_cs (P - a) Q
    rw [hPa] at this
    refine sq_le_of_sq_le (norm_nonneg _) hs (this.trans ?_)
    calc hs2 (P - a) * hs2 Q ≤ s ^ 2 * 1 :=
          mul_le_mul h1 (hs2_proj_le_one Q hQs hQi) (hs2_nonneg _) (by positivity)
      _ = s ^ 2 := mul_one _
  have t2 : ‖ntrFin (P * (Q - b))‖ ≤ s := by
    have := ntr_cs P (Q - b)
    rw [hPs] at this
    refine sq_le_of_sq_le (norm_nonneg _) hs (this.trans ?_)
    calc hs2 P * hs2 (Q - b) ≤ 1 * s ^ 2 :=
          mul_le_mul (hs2_proj_le_one P hPs hPi) h2 (hs2_nonneg _) (by positivity)
      _ = s ^ 2 := one_mul _
  have t3 : ‖ntrFin ((P - a) * (Q - b))‖ ≤ s ^ 2 := by
    have := ntr_cs (P - a) (Q - b)
    rw [hPa] at this
    refine sq_le_of_sq_le (norm_nonneg _) (by positivity) (this.trans ?_)
    calc hs2 (P - a) * hs2 (Q - b) ≤ s ^ 2 * s ^ 2 :=
          mul_le_mul h1 h2 (hs2_nonneg _) (by positivity)
      _ = (s ^ 2) ^ 2 := by ring
  rw [← ntrFin_sub, eq, ntrFin_sub, ntrFin_add]
  calc ‖ntrFin ((P - a) * Q) + ntrFin (P * (Q - b)) - ntrFin ((P - a) * (Q - b))‖
      ≤ ‖ntrFin ((P - a) * Q) + ntrFin (P * (Q - b))‖ + ‖ntrFin ((P - a) * (Q - b))‖ :=
        norm_sub_le _ _
    _ ≤ (‖ntrFin ((P - a) * Q)‖ + ‖ntrFin (P * (Q - b))‖) + ‖ntrFin ((P - a) * (Q - b))‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ 2 * s + s ^ 2 := by linarith

-- blueprint thm:approx-matricial-cqa
/-- A matrix PVM family, with the maximally entangled state, gives a `C_q` correlation: the
correlation `Re tr_d (P_{x,a} P_{y,b})`. -/
theorem ntr_correlation_mem_Cq (d : ℕ) [NeZero d]
    (P : ProjectiveMeasurement X A (Matrix (Fin d) (Fin d) ℂ)) :
    (fun (x y : X) (a b : A) => (ntrFin (P.M x a * P.M y b)).re) ∈ Cq X X A A := by
  let PB : ProjectiveMeasurement X A (Matrix (Fin d) (Fin d) ℂ) :=
    { M := fun x a => (P.M x a)ᵀ
      selfAdjoint := fun x a => by
        have h : (P.M x a).IsHermitian := P.selfAdjoint x a
        exact h.transpose
      projective := fun x a => by
        rw [← Matrix.transpose_mul, P.projective]
      normalized := fun x => by
        rw [← Matrix.transpose_sum, P.normalized, Matrix.transpose_one] }
  refine ⟨d, d, maxEnt d, maxEnt_unit d, P, PB, ?_⟩
  funext x y a b
  simp only [PB]
  rw [maxEnt_corr]

section
lemma hs2_diagonal_range_aux {d : ℕ} (f : Fin d → ℂ) :
    hs2 (diagonal f) = (d : ℝ)⁻¹ * ∑ i, ‖f i‖ ^ 2 := by
  simp [hs2_eq, Matrix.diagonal, apply_ite]

lemma hs2_conj_unitary_range_aux {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (m : Matrix (Fin d) (Fin d) ℂ) :
    hs2 (Unitary.conjStarAlgAut ℂ _ U m) = hs2 m := by
  unfold hs2 ntrFin
  rw [← map_star, ← map_mul]
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul]

end

/-- Range form of spectral rounding: the projection `p` is moreover `a * g` for some `g`, hence
`x * a = 0` implies `x * p = 0`. -/
theorem spectral_rounding_range {d : ℕ} (a : Matrix (Fin d) (Fin d) ℂ) (h0 : a.PosSemidef)
    (h1 : (1 - a).PosSemidef) :
    ∃ p g : Matrix (Fin d) (Fin d) ℂ, star p = p ∧ p * p = p ∧ Commute p a ∧ p = a * g ∧
      hs2 (a - p) ≤ 4 * hs2 (a * a - a) := by
  classical
  let ha := h0.isHermitian
  let U := ha.eigenvectorUnitary
  let Φ := Unitary.conjStarAlgAut ℂ _ U
  let t : Fin d → ℝ := ha.eigenvalues
  let D : Matrix (Fin d) (Fin d) ℂ := diagonal (fun i => (t i : ℂ))
  have haD : a = Φ D := ha.spectral_theorem
  have ht0 (i : Fin d) : 0 ≤ t i := h0.eigenvalues_nonneg i
  have ht1 (i : Fin d) : t i ≤ 1 := by
    have hdiag : (1 - D).PosSemidef := by
      rw [← Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff
        (U := (U : Matrix (Fin d) (Fin d) ℂ))]
      change (Φ (1 - D)).PosSemidef
      rw [map_sub, map_one, ← haD]
      exact h1
    have hEq : (1 : Matrix (Fin d) (Fin d) ℂ) - D =
        diagonal (fun i => ((1 - t i : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [D, Matrix.diagonal]
      · simp [D, Matrix.diagonal, hij]
    rw [hEq] at hdiag
    have hi := Matrix.posSemidef_diagonal_iff.mp hdiag i
    have hi' : 0 ≤ 1 - t i := by exact_mod_cast hi
    exact sub_nonneg.mp hi'
  let r : Fin d → ℝ := fun i => if (2 : ℝ)⁻¹ ≤ t i then 1 else 0
  let R : Matrix (Fin d) (Fin d) ℂ := diagonal (fun i => (r i : ℂ))
  have hR : star R = R := by
    simp [R, star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  have hRR : R * R = R := by
    simp only [R, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : (2 : ℝ)⁻¹ ≤ t i <;> simp [r, hi]
  have hRD : Commute R D := by
    rw [commute_iff_eq]
    simp only [R, D, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    ring
  let h : Fin d → ℝ := fun i => if (2 : ℝ)⁻¹ ≤ t i then (t i)⁻¹ else 0
  let G : Matrix (Fin d) (Fin d) ℂ := diagonal (fun i => (h i : ℂ))
  have hDG : D * G = R := by
    simp only [D, G, R, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : (2 : ℝ)⁻¹ ≤ t i
    · have hti : t i ≠ 0 := by linarith
      simp [h, r, hi, hti]
    · simp [h, r, hi]
  refine ⟨Φ R, Φ G, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_star, hR]
  · rw [← map_mul, hRR]
  · rw [haD, commute_iff_eq, ← map_mul, ← map_mul, hRD.eq]
  · rw [haD, ← map_mul, hDG]
  · have hsub : a - Φ R = Φ (D - R) := by rw [haD, ← map_sub]
    have hsq : Φ D * Φ D - Φ D = Φ (D * D - D) := by rw [← map_mul, ← map_sub]
    have hsubD : D - R = diagonal (fun i => ((t i - r i : ℝ) : ℂ)) := by
      simp only [D, R, Complex.ofReal_sub, Matrix.diagonal_sub]
    have hsqD : D * D - D = diagonal (fun i => ((t i * t i - t i : ℝ) : ℂ)) := by
      simp only [D, Matrix.diagonal_mul_diagonal, Complex.ofReal_sub,
        Complex.ofReal_mul, Matrix.diagonal_sub]
    rw [hsub, hs2_conj_unitary_range_aux, hsubD, hs2_diagonal_range_aux]
    conv_rhs => rw [haD, hsq, hs2_conj_unitary_range_aux, hsqD, hs2_diagonal_range_aux]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc
      (d : ℝ)⁻¹ * ∑ i, (t i - r i) ^ 2
          ≤ (d : ℝ)⁻¹ * ∑ i, 4 * (t i * t i - t i) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum
            intro i _
            have hi : (t i - r i) ^ 2 ≤ 4 * (t i * t i - t i) ^ 2 := by
              by_cases hri : (2 : ℝ)⁻¹ ≤ t i
              · rw [show r i = 1 by simp [r, hri]]
                have h2t : 0 ≤ 2 * t i - 1 := by linarith
                nlinarith [mul_nonneg h2t (sub_nonneg.mpr (ht1 i))]
              · rw [show r i = 0 by simp [r, hri]]
                have hri' : t i < (2 : ℝ)⁻¹ := lt_of_not_ge hri
                have h2t : 0 ≤ 1 - 2 * t i := by linarith
                nlinarith [mul_nonneg (ht0 i) h2t]
            exact hi
      _ = 4 * ((d : ℝ)⁻¹ * ∑ i, (t i * t i - t i) ^ 2) := by
            conv_lhs => rw [← Finset.mul_sum]
            ring

-- blueprint lem:spectral-rounding
/-- Spectral rounding with the optimal constant `2` of Frei, Lemma 3.3 (KPS Lemma III.4 has `2√2`):
a positive contraction `a` in `M_d` is within
`2 ‖a² - a‖₂` of a projection `p` that commutes with it (here with squared norms). -/
theorem spectral_rounding {d : ℕ} (a : Matrix (Fin d) (Fin d) ℂ) (h0 : a.PosSemidef)
    (h1 : (1 - a).PosSemidef) :
    ∃ p : Matrix (Fin d) (Fin d) ℂ, star p = p ∧ p * p = p ∧ Commute p a ∧
      hs2 (a - p) ≤ 4 * hs2 (a * a - a) := by
  obtain ⟨p, g, h1, h2, h3, _, h5⟩ := spectral_rounding_range a h0 h1
  exact ⟨p, h1, h2, h3, h5⟩

section
open scoped MatrixOrder

lemma ntr_re_nonneg_of_posSemidef {d : ℕ} (a : Matrix (Fin d) (Fin d) ℂ)
    (ha : a.PosSemidef) : 0 ≤ (ntrFin a).re := by
  have ht : 0 ≤ a.trace.re := (RCLike.nonneg_iff.mp ha.trace_nonneg).1
  change 0 ≤ ((d : ℂ)⁻¹ * a.trace).re
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (by positivity) ht

lemma ntr_re_le_of_sub_posSemidef {d : ℕ} (a b : Matrix (Fin d) (Fin d) ℂ)
    (h : (b - a).PosSemidef) : (ntrFin a).re ≤ (ntrFin b).re := by
  have h0 := ntr_re_nonneg_of_posSemidef _ h
  rw [ntrFin_sub] at h0
  simpa only [Complex.sub_re, sub_nonneg] using h0

lemma ntrFin_neg {d : ℕ} (a : Matrix (Fin d) (Fin d) ℂ) : ntrFin (-a) = -ntrFin a := by
  simp [ntrFin, Matrix.trace_neg, mul_neg]

lemma ntr_mul_cycle3 {d : ℕ} (a b c : Matrix (Fin d) (Fin d) ℂ) :
    ntrFin (a * b * c) = ntrFin (b * c * a) := by
  unfold ntrFin
  rw [Matrix.trace_mul_cycle a b c, Matrix.trace_mul_cycle c a b]

lemma ntr_mul_comm' {d : ℕ} (a b : Matrix (Fin d) (Fin d) ℂ) :
    ntrFin (a * b) = ntrFin (b * a) := by
  unfold ntrFin
  rw [Matrix.trace_mul_comm]

lemma ntr_sqrt_conj {d : ℕ} (a p : Matrix (Fin d) (Fin d) ℂ) (ha : a.PosSemidef) :
    ntrFin ((CFC.sqrt a)ᴴ * p * CFC.sqrt a) = ntrFin (a * p) := by
  have hr : CFC.sqrt a * CFC.sqrt a = a := CFC.sqrt_mul_sqrt_self a ha.nonneg
  have hrs : (CFC.sqrt a)ᴴ = CFC.sqrt a := (CFC.sqrt_nonneg a).posSemidef.isHermitian
  rw [hrs, ntr_mul_cycle3, Matrix.mul_assoc, hr, ntr_mul_comm']

lemma pos_contr_sub_sq_posSemidef {d : ℕ} (a : Matrix (Fin d) (Fin d) ℂ)
    (h0 : a.PosSemidef) (h1 : (1 - a).PosSemidef) : (a - a * a).PosSemidef := by
  classical
  let r := CFC.sqrt a
  have hr : r * r = a := CFC.sqrt_mul_sqrt_self a h0.nonneg
  have hrs : rᴴ = r := (CFC.sqrt_nonneg a).posSemidef.isHermitian
  have h := h1.conjTranspose_mul_mul_same r
  have heq : rᴴ * (1 - a) * r = a - a * a := by
    rw [hrs, ← hr]
    noncomm_ring
  rwa [heq] at h

lemma hs2_pos_contr_le_one {d : ℕ} [NeZero d] (a : Matrix (Fin d) (Fin d) ℂ)
    (h0 : a.PosSemidef) (h1 : (1 - a).PosSemidef) : hs2 a ≤ 1 := by
  have has : star a = a := by
    exact h0.isHermitian.star_eq
  have h1' : (1 - a).PosSemidef := h1
  have h2 := ntr_re_le_of_sub_posSemidef (a * a) a (pos_contr_sub_sq_posSemidef a h0 h1)
  have h3 := ntr_re_le_of_sub_posSemidef a 1 h1'
  rw [ntrFin_one] at h3
  simp only [Complex.one_re] at h3
  have h4 : hs2 a = (ntrFin (a * a)).re := by simp [hs2, has]
  linarith

lemma ntr_self_mul_le_sqrt {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (u v : Matrix (Fin d) (Fin d) ℂ) (hus : star u = u)
    (hu : hs2 u ≤ 1) (hv : hs2 v ≤ δ) : ‖ntrFin (u * v)‖ ≤ Real.sqrt δ := by
  refine sq_le_of_sq_le (norm_nonneg _) (Real.sqrt_nonneg _) ?_
  calc
    ‖ntrFin (u * v)‖ ^ 2 ≤ hs2 u * hs2 v := by simpa only [hus] using ntr_cs u v
    _ ≤ 1 * δ := mul_le_mul hu hv (hs2_nonneg _) zero_le_one
    _ = (Real.sqrt δ) ^ 2 := by rw [one_mul, Real.sq_sqrt hδ]

lemma ntr_self_one_sub_le {d : ℕ} [NeZero d] {δ : ℝ} (hδ : 0 ≤ δ)
    (a : Matrix (Fin d) (Fin d) ℂ) (ha : hs2 (a * a - a) ≤ δ) :
    (ntrFin (a * (1 - a))).re ≤ Real.sqrt δ := by
  have hcs : ‖ntrFin (a * a - a)‖ ≤ Real.sqrt δ := by
    have hsone : hs2 (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by simp [hs2, ntrFin_one]
    have h := ntr_cs (1 : Matrix (Fin d) (Fin d) ℂ) (a * a - a)
    simp only [star_one, one_mul, hsone, one_mul] at h
    refine sq_le_of_sq_le (norm_nonneg _) (Real.sqrt_nonneg _) ?_
    calc
      ‖ntrFin (a * a - a)‖ ^ 2 ≤ hs2 (a * a - a) := h
      _ ≤ δ := ha
      _ = (Real.sqrt δ) ^ 2 := (Real.sq_sqrt hδ).symm
  have he : a * (1 - a) = -(a * a - a) := by noncomm_ring
  rw [he, ntrFin_neg]
  calc
    (-ntrFin (a * a - a)).re ≤ |(-ntrFin (a * a - a)).re| := le_abs_self _
    _ ≤ ‖-ntrFin (a * a - a)‖ := Complex.abs_re_le_norm _
    _ = ‖ntrFin (a * a - a)‖ := norm_neg _
    _ ≤ Real.sqrt δ := hcs

end

-- blueprint thm:pvm-deformation
section
open scoped MatrixOrder

/-- The normalised Hilbert--Schmidt norm `‖x‖₂`. -/
noncomputable def n2 {d : ℕ} (x : Matrix (Fin d) (Fin d) ℂ) : ℝ := Real.sqrt (hs2 x)

lemma n2_nonneg {d : ℕ} (x : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ n2 x :=
  Real.sqrt_nonneg _

lemma n2_sq {d : ℕ} (x : Matrix (Fin d) (Fin d) ℂ) : n2 x ^ 2 = hs2 x :=
  Real.sq_sqrt (hs2_nonneg x)

lemma hs2_star {d : ℕ} (x : Matrix (Fin d) (Fin d) ℂ) : hs2 (star x) = hs2 x := by
  simp only [hs2, star_star]
  exact congrArg Complex.re (ntr_mul_comm' x (star x))

private lemma n2_star {d : ℕ} (x : Matrix (Fin d) (Fin d) ℂ) :
    n2 (star x) = n2 x := by
  unfold n2
  rw [hs2_star]

private lemma re_ntr_star_mul_le {d : ℕ} (x y : Matrix (Fin d) (Fin d) ℂ) :
    (ntrFin (star x * y)).re ≤ n2 x * n2 y := by
  have hs : 0 ≤ n2 x * n2 y := mul_nonneg (n2_nonneg x) (n2_nonneg y)
  refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
  apply sq_le_of_sq_le (norm_nonneg _) hs
  calc
    ‖ntrFin (star x * y)‖ ^ 2 ≤ hs2 x * hs2 y := ntr_cs x y
    _ = (n2 x * n2 y) ^ 2 := by rw [← n2_sq x, ← n2_sq y]; ring

private lemma hs2_add_expand {d : ℕ} (x y : Matrix (Fin d) (Fin d) ℂ) :
    hs2 (x + y) = hs2 x + hs2 y + (ntrFin (star x * y)).re + (ntrFin (star y * x)).re := by
  simp only [hs2, star_add, add_mul, mul_add, ntrFin_add, Complex.add_re]
  ring

lemma n2_add_le {d : ℕ} (x y : Matrix (Fin d) (Fin d) ℂ) : n2 (x + y) ≤ n2 x + n2 y := by
  apply sq_le_of_sq_le (n2_nonneg _) (add_nonneg (n2_nonneg x) (n2_nonneg y))
  rw [n2_sq]
  calc
    hs2 (x + y) = hs2 x + hs2 y + (ntrFin (star x * y)).re + (ntrFin (star y * x)).re :=
      hs2_add_expand x y
    _ ≤ hs2 x + hs2 y + n2 x * n2 y + n2 y * n2 x := by
      linarith [re_ntr_star_mul_le x y, re_ntr_star_mul_le y x]
    _ = (n2 x + n2 y) ^ 2 := by rw [← n2_sq x, ← n2_sq y]; ring

lemma n2_sub_le {d : ℕ} (x y : Matrix (Fin d) (Fin d) ℂ) : n2 (x - y) ≤ n2 x + n2 y := by
  have hneg : n2 (-y) = n2 y := by
    unfold n2 hs2
    simp
  calc
    n2 (x - y) = n2 (x + (-y)) := by rw [sub_eq_add_neg]
    _ ≤ n2 x + n2 (-y) := n2_add_le x (-y)
    _ = n2 x + n2 y := by rw [hneg]

lemma n2_sum_le {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℂ) :
    n2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, n2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [n2, hs2, ntrFin]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (n2_add_le (f i) (∑ j ∈ s, f j)).trans (add_le_add (le_refl _) ih)

lemma n2_mul_right_le {d : ℕ} (x y : Matrix (Fin d) (Fin d) ℂ)
    (hy : (1 - y * star y).PosSemidef) : n2 (x * y) ≤ n2 x := by
  have htr : ntrFin (star (x * y) * (x * y)) = ntrFin (x * (y * star y) * star x) := by
    calc
      ntrFin (star (x * y) * (x * y)) = ntrFin (star y * (star x * x) * y) := by
        congr 1
        rw [star_mul]
        noncomm_ring
      _ = ntrFin ((star x * x) * y * star y) := ntr_mul_cycle3 _ _ _
      _ = ntrFin (star x * (x * (y * star y))) := by
        congr 1
        noncomm_ring
      _ = ntrFin (x * (y * star y) * star x) := ntr_mul_comm' _ _
  have hp : (x * star x - x * (y * star y) * star x).PosSemidef := by
    have he : x * (1 - y * star y) * xᴴ = x * star x - x * (y * star y) * star x := by
      rw [← star_eq_conjTranspose]
      noncomm_ring
    rw [← he]
    exact hy.mul_mul_conjTranspose_same x
  have hle := ntr_re_le_of_sub_posSemidef (x * (y * star y) * star x) (x * star x) hp
  apply sq_le_of_sq_le (n2_nonneg _) (n2_nonneg _)
  rw [n2_sq, n2_sq]
  calc
    hs2 (x * y) = (ntrFin (x * (y * star y) * star x)).re := congrArg Complex.re htr
    _ ≤ (ntrFin (x * star x)).re := hle
    _ = hs2 x := by simpa only [hs2, star_star] using hs2_star x

lemma n2_mul_left_le {d : ℕ} (x y : Matrix (Fin d) (Fin d) ℂ)
    (hy : (1 - star y * y).PosSemidef) : n2 (y * x) ≤ n2 x := by
  calc
    n2 (y * x) = n2 (star (y * x)) := (n2_star _).symm
    _ = n2 (star x * star y) := by rw [star_mul]
    _ ≤ n2 (star x) := n2_mul_right_le (star x) (star y) (by simpa only [star_star] using hy)
    _ = n2 x := n2_star x

lemma proj_contr {d : ℕ} (r : Matrix (Fin d) (Fin d) ℂ) (h1 : star r = r) (h2 : r * r = r) :
    (1 - r * star r).PosSemidef ∧ (1 - star r * r).PosSemidef := by
  have hp : (1 - r).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (1 - r)
    have he : (1 - r)ᴴ * (1 - r) = 1 - r := by
      rw [← star_eq_conjTranspose, star_sub, star_one, h1]
      calc
        (1 - r) * (1 - r) = 1 - r - r + r * r := by noncomm_ring
        _ = 1 - r := by rw [h2]; abel
    rwa [he] at h
  have hrr : r * star r = r := by simpa only [h1] using h2
  have hrr' : star r * r = r := by simpa only [h1] using h2
  exact ⟨by rwa [hrr], by rwa [hrr']⟩


lemma pos_contr_mul_star {d : ℕ} (a : Matrix (Fin d) (Fin d) ℂ) (h0 : a.PosSemidef)
    (h1 : (1 - a).PosSemidef) :
    (1 - a * star a).PosSemidef ∧ (1 - star a * a).PosSemidef := by
  have ha : star a = a := h0.isHermitian.star_eq
  have h : (1 - a * a).PosSemidef := by
    have hsum := h1.add (pos_contr_sub_sq_posSemidef a h0 h1)
    convert hsum using 1
    noncomm_ring
  exact ⟨by simpa only [ha] using h, by simpa only [ha] using h⟩

lemma corner_posContr {d : ℕ} (r p : Matrix (Fin d) (Fin d) ℂ) (hr1 : star r = r) (hr2 : r * r = r)
    (h0 : p.PosSemidef) (h1 : (1 - p).PosSemidef) :
    (r * p * r).PosSemidef ∧ (1 - r * p * r).PosSemidef := by
  have hcorner := h0.conjTranspose_mul_mul_same r
  rw [← star_eq_conjTranspose, hr1] at hcorner
  refine ⟨hcorner, ?_⟩
  have hrcomp : (1 - r).PosSemidef := by
    simpa only [hr1, hr2] using (proj_contr r hr1 hr2).1
  have hrem := h1.conjTranspose_mul_mul_same r
  rw [← star_eq_conjTranspose, hr1] at hrem
  have hsum := hrcomp.add hrem
  have heq : 1 - r + r * (1 - p) * r = 1 - r * p * r := by
    calc
      1 - r + r * (1 - p) * r = 1 - r + r * r - r * p * r := by noncomm_ring
      _ = 1 - r * p * r := by rw [hr2]; abel
  rwa [heq] at hsum

lemma n2_neg {d : ℕ} (x : Matrix (Fin d) (Fin d) ℂ) : n2 (-x) = n2 x := by
  unfold n2 hs2
  simp

lemma corner_dist {d : ℕ} (r p : Matrix (Fin d) (Fin d) ℂ) (hr1 : star r = r)
    (hr2 : r * r = r)
    (h0 : p.PosSemidef) (_h1 : (1 - p).PosSemidef) :
    n2 (r * p * r - p) ≤ 2 * n2 ((1 - r) * p) := by
  have hp : star p = p := h0.isHermitian.star_eq
  have hdecomp : r * p * r - p = -((1 - r) * p) - r * p * (1 - r) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, neg_sub]
    abel
  have hstar : star (r * p * (1 - r)) = (1 - r) * p * r := by
    simp only [star_mul, star_sub, star_one, hr1, hp, mul_assoc]
  have hnorm : n2 (r * p * (1 - r)) = n2 ((1 - r) * p * r) := by
    rw [← hstar]
    exact (n2_star _).symm
  have hmul : n2 ((1 - r) * p * r) ≤ n2 ((1 - r) * p) :=
    n2_mul_right_le ((1 - r) * p) r (proj_contr r hr1 hr2).1
  have e1 : n2 (r * p * r - p) ≤ n2 (-((1 - r) * p)) + n2 (r * p * (1 - r)) := by
    rw [hdecomp]
    exact n2_sub_le _ _
  rw [n2_neg, hnorm] at e1
  linarith

lemma sq_defect {d : ℕ} (a p : Matrix (Fin d) (Fin d) ℂ)
    (ha : (1 - a * star a).PosSemidef)
    (hp : (1 - star p * p).PosSemidef) :
    n2 (a * a - a) ≤ 3 * n2 (a - p) + n2 (p * p - p) := by
  have hdecomp : a * a - a = (a - p) * a + p * (a - p) + (p * p - p) - (a - p) := by
    noncomm_ring
  rw [hdecomp]
  have h₁ := n2_sub_le ((a - p) * a + p * (a - p) + (p * p - p)) (a - p)
  have h₂ := n2_add_le ((a - p) * a + p * (a - p)) (p * p - p)
  have h₃ := n2_add_le ((a - p) * a) (p * (a - p))
  have h₄ := n2_mul_right_le (a - p) a ha
  have h₅ := n2_mul_left_le (a - p) p hp
  linarith


lemma orth_complement {d m : ℕ} (q : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hq : ∀ i, star (q i) = q i ∧ q i * q i = q i) (ho : ∀ i j, i ≠ j → q i * q j = 0) :
    star (1 - ∑ i, q i) = 1 - ∑ i, q i ∧ (1 - ∑ i, q i) * (1 - ∑ i, q i) = 1 - ∑ i, q i ∧
      ∀ i, q i * (1 - ∑ i, q i) = 0 ∧ (1 - ∑ i, q i) * q i = 0 := by
  classical
  have hstar : star (∑ i, q i) = ∑ i, q i := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => (hq i).1
  have hqsum (i : Fin m) : q i * (∑ j, q j) = q i := by
    rw [Finset.mul_sum]
    calc
      (∑ j, q i * q j) = q i * q i := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          exact ho i j hji.symm
        · simp
      _ = q i := (hq i).2
  have hsumq (i : Fin m) : (∑ j, q j) * q i = q i := by
    rw [Finset.sum_mul]
    calc
      (∑ j, q j * q i) = q i * q i := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          exact ho j i hji
        · simp
      _ = q i := (hq i).2
  have hsq : (∑ i, q i) * (∑ j, q j) = ∑ i, q i := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => hqsum i
  refine ⟨by rw [star_sub, star_one, hstar], ?_, fun i => ⟨?_, ?_⟩⟩
  · calc
      (1 - ∑ i, q i) * (1 - ∑ i, q i) =
          1 - (∑ i, q i) - (∑ i, q i) + (∑ i, q i) * (∑ i, q i) := by noncomm_ring
      _ = 1 - ∑ i, q i := by rw [hsq]; abel
  · rw [mul_sub, mul_one, hqsum, sub_self]
  · rw [sub_mul, one_mul, hsumq, sub_self]

lemma range_orth {d : ℕ} (q r p g : Matrix (Fin d) (Fin d) ℂ) (hqs : star q = q) (hqr : q * r = 0)
    (hs : star (r * p * r * g) = r * p * r * g) :
    q * (r * p * r * g) = 0 ∧ (r * p * r * g) * q = 0 := by
  have hleft : q * (r * p * r * g) = 0 := by
    calc
      q * (r * p * r * g) = (q * r) * p * r * g := by noncomm_ring
      _ = 0 := by rw [hqr]; simp
  refine ⟨hleft, ?_⟩
  calc
    (r * p * r * g) * q = star (q * star (r * p * r * g)) := by
      rw [star_mul, star_star, hqs]
    _ = star (q * (r * p * r * g)) := by rw [hs]
    _ = 0 := by rw [hleft, star_zero]

lemma n2_sum_mul {d m : ℕ} (q : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (p : Matrix (Fin d) (Fin d) ℂ) :
    n2 ((∑ i, q i) * p) ≤ ∑ i, n2 (q i * p) := by
  rw [Finset.sum_mul]
  simpa using (n2_sum_le Finset.univ (fun i => q i * p))

lemma kps_add_step {d m : ℕ} (q : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hq : ∀ i, star (q i) = q i ∧ q i * q i = q i) (ho : ∀ i j, i ≠ j → q i * q j = 0)
    (p : Matrix (Fin d) (Fin d) ℂ) (h0 : p.PosSemidef) (h1 : (1 - p).PosSemidef) :
    ∃ q' : Matrix (Fin d) (Fin d) ℂ, star q' = q' ∧ q' * q' = q' ∧ (∀ i, q i * q' = 0) ∧
      n2 (q' - p) ≤ 14 * ∑ i, n2 (q i * p) + 2 * n2 (p * p - p) := by
  classical
  let r : Matrix (Fin d) (Fin d) ℂ := 1 - ∑ i, q i
  have hr : star r = r ∧ r * r = r ∧ ∀ i, q i * r = 0 ∧ r * q i = 0 :=
    orth_complement q hq ho
  let a : Matrix (Fin d) (Fin d) ℂ := r * p * r
  have ha : a.PosSemidef ∧ (1 - a).PosSemidef := corner_posContr r p hr.1 hr.2.1 h0 h1
  obtain ⟨q', g, hq1, hq2, _, hqg, hround⟩ := spectral_rounding_range a ha.1 ha.2
  have hnorm : n2 (a - q') ≤ 2 * n2 (a * a - a) := by
    apply sq_le_of_sq_le (n2_nonneg _) (mul_nonneg (by norm_num) (n2_nonneg _))
    rw [n2_sq]
    calc
      hs2 (a - q') ≤ 4 * hs2 (a * a - a) := hround
      _ = (2 * Real.sqrt (hs2 (a * a - a))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hs2_nonneg _)]
        norm_num
  have hqstar : star (r * p * r * g) = r * p * r * g := by
    rw [← hqg]
    exact hq1
  refine ⟨q', hq1, hq2, ?_, ?_⟩
  · intro i
    rw [hqg]
    exact (range_orth (q i) r p g (hq i).1 (hr.2.2 i).1 hqstar).1
  have hcomp : (1 - r) * p = (∑ i, q i) * p := by
    congr 1
    dsimp only [r]
    abel
  have hrem : n2 ((1 - r) * p) ≤ ∑ i, n2 (q i * p) := by
    rw [hcomp]
    exact n2_sum_mul q p
  have hdist : n2 (a - p) ≤ 2 * ∑ i, n2 (q i * p) := by
    have h := corner_dist r p hr.1 hr.2.1 h0 h1
    change n2 (a - p) ≤ 2 * n2 ((1 - r) * p) at h
    linarith
  have hdef : n2 (a * a - a) ≤ 3 * n2 (a - p) + n2 (p * p - p) :=
    sq_defect a p (pos_contr_mul_star a ha.1 ha.2).1 (pos_contr_mul_star p h0 h1).2
  have hrev : n2 (q' - a) = n2 (a - q') := by
    have he : q' - a = -(a - q') := by abel
    rw [he, n2_neg]
  calc
    n2 (q' - p) = n2 ((q' - a) + (a - p)) := by congr 1; abel
    _ ≤ n2 (q' - a) + n2 (a - p) := n2_add_le _ _
    _ = n2 (a - q') + n2 (a - p) := by rw [hrev]
    _ ≤ 2 * n2 (a * a - a) + n2 (a - p) := add_le_add hnorm (le_refl _)
    _ ≤ 2 * (3 * n2 (a - p) + n2 (p * p - p)) + n2 (a - p) := by linarith
    _ = 7 * n2 (a - p) + 2 * n2 (p * p - p) := by ring
    _ ≤ 7 * (2 * ∑ i, n2 (q i * p)) + 2 * n2 (p * p - p) := by linarith
    _ = 14 * ∑ i, n2 (q i * p) + 2 * n2 (p * p - p) := by ring

theorem kps_orth_step1 (m : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d : ℕ) [NeZero d] (p : Fin m → Matrix (Fin d) (Fin d) ℂ),
      (∀ i, (p i).PosSemidef ∧ (1 - p i).PosSemidef) → (∀ i, hs2 (p i * p i - p i) ≤ δ) →
      (∀ i j, i ≠ j → hs2 (p i * p j) ≤ δ) →
      ∃ q : Fin m → Matrix (Fin d) (Fin d) ℂ, (∀ i, star (q i) = q i ∧ q i * q i = q i) ∧
        (∀ i j, i ≠ j → q i * q j = 0) ∧ ∀ i, n2 (q i - p i) ≤ η := by
  induction m generalizing η with
  | zero =>
      refine ⟨1, zero_lt_one, ?_⟩
      intro d _ p hp hsquare hcross
      refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
      let s : ℝ := η / (28 * (m : ℝ) + 4)
      have hden : 0 < 28 * (m : ℝ) + 4 := by positivity
      have hs : 0 < s := div_pos hη hden
      have hden1 : (1 : ℝ) ≤ 28 * (m : ℝ) + 4 := by
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      have hsη : s ≤ η := div_le_self hη.le hden1
      obtain ⟨δ₁, hδ₁, hIH⟩ := ih s hs
      refine ⟨min δ₁ (s ^ 2), lt_min hδ₁ (sq_pos_of_pos hs), ?_⟩
      intro d _ p hp hsquare hcross
      obtain ⟨q, hq, hqo, hqdist⟩ := hIH d (fun i => p i.castSucc)
        (fun i => hp i.castSucc)
        (fun i => (hsquare i.castSucc).trans (min_le_left _ _))
        (fun i j hij => (hcross i.castSucc j.castSucc
          (fun h => hij (Fin.castSucc_injective m h))).trans (min_le_left _ _))
      let P : Matrix (Fin d) (Fin d) ℂ := p (Fin.last m)
      have hP0 : P.PosSemidef := (hp (Fin.last m)).1
      have hP1 : (1 - P).PosSemidef := (hp (Fin.last m)).2
      have hPdefect : n2 (P * P - P) ≤ s := by
        unfold n2
        calc
          Real.sqrt (hs2 (P * P - P)) ≤ Real.sqrt (s ^ 2) :=
            Real.sqrt_le_sqrt ((hsquare (Fin.last m)).trans (min_le_right _ _))
          _ = s := Real.sqrt_sq hs.le
      have hqp (i : Fin m) : n2 (q i * P) ≤ 2 * s := by
        have hpP : n2 (p i.castSucc * P) ≤ s := by
          unfold n2
          calc
            Real.sqrt (hs2 (p i.castSucc * P)) ≤ Real.sqrt (s ^ 2) :=
              Real.sqrt_le_sqrt ((hcross i.castSucc (Fin.last m)
                (ne_of_lt (Fin.castSucc_lt_last i))).trans (min_le_right _ _))
            _ = s := Real.sqrt_sq hs.le
        have hmul : n2 ((q i - p i.castSucc) * P) ≤ n2 (q i - p i.castSucc) :=
          n2_mul_right_le _ P (pos_contr_mul_star P hP0 hP1).1
        have heq : q i * P = (q i - p i.castSucc) * P + p i.castSucc * P := by
          rw [sub_mul, sub_add_cancel]
        rw [heq]
        calc
          n2 ((q i - p i.castSucc) * P + p i.castSucc * P) ≤
              n2 ((q i - p i.castSucc) * P) + n2 (p i.castSucc * P) := n2_add_le _ _
          _ ≤ n2 (q i - p i.castSucc) + n2 (p i.castSucc * P) :=
            add_le_add_left hmul (n2 (p i.castSucc * P))
          _ ≤ s + s := add_le_add (hqdist i) hpP
          _ = 2 * s := by ring
      obtain ⟨q', hq'star, hq'proj, hq'orth, hq'dist⟩ := kps_add_step q hq hqo P hP0 hP1
      have hsum : ∑ i, n2 (q i * P) ≤ (m : ℝ) * (2 * s) := by
        calc
          ∑ i, n2 (q i * P) ≤ ∑ _i : Fin m, 2 * s :=
            Finset.sum_le_sum (fun i _ => hqp i)
          _ = (m : ℝ) * (2 * s) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hq'final : n2 (q' - P) ≤ η := by
        calc
          n2 (q' - P) ≤ 14 * ∑ i, n2 (q i * P) + 2 * n2 (P * P - P) := hq'dist
          _ ≤ 14 * ((m : ℝ) * (2 * s)) + 2 * s := by
            exact add_le_add (mul_le_mul_of_nonneg_left hsum (by norm_num))
              (mul_le_mul_of_nonneg_left hPdefect (by norm_num))
          _ = (28 * (m : ℝ) + 2) * s := by ring
          _ ≤ (28 * (m : ℝ) + 4) * s := by
            gcongr
            have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
            linarith
          _ = η := by
            dsimp [s]
            field_simp
      refine ⟨Fin.snoc q q', ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.snoc_last] using And.intro hq'star hq'proj
        · simpa only [Fin.snoc_castSucc] using hq j
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro j
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · intro hij
            exact (hij rfl).elim
          · intro _
            simpa only [Fin.snoc_last, Fin.snoc_castSucc] using
              (show q' * q j' = 0 by
                have h := congrArg star (hq'orth j')
                simpa only [star_mul, star_zero, hq'star, (hq j').1] using h)
        · intro j
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · intro _
            simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hq'orth i'
          · intro hij
            simpa only [Fin.snoc_castSucc] using hqo i' j'
              (fun h => hij (congrArg Fin.castSucc h))
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.snoc_last, P] using hq'final
        · exact (by simpa only [Fin.snoc_castSucc] using (hqdist j).trans hsη)


section

variable {A : Type} [Fintype A]

lemma orth_complement_finset {d : ℕ} {ι : Type*} (s : Finset ι)
    (q : ι → Matrix (Fin d) (Fin d) ℂ)
    (hq : ∀ i, star (q i) = q i ∧ q i * q i = q i) (ho : ∀ i j, i ≠ j → q i * q j = 0) :
    star (1 - ∑ i ∈ s, q i) = 1 - ∑ i ∈ s, q i ∧
      (1 - ∑ i ∈ s, q i) * (1 - ∑ i ∈ s, q i) = 1 - ∑ i ∈ s, q i := by
  classical
  have hstar : star (∑ i ∈ s, q i) = ∑ i ∈ s, q i := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => (hq i).1
  have hqsum (i : ι) (hi : i ∈ s) : q i * (∑ j ∈ s, q j) = q i := by
    rw [Finset.mul_sum]
    calc
      (∑ j ∈ s, q i * q j) = q i * q i := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          exact ho i j hji.symm
        · exact fun h => (h hi).elim
      _ = q i := (hq i).2
  have hsq : (∑ i ∈ s, q i) * (∑ j ∈ s, q j) = ∑ i ∈ s, q i := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => hqsum i hi
  refine ⟨by rw [star_sub, star_one, hstar], ?_⟩
  calc
    (1 - ∑ i ∈ s, q i) * (1 - ∑ i ∈ s, q i) =
        1 - (∑ i ∈ s, q i) - (∑ i ∈ s, q i) + (∑ i ∈ s, q i) * (∑ j ∈ s, q j) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one]
      abel
    _ = 1 - ∑ i ∈ s, q i := by rw [hsq]; abel

theorem pvm_deformation_kps (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d : ℕ) [NeZero d] (a : A → Matrix (Fin d) (Fin d) ℂ),
  (∀ i, (a i).PosSemidef ∧ (1 - a i).PosSemidef) → (∀ i, hs2 (a i * a i - a i) ≤ δ) →
  (∀ i j, i ≠ j → hs2 (a i * a j) ≤ δ) → hs2 (∑ i, a i - 1) ≤ δ →
  ∃ P : A → Matrix (Fin d) (Fin d) ℂ, (∀ i, star (P i) = P i ∧ P i * P i = P i) ∧ ∑ i, P i = 1 ∧
    ∀ i, hs2 (P i - a i) ≤ ε := by
  classical
  let m : ℕ := Fintype.card A
  let e : A ≃ Fin m := Fintype.equivFin A
  let η : ℝ := Real.sqrt ε / ((m : ℝ) + 1)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hden : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hη : 0 < η := div_pos (Real.sqrt_pos.2 hε) hden
  obtain ⟨δ₁, hδ₁, hstep⟩ := kps_orth_step1 m η hη
  refine ⟨min (min δ₁ (ε / ((m : ℝ) + 1) ^ 2)) (1 / 2),
    lt_min (lt_min hδ₁ (div_pos hε (sq_pos_of_pos hden))) (by norm_num), ?_⟩
  intro d _ a ha hsquare hcross hsum
  have hδstep : min (min δ₁ (ε / ((m : ℝ) + 1) ^ 2)) (1 / 2) ≤ δ₁ :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hδeps : min (min δ₁ (ε / ((m : ℝ) + 1) ^ 2)) (1 / 2) ≤
      ε / ((m : ℝ) + 1) ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδhalf : min (min δ₁ (ε / ((m : ℝ) + 1) ^ 2)) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  cases isEmpty_or_nonempty A with
  | inl hA =>
      let := hA
      have hone : hs2 (∑ i, a i - 1) = 1 := by simp [hs2, ntrFin_one]
      rw [hone] at hsum
      linarith
  | inr hA =>
      obtain ⟨i₀⟩ := hA
      let p : Fin m → Matrix (Fin d) (Fin d) ℂ := fun j => a (e.symm j)
      obtain ⟨q, hq, hqo, hqdist⟩ := hstep d p
        (fun i => (ha (e.symm i)))
        (fun i => (hsquare (e.symm i)).trans hδstep)
        (fun i j hij => (hcross (e.symm i) (e.symm j)
          (fun h => hij (e.symm.injective h))).trans hδstep)
      let Q : A → Matrix (Fin d) (Fin d) ℂ := fun i => q (e i)
      have hQ (i : A) : star (Q i) = Q i ∧ Q i * Q i = Q i := hq (e i)
      have hQo (i j : A) (hij : i ≠ j) : Q i * Q j = 0 :=
        hqo (e i) (e j) (fun h => hij (e.injective h))
      have hQdist (i : A) : n2 (Q i - a i) ≤ η := by
        simpa only [Q, p, Equiv.symm_apply_apply] using hqdist (e i)
      have hQdist' (i : A) : n2 (a i - Q i) ≤ η := by
        have he : a i - Q i = -(Q i - a i) := by abel
        rw [he, n2_neg]
        exact hQdist i
      let R : Matrix (Fin d) (Fin d) ℂ := 1 - ∑ i ∈ Finset.univ.erase i₀, Q i
      have hcomp := orth_complement_finset (Finset.univ.erase i₀) Q hQ hQo
      have hR : star R = R ∧ R * R = R := by
        exact hcomp
      let P : A → Matrix (Fin d) (Fin d) ℂ := fun i => if i = i₀ then R else Q i
      have hsum_n2 : n2 (∑ i, a i - 1) ≤ η := by
        unfold n2
        calc
          Real.sqrt (hs2 (∑ i, a i - 1)) ≤ Real.sqrt (ε / ((m : ℝ) + 1) ^ 2) :=
            Real.sqrt_le_sqrt (hsum.trans hδeps)
          _ = Real.sqrt ε / ((m : ℝ) + 1) := by
            rw [Real.sqrt_div hε.le, Real.sqrt_sq hden.le]
          _ = η := rfl
      have herr : ∑ i ∈ Finset.univ.erase i₀, n2 (a i - Q i) ≤ (m : ℝ) * η := by
        have hcard : (Finset.univ.erase i₀).card ≤ m := by
          simpa only [m, Finset.card_univ] using Finset.card_le_univ (Finset.univ.erase i₀)
        calc
          ∑ i ∈ Finset.univ.erase i₀, n2 (a i - Q i) ≤
              ∑ _i ∈ Finset.univ.erase i₀, η := Finset.sum_le_sum (fun i _ => hQdist' i)
          _ = ((Finset.univ.erase i₀).card : ℝ) * η := by
            simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (m : ℝ) * η := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hη.le
      have hdecomp : P i₀ - a i₀ = (1 - ∑ i, a i) +
          ∑ i ∈ Finset.univ.erase i₀, (a i - Q i) := by
        have hsplit := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)
        simp only [P, ite_eq_left rfl, R, Finset.sum_sub_distrib]
        rw [← hsplit]
        abel
      have hlast : n2 (P i₀ - a i₀) ≤ Real.sqrt ε := by
        rw [hdecomp]
        have hneg : 1 - ∑ i, a i = -(∑ i, a i - 1) := by abel
        rw [hneg]
        have htri : n2 (∑ i ∈ Finset.univ.erase i₀, (a i - Q i)) ≤
            ∑ i ∈ Finset.univ.erase i₀, n2 (a i - Q i) :=
          n2_sum_le (Finset.univ.erase i₀) (fun i => a i - Q i)
        have hadd := n2_add_le (1 - ∑ i, a i)
          (∑ i ∈ Finset.univ.erase i₀, (a i - Q i))
        rw [hneg, n2_neg] at hadd
        have hηeq : ((m : ℝ) + 1) * η = Real.sqrt ε := by
          dsimp only [η]
          field_simp
        linarith [hadd, htri, hsum_n2, herr, hηeq]
      have hclose (i : A) (h : n2 (P i - a i) ≤ Real.sqrt ε) : hs2 (P i - a i) ≤ ε := by
        rw [← n2_sq]
        calc
          n2 (P i - a i) ^ 2 ≤ Real.sqrt ε ^ 2 :=
            (sq_le_sq₀ (n2_nonneg _) (Real.sqrt_nonneg _)).mpr h
          _ = ε := Real.sq_sqrt hε.le
      refine ⟨P, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i = i₀
        · subst i
          simpa only [P, ite_eq_left rfl] using hR
        · simpa only [P, ite_eq_right hi] using hQ i
      · rw [← Finset.add_sum_erase Finset.univ P (Finset.mem_univ i₀)]
        have hPQ : (∑ i ∈ Finset.univ.erase i₀, P i) = ∑ i ∈ Finset.univ.erase i₀, Q i := by
          apply Finset.sum_congr rfl
          intro i hi
          exact ite_eq_right (Finset.ne_of_mem_erase hi)
        simp only [P, ite_eq_left rfl]
        rw [hPQ]
        dsimp only [R]
        abel
      · intro i
        by_cases hi : i = i₀
        · subst i
          exact hclose i₀ hlast
        · apply hclose i
          have hηle : η ≤ Real.sqrt ε := by
            exact div_le_self (Real.sqrt_nonneg ε) (by linarith)
          have hPi : n2 (P i - a i) ≤ η := by
            simpa only [P, ite_eq_right hi] using hQdist i
          exact hPi.trans hηle

end

end


-- blueprint thm:pvm-deformation
open scoped MatrixOrder in
/-- Positive contractions that are approximate projections and approximately sum to one are
approximately orthogonal: `tr(a_i a_j) ≤ tr(a_i (∑ a - a_i)) ≤ 2 √δ` and `‖a_i a_j‖₂² ≤ tr(a_i a_j)`
(uses `a_j² ≤ a_j`). Here `δ` is chosen from `ε` and not from `d`. -/
theorem approx_orthogonal_of_sum (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d : ℕ) [NeZero d] (a : A → Matrix (Fin d) (Fin d) ℂ),
      (∀ i, (a i).PosSemidef ∧ (1 - a i).PosSemidef) →
      (∀ i, hs2 (a i * a i - a i) ≤ δ) → hs2 (∑ i, a i - 1) ≤ δ →
      ∀ i j, i ≠ j → hs2 (a i * a j) ≤ ε := by
  classical
  refine ⟨ε ^ 2 / 4, by positivity, ?_⟩
  intro d _ a hpos happ hsum i j hij
  let s : Matrix (Fin d) (Fin d) ℂ := ∑ k, a k
  have hδ : 0 ≤ ε ^ 2 / 4 := by positivity
  have hai : star (a i) = a i := by
    exact (hpos i).1.isHermitian.star_eq
  have haj : star (a j) = a j := by
    exact (hpos j).1.isHermitian.star_eq
  have hajh : (a j)ᴴ = a j := (hpos j).1.isHermitian

  have hstep1 : hs2 (a i * a j) ≤ (ntrFin (a i * a j * a j)).re := by
    have hp := (pos_contr_sub_sq_posSemidef (a i) (hpos i).1 (hpos i).2).conjTranspose_mul_mul_same
      (a j)
    have hp' : (a j * a i * a j - star (a i * a j) * (a i * a j)).PosSemidef := by
      convert hp using 1
      simp only [star_mul, hai, haj, hajh]
      noncomm_ring
    have hle := ntr_re_le_of_sub_posSemidef _ _ hp'
    rw [ntr_mul_cycle3] at hle
    exact hle

  have hstep2 : (ntrFin (a i * a j * a j)).re ≤ (ntrFin (a i * a j)).re := by
    have hp := (pos_contr_sub_sq_posSemidef (a j) (hpos j).1 (hpos j).2).conjTranspose_mul_mul_same
      (CFC.sqrt (a i))
    have h0 := ntr_re_nonneg_of_posSemidef _ hp
    rw [ntr_sqrt_conj _ _ (hpos i).1] at h0
    have he : a i * (a j - a j * a j) = a i * a j - a i * a j * a j := by
      noncomm_ring
    rw [he, ntrFin_sub] at h0
    simpa only [Complex.sub_re, sub_nonneg] using h0

  have hrem : (s - a i - a j).PosSemidef := by
    have hr : (∑ k ∈ (Finset.univ.erase i).erase j, a k).PosSemidef :=
      Matrix.posSemidef_sum _ fun k _ => (hpos k).1
    convert hr using 1
    have hi : i ∈ (Finset.univ : Finset A) := Finset.mem_univ i
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    dsimp only [s]
    rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ _ hj]
    abel

  have hstep3 : (ntrFin (a i * a j)).re ≤ (ntrFin (a i * (s - a i))).re := by
    have hp := hrem.conjTranspose_mul_mul_same (CFC.sqrt (a i))
    have h0 := ntr_re_nonneg_of_posSemidef _ hp
    rw [ntr_sqrt_conj _ _ (hpos i).1] at h0
    have he : a i * (s - a i - a j) = a i * (s - a i) - a i * a j := by
      noncomm_ring
    rw [he, ntrFin_sub] at h0
    simpa only [Complex.sub_re, sub_nonneg] using h0

  have hdecomp : (ntrFin (a i * (s - a i))).re =
      (ntrFin (a i * (s - 1))).re + (ntrFin (a i * (1 - a i))).re := by
    have he : s - a i = (s - 1) + (1 - a i) := by abel
    rw [he, mul_add, ntrFin_add, Complex.add_re]

  have herr1 : (ntrFin (a i * (s - 1))).re ≤ Real.sqrt (ε ^ 2 / 4) := by
    calc
      (ntrFin (a i * (s - 1))).re ≤ |((ntrFin (a i * (s - 1))).re)| := le_abs_self _
      _ ≤ ‖ntrFin (a i * (s - 1))‖ := Complex.abs_re_le_norm _
      _ ≤ Real.sqrt (ε ^ 2 / 4) :=
        ntr_self_mul_le_sqrt hδ (a i) (s - 1) hai
          (hs2_pos_contr_le_one (a i) (hpos i).1 (hpos i).2) hsum

  have herr2 : (ntrFin (a i * (1 - a i))).re ≤ Real.sqrt (ε ^ 2 / 4) :=
    ntr_self_one_sub_le hδ (a i) (happ i)

  have hroot : Real.sqrt (ε ^ 2 / 4) = ε / 2 := by
    rw [show ε ^ 2 / 4 = (ε / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  change hs2 (a i * a j) ≤ ε
  dsimp only [s] at hdecomp hstep3 herr1
  rw [hroot] at herr1 herr2
  linarith

-- blueprint thm:pvm-deformation
/-- Deformation of an approximate projective measurement, the form used by `ApproxMatricial`
(a corollary of `pvm_deformation_kps` and `approx_orthogonal_of_sum`): near-orthogonality is not
assumed, it follows from the sum condition. -/
theorem pvm_deformation (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d : ℕ) [NeZero d] (a : A → Matrix (Fin d) (Fin d) ℂ),
      (∀ i, (a i).PosSemidef ∧ (1 - a i).PosSemidef) →
      (∀ i, hs2 (a i * a i - a i) ≤ δ) → hs2 (∑ i, a i - 1) ≤ δ →
      ∃ P : A → Matrix (Fin d) (Fin d) ℂ,
        (∀ i, star (P i) = P i ∧ P i * P i = P i) ∧ ∑ i, P i = 1 ∧ ∀ i, hs2 (P i - a i) ≤ ε := by
  obtain ⟨δ', hδ', Hk⟩ := pvm_deformation_kps (A := A) ε hε
  obtain ⟨δ'', hδ'', Ho⟩ := approx_orthogonal_of_sum (A := A) δ' hδ'
  refine ⟨min δ' δ'', lt_min hδ' hδ'', fun d _ a hpsd hap hsum => ?_⟩
  exact Hk d a hpsd (fun i => (hap i).trans (min_le_left _ _))
    (fun i j hij => Ho d a hpsd (fun i => (hap i).trans (min_le_right _ _))
      (hsum.trans (min_le_right _ _)) i j hij) (hsum.trans (min_le_left _ _))

end Matrix

section Trace

variable {X A : Type} [Fintype X] [Fintype A]

/-- A tracial state `τ` on the universal algebra is *approximately matricial on pairs* when, for all
`ε, δ > 0`, some matrix tuple of positive contractions is a `δ`-approximate projective measurement
in `‖·‖₂²` and matches the two-letter moments of `τ` up to `ε`. Every trace that factors through
`R^ω` is of this form. -/
def ApproxMatricial (U : UniversalPVM X A) (τ : TracialState U.alg) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ (d : ℕ) (_ : NeZero d) (a : X → A → Matrix (Fin d) (Fin d) ℂ),
    (∀ x i, (a x i).PosSemidef ∧ (1 - a x i).PosSemidef) ∧
    (∀ x i, hs2 (a x i * a x i - a x i) ≤ δ) ∧
    (∀ x, hs2 (∑ i, a x i - 1) ≤ δ) ∧
    ∀ x y i j, ‖τ (U.P.M x i * U.P.M y j) - ntrFin (a x i * a y j)‖ ≤ ε

-- blueprint thm:approx-matricial-cqa
/-- **Correlation of an approximately matricial trace**, in sequence form. The correlation of an
approximately matricial tracial state on the universal algebra lies in `C_qa`. -/
theorem correlation_mem_Cqa_of_approxMatricial (U : UniversalPVM X A) (τ : TracialState U.alg)
    (h : ApproxMatricial U τ) :
    (fun (x y : X) (a b : A) => (τ (U.P.M x a * U.P.M y b)).re) ∈ Cqa X X A A := by
  classical
  unfold Cqa
  rw [Metric.mem_closure_iff]
  intro η hη
  set s : ℝ := min 1 (η / 8) with hsdef
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs8 : s ≤ η / 8 := min_le_right _ _
  obtain ⟨δ, hδ, Hd⟩ := pvm_deformation (A := A) (s ^ 2) (by positivity)
  obtain ⟨d, hd, a, hpsd, happ, hsum, hmom⟩ := h (η / 2) δ (by positivity) hδ
  have := hd
  choose P hP using fun x => Hd d (a x) (fun i => hpsd x i) (happ x) (hsum x)
  let PM : ProjectiveMeasurement X A (Matrix (Fin d) (Fin d) ℂ) :=
    ⟨P, fun x i => ((hP x).1 i).1, fun x i => ((hP x).1 i).2, fun x => (hP x).2.1⟩
  refine ⟨_, ntr_correlation_mem_Cq d PM, ?_⟩
  rw [dist_pi_lt_iff hη]; intro x
  rw [dist_pi_lt_iff hη]; intro y
  rw [dist_pi_lt_iff hη]; intro i
  rw [dist_pi_lt_iff hη]; intro j
  rw [Real.dist_eq, ← Complex.sub_re]
  have hcl : ‖ntrFin (P x i * P y j) - ntrFin (a x i * a y j)‖ ≤ 2 * s + s ^ 2 :=
    ntr_mul_sub_le (P x i) (a x i) (P y j) (a y j) ((hP x).1 i).1 ((hP x).1 i).2 ((hP y).1 j).1
      ((hP y).1 j).2 (hpsd x i).1.1 (hpsd y j).1.1 hs0.le ((hP x).2.2 i) ((hP y).2.2 j)
  have hm := hmom x y i j
  calc |(τ (U.P.M x i * U.P.M y j) - ntrFin (P x i * P y j)).re|
      ≤ ‖τ (U.P.M x i * U.P.M y j) - ntrFin (P x i * P y j)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖τ (U.P.M x i * U.P.M y j) - ntrFin (a x i * a y j)‖ +
          ‖ntrFin (P x i * P y j) - ntrFin (a x i * a y j)‖ := by
        have : τ (U.P.M x i * U.P.M y j) - ntrFin (P x i * P y j) =
          (τ (U.P.M x i * U.P.M y j) - ntrFin (a x i * a y j)) -
            (ntrFin (P x i * P y j) - ntrFin (a x i * a y j)) := by ring
        rw [this]; exact norm_sub_le _ _
    _ < η := by nlinarith

end Trace

end NonmatricialTrace.KPS

end
