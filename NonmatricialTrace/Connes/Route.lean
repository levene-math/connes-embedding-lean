/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module

public import Mathlib
public import NonmatricialTrace.Solution
public import NonmatricialTrace.Connes.Statement

@[expose] public section

/-!
The route from the failure of the matricial moment property (`Challenge.not_all_matricial`) to the
von Neumann algebraic statement `exists_II1_factor_not_embeddable`, up to the route-specific step.

There is no `sorry`; `extreme_gns_factor` is proved. The route-specific step is the Prop
`MatricialOfTracialEmbedding` in `Connes/Core.lean`, which also holds the assembly. The plan is in
Section 6 of the blueprint.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NonmatricialTrace.Connes

open Filter Topology NonmatricialTrace.Challenge
open scoped ComplexOrder InnerProductSpace

/-- The tracial states of `B`, as a set of linear functionals. -/
def tracialStates (B : Type) [CStarAlgebra B] : Set (B →ₗ[ℂ] ℂ) :=
  {φ | (∀ m : B, 0 ≤ φ (star m * m)) ∧ φ 1 = 1 ∧ ∀ m n : B, φ (m * n) = φ (n * m)}

/-- routine: a tracial state is unital. -/
theorem map_one_of_mem_tracialStates {B : Type} [CStarAlgebra B] (φ : B →ₗ[ℂ] ℂ)
    (h : φ ∈ tracialStates B) : φ 1 = 1 := by
  exact h.2.1

/-- A finite factor: a von Neumann algebra with a faithful normal tracial state and trivial centre.
It is a II_1 factor exactly when it is infinite dimensional. -/
structure IsFiniteFactor {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℂ) : Prop where
  map_one : τ 1 = 1
  map_add : ∀ a b, τ (a + b) = τ a + τ b
  map_smul : ∀ (c : ℂ) (a : M.toStarSubalgebra), τ (c • a) = c * τ a
  trace : ∀ a b, τ (a * b) = τ (b * a)
  nonneg : ∀ a, 0 ≤ τ (star a * a)
  faithful : ∀ a, τ (star a * a) = 0 → a = 0
  normal : ∃ ξ : ℕ → H, Summable (fun k => ‖ξ k‖ ^ 2) ∧
    ∀ a : M.toStarSubalgebra, HasSum (fun k => ⟪ξ k, (a : H →L[ℂ] H) (ξ k)⟫_ℂ) (τ a)
  factor : ∀ z : H →L[ℂ] H, z ∈ M → (∀ a : M.toStarSubalgebra,
    z * (a : H →L[ℂ] H) = (a : H →L[ℂ] H) * z) → ∃ c : ℂ, z = c • 1

theorem IsFiniteFactor.isII₁Factor {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra → ℂ}
    (h : IsFiniteFactor M τ) (hinf : ¬ FiniteDimensional ℂ M.toStarSubalgebra) :
    IsII₁Factor M τ :=
  { h with infinite := hinf }

lemma w_wordEval_map {B : Type} [CStarAlgebra B] (S : StarSubalgebra ℂ B)
    {m : ℕ} (e : Fin m → S) (w : List (Challenge.Letter m)) :
    S.subtype (Challenge.wordEval e w) =
      Challenge.wordEval (fun i => S.subtype (e i)) w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    simp only [Challenge.wordEval, map_mul, ih]
    split <;> simp

/-- routine: Step 0. A non-matricial tracial state can be taken on a separable C*-algebra. -/
theorem exists_separable_not_matricial :
    ∃ (B : Type) (_ : CStarAlgebra B) (_ : TopologicalSpace.SeparableSpace B)
      (τ : TracialState B) (m : ℕ) (e : Fin m → B), ¬ IsMatricial τ.τ e := by
  obtain ⟨m, B, _, τ, e, hτ⟩ := Challenge.exists_nonmatricial_tracial_state
  let S₀ : StarSubalgebra ℂ B := StarAlgebra.adjoin ℂ (Set.range e)
  let S : StarSubalgebra ℂ B := S₀.topologicalClosure
  let : IsClosed (S : Set B) := StarSubalgebra.isClosed_topologicalClosure S₀
  let t : Set B := Set.range e ∪ star (Set.range e)
  have ht : t.Finite := by
    exact (Set.finite_range e).union (Set.finite_range e).star
  have hcount : (Submonoid.closure t : Set B).Countable := by
    let : Countable t := ht.countable.to_subtype
    rw [show (Submonoid.closure t : Set B) =
      Set.range (FreeMonoid.lift ((↑) : t → B)) by
        rw [Submonoid.closure_eq_mrange, MonoidHom.coe_mrange]]
    exact Set.countable_range _
  have hspan : TopologicalSpace.IsSeparable
      (Submodule.span ℂ (Submonoid.closure t : Set B) : Set B) :=
    TopologicalSpace.IsSeparable.span (R := ℂ) (M := B)
      (s := (Submonoid.closure t : Set B)) hcount.isSeparable
  have hS : TopologicalSpace.IsSeparable (S₀ : Set B) := by
    change TopologicalSpace.IsSeparable
      ((StarAlgebra.adjoin ℂ (Set.range e)).toSubalgebra.toSubmodule : Set B)
    rw [StarAlgebra.adjoin_eq_span]
    exact hspan
  have hsep : TopologicalSpace.SeparableSpace S := hS.closure.separableSpace
  have heS : ∀ i, e i ∈ S := fun i =>
    StarSubalgebra.le_topologicalClosure S₀
      (StarAlgebra.subset_adjoin ℂ (Set.range e) ⟨i, rfl⟩)
  let eS : Fin m → S := fun i => ⟨e i, heS i⟩
  let τS : TracialState S :=
    { τ := τ.τ.comp S.subtype.toLinearMap
      nonneg := fun x => τ.nonneg (x : B)
      map_one := τ.map_one
      map_mul_comm := fun x y => τ.map_mul_comm (x : B) (y : B) }
  refine ⟨S, inferInstance, hsep, τS, m, eS, ?_⟩
  rintro ⟨ω, d, y, hd, hy⟩
  apply hτ
  refine ⟨ω, d, y, hd, fun w => ?_⟩
  have hw := hy w
  change Tendsto (fun i => Challenge.ntr (Challenge.wordEval (y i) w)) (ω : Filter ℕ)
    (𝓝 (τ.τ (S.subtype (Challenge.wordEval eS w)))) at hw
  rw [w_wordEval_map] at hw
  exact hw

/-- Matricial moments are equivalent to approximations on every finite set of words. -/
theorem w_exists_extreme_not_matricial_s1 {B : Type} [CStarAlgebra B] {m : ℕ}
    (φ : B →ₗ[ℂ] ℂ) (e : Fin m → B) :
    IsMatricial φ e ↔
      ∀ (ε : ℝ), 0 < ε → ∀ s : Finset (List (NonmatricialTrace.Challenge.Letter m)),
        ∃ (d : ℕ) (y : Fin m → Matrix (Fin d) (Fin d) ℂ), 0 < d ∧
          ∀ w ∈ s, ‖ntr (NonmatricialTrace.Challenge.wordEval y w) -
            φ (NonmatricialTrace.Challenge.wordEval e w)‖ < ε := by
  classical
  constructor
  · rintro ⟨ω, d, y, hd, hlim⟩ ε hε s
    have hev : ∀ᶠ i in (ω : Filter ℕ), ∀ w ∈ s,
        ‖ntr (NonmatricialTrace.Challenge.wordEval (y i) w) -
          φ (NonmatricialTrace.Challenge.wordEval e w)‖ < ε := by
      apply s.eventually_all.mpr
      intro w hw
      simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp (hlim w) ε hε)
    obtain ⟨i, hi⟩ := hev.exists
    exact ⟨d i, y i, hd i, hi⟩
  · intro hfin
    obtain ⟨W, hW⟩ := exists_surjective_nat
      (List (NonmatricialTrace.Challenge.Letter m))
    have hex (i : ℕ) : ∃ (d : ℕ) (y : Fin m → Matrix (Fin d) (Fin d) ℂ),
        0 < d ∧ ∀ w ∈ (Finset.range (i + 1)).image W,
          ‖ntr (NonmatricialTrace.Challenge.wordEval y w) -
            φ (NonmatricialTrace.Challenge.wordEval e w)‖ < 1 / ((i : ℝ) + 1) :=
      hfin (1 / ((i : ℝ) + 1)) (by positivity) ((Finset.range (i + 1)).image W)
    choose d y hd hy using hex
    refine ⟨Filter.hyperfilter ℕ, d, y, hd, fun w => ?_⟩
    obtain ⟨n, rfl⟩ := hW w
    have hlim : Tendsto (fun i => ntr (NonmatricialTrace.Challenge.wordEval (y i) (W n)))
        atTop (𝓝 (φ (NonmatricialTrace.Challenge.wordEval e (W n)))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (g := fun i : ℕ => 1 / ((i : ℝ) + 1))
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
      · filter_upwards [eventually_ge_atTop n] with i hi
        exact (hy i (W n) (by
          simp only [Finset.mem_image, Finset.mem_range]
          exact ⟨n, Nat.lt_succ_of_le hi, rfl⟩)).le
      · simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact hlim.mono_left Nat.hyperfilter_le_atTop

/-- The tracial states with matricial moments form a convex set. -/
lemma w_exists_extreme_not_matricial_s2_reindex_wordEval {m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (a : ι ≃ κ)
    (y : Fin m → Matrix ι ι ℂ) (w : List (Challenge.Letter m)) :
    Challenge.wordEval (fun j => Matrix.reindexAlgEquiv ℂ ℂ a (y j)) w =
      Matrix.reindexAlgEquiv ℂ ℂ a (Challenge.wordEval y w) := by
  induction w with
  | nil => simp [Challenge.wordEval]
  | cons l w ih =>
      simp only [Challenge.wordEval, map_mul, ih]
      split_ifs with h
      · ext i j
        simp [Matrix.mul_apply, Matrix.star_apply]
      · simp

lemma w_exists_extreme_not_matricial_s2_trace_reindex {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (a : ι ≃ κ) (A : Matrix ι ι ℂ) :
    (Matrix.reindexAlgEquiv ℂ ℂ a A).trace = A.trace := by
  simp only [Matrix.coe_reindexAlgEquiv, Matrix.trace, Matrix.diag, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  exact Equiv.sum_comp a.symm (fun i => A i i)

lemma w_exists_extreme_not_matricial_s2_ntr_reindex {n N : ℕ} (a : Fin n ≃ Fin N) (A : Matrix (Fin n) (Fin n) ℂ) :
    Challenge.ntr (Matrix.reindexAlgEquiv ℂ ℂ a A) = Challenge.ntr A := by
  have hnN : n = N := by simpa using Fintype.card_congr a
  subst N
  simp only [Challenge.ntr, w_exists_extreme_not_matricial_s2_trace_reindex]

lemma w_exists_extreme_not_matricial_s2_blockDiagonal_one {ι κ : Type} [DecidableEq ι] [DecidableEq κ] :
    Matrix.blockDiagonal (fun _ : κ => (1 : Matrix ι ι ℂ)) = 1 :=
  Matrix.blockDiagonal_one

lemma w_exists_extreme_not_matricial_s2_blockDiagonal_star {ι κ : Type} [DecidableEq κ]
    (M : κ → Matrix ι ι ℂ) :
    star (Matrix.blockDiagonal M) = Matrix.blockDiagonal (fun k => star (M k)) :=
  Matrix.blockDiagonal_conjTranspose M

/-- Repeat a matrix in `q` diagonal blocks. -/
def w_exists_extreme_not_matricial_s2_repeat (m d q : ℕ) (y : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    Fin m → Matrix (Fin (d * q)) (Fin (d * q)) ℂ :=
  fun j => Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv
    (Matrix.blockDiagonal (fun _ : Fin q => y j))

lemma w_exists_extreme_not_matricial_s2_repeat_wordEval {m d q : ℕ} (y : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (w : List (Challenge.Letter m)) :
    Challenge.wordEval (w_exists_extreme_not_matricial_s2_repeat m d q y) w =
      Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv
        (Matrix.blockDiagonal (fun _ : Fin q => Challenge.wordEval y w)) := by
  calc
    Challenge.wordEval (w_exists_extreme_not_matricial_s2_repeat m d q y) w =
        Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv
          (Challenge.wordEval (fun j => Matrix.blockDiagonal (fun _ : Fin q => y j)) w) :=
      w_exists_extreme_not_matricial_s2_reindex_wordEval (finProdFinEquiv : (Fin d × Fin q) ≃ Fin (d * q))
        (fun j => Matrix.blockDiagonal (fun _ : Fin q => y j)) w
    _ = Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv
        (Matrix.blockDiagonal (fun _ : Fin q => Challenge.wordEval y w)) := by
      congr 1
      induction w with
      | nil => simp only [Challenge.wordEval, w_exists_extreme_not_matricial_s2_blockDiagonal_one]
      | cons l w ih =>
          simp only [Challenge.wordEval]
          split_ifs <;>
            simp [← Matrix.blockDiagonal_mul, ih, w_exists_extreme_not_matricial_s2_blockDiagonal_star]

lemma w_exists_extreme_not_matricial_s2_ntr_repeat {d q : ℕ} (hq : 0 < q) (A : Matrix (Fin d) (Fin d) ℂ) :
    Challenge.ntr (Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv
      (Matrix.blockDiagonal (fun _ : Fin q => A))) = Challenge.ntr A := by
  change ((d * q : ℕ) : ℂ)⁻¹ *
      (Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv
        (Matrix.blockDiagonal (fun _ : Fin q => A))).trace = (d : ℂ)⁻¹ * A.trace
  have htr : (Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv
      (Matrix.blockDiagonal (fun _ : Fin q => A))).trace =
      (Matrix.blockDiagonal (fun _ : Fin q => A)).trace :=
    w_exists_extreme_not_matricial_s2_trace_reindex (finProdFinEquiv : (Fin d × Fin q) ≃ Fin (d * q))
      (Matrix.blockDiagonal (fun _ : Fin q => A))
  rw [htr, Matrix.trace_blockDiagonal]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  push_cast
  rw [mul_inv_rev]
  calc
    (q : ℂ)⁻¹ * (d : ℂ)⁻¹ * ((q : ℂ) * A.trace) =
        ((q : ℂ)⁻¹ * (q : ℂ)) * ((d : ℂ)⁻¹ * A.trace) := by ring
    _ = (d : ℂ)⁻¹ * A.trace := by rw [inv_mul_cancel₀ hq', one_mul]

/-- Mix two same-sized matrix tuples in a block diagonal with `p` and `q-p` repetitions. -/
def w_exists_extreme_not_matricial_s2_mix (m d p q : ℕ) (y₁ y₂ : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    Fin m → Matrix (Fin (d * (p + (q - p)))) (Fin (d * (p + (q - p)))) ℂ :=
  fun j => Matrix.reindexAlgEquiv ℂ ℂ
    (((Equiv.refl (Fin d)).prodCongr finSumFinEquiv).trans finProdFinEquiv)
    (Matrix.blockDiagonal (Sum.elim (fun _ : Fin p => y₁ j) (fun _ : Fin (q - p) => y₂ j)))

lemma w_exists_extreme_not_matricial_s2_mix_wordEval {m d p q : ℕ} (y₁ y₂ : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (w : List (Challenge.Letter m)) :
    Challenge.wordEval (w_exists_extreme_not_matricial_s2_mix m d p q y₁ y₂) w =
      Matrix.reindexAlgEquiv ℂ ℂ
        (((Equiv.refl (Fin d)).prodCongr finSumFinEquiv).trans finProdFinEquiv)
        (Matrix.blockDiagonal (Sum.elim (fun _ : Fin p => Challenge.wordEval y₁ w)
          (fun _ : Fin (q - p) => Challenge.wordEval y₂ w))) := by
  calc
    Challenge.wordEval (w_exists_extreme_not_matricial_s2_mix m d p q y₁ y₂) w =
        Matrix.reindexAlgEquiv ℂ ℂ
          (((Equiv.refl (Fin d)).prodCongr finSumFinEquiv).trans finProdFinEquiv)
          (Challenge.wordEval (fun j => Matrix.blockDiagonal
            (Sum.elim (fun _ : Fin p => y₁ j) (fun _ : Fin (q - p) => y₂ j))) w) :=
      w_exists_extreme_not_matricial_s2_reindex_wordEval
        ((((Equiv.refl (Fin d)).prodCongr finSumFinEquiv).trans finProdFinEquiv) :
          (Fin d × (Fin p ⊕ Fin (q - p))) ≃ Fin (d * (p + (q - p))))
        (fun j => Matrix.blockDiagonal
          (Sum.elim (fun _ : Fin p => y₁ j) (fun _ : Fin (q - p) => y₂ j))) w
    _ = Matrix.reindexAlgEquiv ℂ ℂ
        (((Equiv.refl (Fin d)).prodCongr finSumFinEquiv).trans finProdFinEquiv)
        (Matrix.blockDiagonal (Sum.elim (fun _ : Fin p => Challenge.wordEval y₁ w)
          (fun _ : Fin (q - p) => Challenge.wordEval y₂ w))) := by
      congr 1
      induction w with
      | nil =>
          simp only [Challenge.wordEval]
          rw [← w_exists_extreme_not_matricial_s2_blockDiagonal_one (ι := Fin d) (κ := Fin p ⊕ Fin (q - p))]
          congr 1
          funext k
          cases k <;> rfl
      | cons l w ih =>
          simp only [Challenge.wordEval]
          split_ifs <;>
            simp only [w_exists_extreme_not_matricial_s2_blockDiagonal_star, ← Matrix.blockDiagonal_mul, ih]
          · congr 1
            funext k
            cases k <;> rfl
          · congr 1
            funext k
            cases k <;> rfl

lemma w_exists_extreme_not_matricial_s2_ntr_mix {d p q : ℕ} (A₁ A₂ : Matrix (Fin d) (Fin d) ℂ) :
    Challenge.ntr (Matrix.reindexAlgEquiv ℂ ℂ
      (((Equiv.refl (Fin d)).prodCongr finSumFinEquiv).trans finProdFinEquiv)
      (Matrix.blockDiagonal (Sum.elim (fun _ : Fin p => A₁) (fun _ : Fin (q - p) => A₂)))) =
      (p : ℂ) / (p + (q - p) : ℕ) * Challenge.ntr A₁ +
        ((q - p : ℕ) : ℂ) / (p + (q - p) : ℕ) * Challenge.ntr A₂ := by
  have htr : (Matrix.reindexAlgEquiv ℂ ℂ
      (((Equiv.refl (Fin d)).prodCongr finSumFinEquiv).trans finProdFinEquiv)
      (Matrix.blockDiagonal (Sum.elim (fun _ : Fin p => A₁)
        (fun _ : Fin (q - p) => A₂)))).trace =
      (Matrix.blockDiagonal (Sum.elim (fun _ : Fin p => A₁)
        (fun _ : Fin (q - p) => A₂))).trace :=
    w_exists_extreme_not_matricial_s2_trace_reindex
      ((((Equiv.refl (Fin d)).prodCongr finSumFinEquiv).trans finProdFinEquiv) :
        (Fin d × (Fin p ⊕ Fin (q - p))) ≃ Fin (d * (p + (q - p))))
      (Matrix.blockDiagonal (Sum.elim (fun _ : Fin p => A₁)
        (fun _ : Fin (q - p) => A₂)))
  simp only [Challenge.ntr, htr, Matrix.trace_blockDiagonal, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  by_cases hd : d = 0
  · subst d
    simp
  · field_simp [hd]

def w_exists_extreme_not_matricial_s2_FinitelyMatricial {B : Type} [CStarAlgebra B] {m : ℕ}
    (φ : B →ₗ[ℂ] ℂ) (e : Fin m → B) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ s : Finset (List (Challenge.Letter m)),
    ∃ (d : ℕ) (y : Fin m → Matrix (Fin d) (Fin d) ℂ), 0 < d ∧
      ∀ w ∈ s, ‖Challenge.ntr (Challenge.wordEval y w) -
        φ (Challenge.wordEval e w)‖ < ε

lemma w_exists_extreme_not_matricial_s2_finitelyMatricial_of_isMatricial {B : Type} [CStarAlgebra B] {m : ℕ}
    {φ : B →ₗ[ℂ] ℂ} {e : Fin m → B} (h : IsMatricial φ e) :
    w_exists_extreme_not_matricial_s2_FinitelyMatricial φ e := by
  obtain ⟨ω, d, y, hd, hlim⟩ := h
  intro ε hε s
  have he : ∀ᶠ i in (ω : Filter ℕ), ∀ w ∈ s,
      ‖Challenge.ntr (Challenge.wordEval (y i) w) - φ (Challenge.wordEval e w)‖ < ε := by
    rw [s.eventually_all]
    intro w _
    have ht : Tendsto (fun i => ‖Challenge.ntr (Challenge.wordEval (y i) w) -
        φ (Challenge.wordEval e w)‖) (ω : Filter ℕ) (𝓝 0) := by
      have hnorm := ((hlim w).sub_const (φ (Challenge.wordEval e w))).norm
      simpa using hnorm
    exact ht.eventually (Iio_mem_nhds hε)
  obtain ⟨i, hi⟩ := he.exists
  exact ⟨d i, y i, hd i, hi⟩

lemma w_exists_extreme_not_matricial_s2_isMatricial_of_finitelyMatricial {B : Type} [CStarAlgebra B] {m : ℕ}
    {φ : B →ₗ[ℂ] ℂ} {e : Fin m → B} (h : w_exists_extreme_not_matricial_s2_FinitelyMatricial φ e) :
    IsMatricial φ e := by
  classical
  let W : ℕ → List (Challenge.Letter m) := fun n => (Encodable.decode n).getD []
  have hW : Function.Surjective W := Encodable.surjective_decode_getD _ []
  have happ : ∀ N : ℕ, ∃ (d : ℕ) (y : Fin m → Matrix (Fin d) (Fin d) ℂ), 0 < d ∧
      ∀ w ∈ (Finset.range (N + 1)).image W, ‖Challenge.ntr (Challenge.wordEval y w) -
        φ (Challenge.wordEval e w)‖ < 1 / (N + 1 : ℝ) :=
    fun N => h (1 / (N + 1 : ℝ)) (by positivity) ((Finset.range (N + 1)).image W)
  choose d y hd hy using happ
  refine ⟨hyperfilter ℕ, d, y, hd, fun w => ?_⟩
  obtain ⟨k, rfl⟩ := hW w
  apply Filter.Tendsto.mono_left ?_ Nat.hyperfilter_le_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (ε⁻¹ : ℝ)
  refine ⟨max k N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hkn : k < n + 1 := by omega
  have hNn : N ≤ n + 1 := by omega
  have hw := hy n (W k) (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hkn, rfl⟩)
  have hNle : (N : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hNn
  have hn : ε⁻¹ < (n + 1 : ℝ) := hN.trans_le hNle
  have hmul : (1 : ℝ) < ε * (n + 1 : ℝ) := by
    calc
      1 = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
      _ < ε * (n + 1 : ℝ) := mul_lt_mul_of_pos_left hn hε
  calc
    ‖Challenge.ntr (Challenge.wordEval (y n) (W k)) -
        φ (Challenge.wordEval e (W k))‖ < 1 / (n + 1 : ℝ) := by
          exact_mod_cast hw
    _ < ε := (div_lt_iff₀ (by positivity)).2 (by simpa [mul_comm] using hmul)

lemma w_exists_extreme_not_matricial_s2_finitelyMatricial_convex {B : Type} [CStarAlgebra B] {m : ℕ} (e : Fin m → B) :
    Convex ℝ {φ : B →ₗ[ℂ] ℂ | w_exists_extreme_not_matricial_s2_FinitelyMatricial φ e} := by
  classical
  intro φ hφ ψ hψ t u ht0 hu0 htu
  replace hu0 : 0 ≤ 1 - t := by linarith
  have hu : u = 1 - t := by linarith
  subst u
  change w_exists_extreme_not_matricial_s2_FinitelyMatricial _ e at hφ hψ ⊢
  intro ε hε s
  let C : ℝ := ∑ w ∈ s, (‖φ (Challenge.wordEval e w)‖ +
    ‖ψ (Challenge.wordEval e w)‖ + 1)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => by positivity
  let δ : ℝ := min (ε / 4) (ε / (2 * (C + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hδC : δ ≤ ε / (2 * (C + 1)) := min_le_right _ _
  have hlo : max 0 (t - δ) < min 1 (t + δ) := by
    exact lt_min (max_lt zero_lt_one (by linarith)) (max_lt (by linarith) (by linarith))
  obtain ⟨r, hrlo, hrhi⟩ := exists_rat_btwn hlo
  have hlow : t - δ < (r : ℝ) := (le_max_right _ _).trans_lt hrlo
  have hupp : (r : ℝ) < t + δ := hrhi.trans_le (min_le_right _ _)
  have hr0 : 0 < (r : ℝ) := (le_max_left _ _).trans_lt hrlo
  have hr1 : (r : ℝ) < 1 := hrhi.trans_le (min_le_left _ _)
  have hclose : |(r : ℝ) - t| < δ := by
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  obtain ⟨d₁, y₁, hd₁, hy₁⟩ := hφ δ hδ s
  obtain ⟨d₂, y₂, hd₂, hy₂⟩ := hψ δ hδ s
  let Y₁ : Fin m → Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ := w_exists_extreme_not_matricial_s2_repeat m d₁ d₂ y₁
  let Y₂' : Fin m → Matrix (Fin (d₂ * d₁)) (Fin (d₂ * d₁)) ℂ := w_exists_extreme_not_matricial_s2_repeat m d₂ d₁ y₂
  let Y₂ : Fin m → Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ := fun j =>
    Matrix.reindexAlgEquiv ℂ ℂ (finCongr (Nat.mul_comm d₂ d₁)) (Y₂' j)
  let p : ℕ := r.num.natAbs
  let q : ℕ := r.den
  have hr0Q : 0 < r := by exact_mod_cast hr0
  have hrnumZ : (p : ℤ) = r.num := by
    change (r.num.natAbs : ℤ) = r.num
    exact Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr0Q.le)
  have hrnum : (p : ℚ) = (r.num : ℚ) := by exact_mod_cast hrnumZ
  have hrqQ : (p : ℚ) / (q : ℚ) = r := by
    rw [hrnum, Rat.num_div_den]
  have hq : 0 < q := by exact r.den_pos
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hrq : (p : ℝ) / (q : ℝ) = (r : ℝ) := by
    rw [← hrqQ]
    push_cast
    rfl
  have hpq : p ≤ q := by
    have hpqR : (p : ℝ) ≤ (q : ℝ) := by
      have h : (p : ℝ) / (q : ℝ) ≤ 1 := by rw [hrq]; exact hr1.le
      exact (div_le_one hqR).mp h
    exact_mod_cast hpqR
  have hD : 0 < d₁ * d₂ := Nat.mul_pos hd₁ hd₂
  have hsum : p + (q - p) = q := Nat.add_sub_of_le hpq
  refine ⟨d₁ * d₂ * (p + (q - p)), w_exists_extreme_not_matricial_s2_mix m (d₁ * d₂) p q Y₁ Y₂,
    Nat.mul_pos hD (by omega), fun w hw => ?_⟩
  have hCw : ‖φ (Challenge.wordEval e w)‖ + ‖ψ (Challenge.wordEval e w)‖ + 1 ≤ C := by
    dsimp only [C]
    exact Finset.single_le_sum
      (f := fun v => ‖φ (Challenge.wordEval e v)‖ + ‖ψ (Challenge.wordEval e v)‖ + 1)
      (fun v _ => by positivity) hw
  have hC : 0 < C := by
    have hwpos : (0 : ℝ) < ‖φ (Challenge.wordEval e w)‖ + ‖ψ (Challenge.wordEval e w)‖ + 1 := by
      positivity
    exact hwpos.trans_le hCw
  have huvC : ‖φ (Challenge.wordEval e w) - ψ (Challenge.wordEval e w)‖ ≤ C := by
    have htri := norm_sub_le (φ (Challenge.wordEval e w)) (ψ (Challenge.wordEval e w))
    linarith
  have hδCε : δ * C ≤ ε / 2 := by
    calc
      δ * C ≤ (ε / (2 * (C + 1))) * C :=
        mul_le_mul_of_nonneg_right hδC hC0
      _ ≤ ε / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
  have hY₁ : Challenge.ntr (Challenge.wordEval Y₁ w) =
      Challenge.ntr (Challenge.wordEval y₁ w) := by
    simp only [Y₁, w_exists_extreme_not_matricial_s2_repeat_wordEval, w_exists_extreme_not_matricial_s2_ntr_repeat hd₂]
  have hY₂ : Challenge.ntr (Challenge.wordEval Y₂ w) =
      Challenge.ntr (Challenge.wordEval y₂ w) := by
    simp only [Y₂, Y₂', w_exists_extreme_not_matricial_s2_reindex_wordEval, w_exists_extreme_not_matricial_s2_ntr_reindex, w_exists_extreme_not_matricial_s2_repeat_wordEval,
      w_exists_extreme_not_matricial_s2_ntr_repeat hd₁]
  have hmix : Challenge.ntr (Challenge.wordEval (w_exists_extreme_not_matricial_s2_mix m (d₁ * d₂) p q Y₁ Y₂) w) =
      (r : ℝ) * Challenge.ntr (Challenge.wordEval y₁ w) +
        (1 - (r : ℝ)) * Challenge.ntr (Challenge.wordEval y₂ w) := by
    rw [w_exists_extreme_not_matricial_s2_mix_wordEval, w_exists_extreme_not_matricial_s2_ntr_mix, hsum, hY₁, hY₂]
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
    have hrqC : (p : ℂ) / (q : ℂ) = ((r : ℝ) : ℂ) := by
      rw [← hrqQ]
      push_cast
      rfl
    rw [← hrqC]
    push_cast [Nat.cast_sub hpq]
    field_simp
  rw [hmix]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Complex.real_smul]
  let a := Challenge.ntr (Challenge.wordEval y₁ w)
  let b := Challenge.ntr (Challenge.wordEval y₂ w)
  let u := φ (Challenge.wordEval e w)
  let v := ψ (Challenge.wordEval e w)
  change ‖((r : ℝ) : ℂ) * a + (1 - ((r : ℝ) : ℂ)) * b -
    (((t : ℂ) * u) + ((1 - t : ℝ) : ℂ) * v)‖ < ε
  have ha : ‖a - u‖ < δ := hy₁ w hw
  have hb : ‖b - v‖ < δ := hy₂ w hw
  have huv : ‖u - v‖ ≤ C := by exact_mod_cast huvC
  have hterm₁ : ‖((r : ℝ) : ℂ) * (a - u)‖ < δ := by
    calc
      ‖((r : ℝ) : ℂ) * (a - u)‖ = (r : ℝ) * ‖a - u‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      _ ≤ 1 * ‖a - u‖ :=
        mul_le_mul hr1.le (le_refl _) (norm_nonneg _) zero_le_one
      _ = ‖a - u‖ := one_mul _
      _ < δ := ha
  have hterm₂ : ‖(1 - ((r : ℝ) : ℂ)) * (b - v)‖ < δ := by
    calc
      ‖(1 - ((r : ℝ) : ℂ)) * (b - v)‖ = (1 - (r : ℝ)) * ‖b - v‖ := by
        rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ (1 : ℝ) - (r : ℝ))]
      _ ≤ 1 * ‖b - v‖ := by
        apply mul_le_mul (by linarith) (le_refl _) (norm_nonneg _) zero_le_one
      _ = ‖b - v‖ := one_mul _
      _ < δ := hb
  have hterm₃ : ‖(((r : ℝ) - t : ℝ) : ℂ) * (u - v)‖ < δ * C := by
    calc
      ‖(((r : ℝ) - t : ℝ) : ℂ) * (u - v)‖ = |(r : ℝ) - t| * ‖u - v‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |(r : ℝ) - t| * C := mul_le_mul_of_nonneg_left huv (abs_nonneg _)
      _ < δ * C := mul_lt_mul_of_pos_right hclose hC
  calc
    ‖((r : ℝ) : ℂ) * a + (1 - ((r : ℝ) : ℂ)) * b -
      (((t : ℂ) * u) + ((1 - t : ℝ) : ℂ) * v)‖ =
        ‖((r : ℝ) : ℂ) * (a - u) + (1 - ((r : ℝ) : ℂ)) * (b - v) +
          (((r : ℝ) - t : ℝ) : ℂ) * (u - v)‖ := by
            congr 1
            push_cast
            ring
    _ ≤ ‖((r : ℝ) : ℂ) * (a - u)‖ + ‖(1 - ((r : ℝ) : ℂ)) * (b - v)‖ +
          ‖(((r : ℝ) - t : ℝ) : ℂ) * (u - v)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _ < δ + δ + δ * C := add_lt_add (add_lt_add hterm₁ hterm₂) hterm₃
    _ ≤ ε := by linarith

lemma w_exists_extreme_not_matricial_s2_convex_isMatricial {B : Type} [CStarAlgebra B] {m : ℕ} (e : Fin m → B) :
    Convex ℝ {φ : B →ₗ[ℂ] ℂ | IsMatricial φ e} := by
  have h : {φ : B →ₗ[ℂ] ℂ | IsMatricial φ e} =
      {φ : B →ₗ[ℂ] ℂ | w_exists_extreme_not_matricial_s2_FinitelyMatricial φ e} := by
    ext φ
    exact ⟨w_exists_extreme_not_matricial_s2_finitelyMatricial_of_isMatricial, w_exists_extreme_not_matricial_s2_isMatricial_of_finitelyMatricial⟩
  rw [h]
  exact w_exists_extreme_not_matricial_s2_finitelyMatricial_convex e

lemma w_exists_extreme_not_matricial_s2_convex_tracialStates (B : Type) [CStarAlgebra B] : Convex ℝ (tracialStates B) := by
  intro φ hφ ψ hψ t u ht0 hu0 htu
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have h₁ := hφ.1 a
    have h₂ := hψ.1 a
    simp only [tracialStates, Set.mem_ofPred_eq, LinearMap.add_apply, LinearMap.smul_apply,
      Complex.real_smul] at *
    have hc : 0 ≤ (t : ℂ) := by exact_mod_cast ht0
    have hc' : 0 ≤ (u : ℂ) := by exact_mod_cast hu0
    exact add_nonneg (mul_nonneg hc h₁) (mul_nonneg hc' h₂)
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, Complex.real_smul]
    rw [hφ.2.1, hψ.2.1, mul_one, mul_one]
    exact_mod_cast htu
  · intro a b
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Complex.real_smul]
    rw [hφ.2.2 a b, hψ.2.2 a b]

/-- helper step of `exists_extreme_not_matricial` (skeleton). -/
theorem w_exists_extreme_not_matricial_s2 {B : Type} [CStarAlgebra B] {m : ℕ}
    (e : Fin m → B) :
    Convex ℝ (tracialStates B ∩ {φ : B →ₗ[ℂ] ℂ | IsMatricial φ e}) := by
  exact (w_exists_extreme_not_matricial_s2_convex_tracialStates B).inter (w_exists_extreme_not_matricial_s2_convex_isMatricial e)

/-- The tracial-state space is compact in the weak-* topology. -/
lemma w_exists_extreme_not_matricial_s3_norm_apply_le_of_mem_tracialStates {B : Type} [CStarAlgebra B]
    (φ : B →ₗ[ℂ] ℂ) (hφ : φ ∈ tracialStates B) (x : B) : ‖φ x‖ ≤ ‖x‖ := by
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  let f : B →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ φ (by
    intro a ha
    obtain ⟨ha₁, ha₂⟩ := nonneg_iff_isSelfAdjoint_and_quasispectrumRestricts.mp ha
    obtain ⟨y, hy, -, hy_eq⟩ :=
      CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts ha₁ ha₂
    rw [← hy_eq]
    simpa [hy.star_eq] using hφ.1 y)
  let f' : B →P[ℂ] ℂ := PositiveContinuousLinearMap.ofClass f
  have hnorm : ‖f'.toContinuousLinearMap‖ = 1 := by
    have h : (‖f'.toContinuousLinearMap‖ : ℂ) = 1 := by
      calc
        (‖f'.toContinuousLinearMap‖ : ℂ) = f' 1 :=
          PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one f'
        _ = φ 1 := rfl
        _ = 1 := hφ.2.1
    exact_mod_cast h
  calc
    ‖φ x‖ = ‖f'.toContinuousLinearMap x‖ := rfl
    _ ≤ ‖f'.toContinuousLinearMap‖ * ‖x‖ := f'.toContinuousLinearMap.le_opNorm x
    _ = ‖x‖ := by rw [hnorm, one_mul]

lemma w_exists_extreme_not_matricial_s3_isClosed_image_tracialStates {B : Type} [CStarAlgebra B] :
    IsClosed ((fun φ : B →ₗ[ℂ] ℂ => (φ : B → ℂ)) '' tracialStates B) := by
  let T : Set (B → ℂ) :=
    ({f | f 1 = 1} ∩ (⋂ m, {f | 0 ≤ f (star m * m)}) ∩
      (⋂ m, ⋂ n, {f | f (m * n) = f (n * m)})) ∩
    ((⋂ x, ⋂ y, {f | f (x + y) = f x + f y}) ∩
      (⋂ c : ℂ, ⋂ x, {f | f (c • x) = c • f x}))
  have hT : IsClosed T := by
    apply IsClosed.inter
    · apply IsClosed.inter
      · apply IsClosed.inter
        · exact isClosed_eq (continuous_apply 1) continuous_const
        · exact isClosed_iInter fun m =>
            isClosed_le continuous_const (continuous_apply (star m * m))
      · exact isClosed_iInter fun m => isClosed_iInter fun n =>
          isClosed_eq (continuous_apply (m * n)) (continuous_apply (n * m))
    · apply IsClosed.inter
      · exact isClosed_iInter fun x => isClosed_iInter fun y =>
          isClosed_eq (continuous_apply (x + y))
            ((continuous_apply x).add (continuous_apply y))
      · exact isClosed_iInter fun c => isClosed_iInter fun x =>
          isClosed_eq (continuous_apply (c • x)) ((continuous_apply x).const_smul c)
  have hST : (fun φ : B →ₗ[ℂ] ℂ => (φ : B → ℂ)) '' tracialStates B = T := by
    ext f
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      simp only [T, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨⟨⟨hφ.2.1, hφ.1⟩, hφ.2.2⟩, map_add φ, map_smul φ⟩
    · intro hf
      simp only [T, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hf
      let φ : B →ₗ[ℂ] ℂ :=
        { toFun := f
          map_add' := hf.2.1
          map_smul' := hf.2.2 }
      refine ⟨φ, ?_, rfl⟩
      exact ⟨hf.1.1.2, hf.1.1.1, hf.1.2⟩
  rw [hST]
  exact hT

/-- helper step of `exists_extreme_not_matricial` (skeleton). -/
theorem w_exists_extreme_not_matricial_s3 {B : Type} [CStarAlgebra B] :
    @IsCompact (B →ₗ[ℂ] ℂ)
      (TopologicalSpace.induced (fun φ : B →ₗ[ℂ] ℂ => (φ : B → ℂ)) Pi.topologicalSpace)
      (tracialStates B) := by
  classical
  let : TopologicalSpace (B →ₗ[ℂ] ℂ) :=
    TopologicalSpace.induced (fun φ : B →ₗ[ℂ] ℂ => (φ : B → ℂ)) Pi.topologicalSpace
  apply LinearMap.coe_injective.isEmbedding_induced.isCompact_iff.mpr
  refine (isCompact_univ_pi fun x => isCompact_closedBall 0 ‖x‖).of_isClosed_subset
    w_exists_extreme_not_matricial_s3_isClosed_image_tracialStates ?_
  rintro f ⟨φ, hφ, rfl⟩ x -
  rw [Metric.mem_closedBall, dist_zero_right]
  exact w_exists_extreme_not_matricial_s3_norm_apply_le_of_mem_tracialStates φ hφ x

/-- The tracial states form a convex set. -/
theorem w_exists_extreme_not_matricial_s4 {B : Type} [CStarAlgebra B] :
    Convex ℝ (tracialStates B) := by
  rintro φ ⟨hφpos, hφone, hφtr⟩ ψ ⟨hψpos, hψone, hψtr⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · intro m
    simp only [LinearMap.add_apply, LinearMap.smul_apply]
    exact add_nonneg (smul_nonneg ha (hφpos m)) (smul_nonneg hb (hψpos m))
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, hφone, hψone]
    rw [← add_smul, hab, one_smul]
  · intro m n
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hφtr, hψtr]

/-- `lem:matricial-convex` Step 1. The matricial functionals form a convex, weak* closed subset of the tracial states, so
by the Krein–Milman theorem, if some tracial state is not matricial, then some extreme tracial
state is not matricial. -/
theorem exists_extreme_not_matricial {B : Type} [CStarAlgebra B] (τ : TracialState B) (m : ℕ)
    (e : Fin m → B) (h : ¬ IsMatricial τ.τ e) :
    ∃ φ ∈ (tracialStates B).extremePoints ℝ, ¬ IsMatricial φ e := by
  classical
  let : TopologicalSpace (B →ₗ[ℂ] ℂ) :=
    TopologicalSpace.induced (fun φ : B →ₗ[ℂ] ℂ => (φ : B → ℂ)) Pi.topologicalSpace
  have : T2Space (B →ₗ[ℂ] ℂ) :=
    LinearMap.coe_injective.isEmbedding_induced.t2Space
  have heval (x : B) : Continuous (fun φ : B →ₗ[ℂ] ℂ => φ x) :=
    (continuous_apply x).comp continuous_induced_dom
  let : IsTopologicalAddGroup (B →ₗ[ℂ] ℂ) := {
    toContinuousAdd := ⟨by
      rw [continuous_induced_rng]
      change Continuous (fun p : (B →ₗ[ℂ] ℂ) × (B →ₗ[ℂ] ℂ) =>
        ((p.1 + p.2 : B →ₗ[ℂ] ℂ) : B → ℂ))
      apply continuous_pi
      intro x
      exact ((heval x).comp continuous_fst).add ((heval x).comp continuous_snd)⟩
    toContinuousNeg := ⟨by
      rw [continuous_induced_rng]
      change Continuous (fun φ : B →ₗ[ℂ] ℂ => ((-φ) : B → ℂ))
      apply continuous_pi
      intro x
      exact (heval x).neg⟩ }
  let : ContinuousSMul ℝ (B →ₗ[ℂ] ℂ) := ⟨by
    rw [continuous_induced_rng]
    change Continuous (fun p : ℝ × (B →ₗ[ℂ] ℂ) => ((p.1 • p.2) : B → ℂ))
    apply continuous_pi
    intro x
    exact continuous_fst.smul ((heval x).comp continuous_snd)⟩
  let coeLM : (B →ₗ[ℂ] ℂ) →ₗ[ℝ] (B → ℂ) :=
    { toFun := fun φ => (φ : B → ℂ)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have : LocallyConvexSpace ℝ (B →ₗ[ℂ] ℂ) :=
    (show IsInducing coeLM from ⟨rfl⟩).locallyConvexSpace
  let M : Set (B →ₗ[ℂ] ℂ) := {φ | IsMatricial φ e}
  have hMclosed : IsClosed M := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro φ hφ
    change ¬ IsMatricial φ e at hφ
    have hnot : ¬ (∀ (ε : ℝ), 0 < ε →
        ∀ s : Finset (List (NonmatricialTrace.Challenge.Letter m)),
          ∃ (d : ℕ) (y : Fin m → Matrix (Fin d) (Fin d) ℂ), 0 < d ∧
            ∀ w ∈ s, ‖ntr (NonmatricialTrace.Challenge.wordEval y w) -
              φ (NonmatricialTrace.Challenge.wordEval e w)‖ < ε) :=
      fun hf => hφ ((w_exists_extreme_not_matricial_s1 φ e).mpr hf)
    push Not at hnot
    obtain ⟨ε, hε, s, hns⟩ := hnot
    let U : Set (B →ₗ[ℂ] ℂ) :=
      ⋂ w ∈ s, {ψ | ‖ψ (NonmatricialTrace.Challenge.wordEval e w) -
        φ (NonmatricialTrace.Challenge.wordEval e w)‖ < ε / 2}
    have hUopen : IsOpen U := by
      apply isOpen_biInter_finset
      intro w hw
      exact isOpen_lt (((heval _).sub continuous_const).norm) continuous_const
    have hφU : φ ∈ U := by
      simp [U, hε]
    refine mem_nhds_iff.mpr ⟨U, ?_, hUopen, hφU⟩
    intro ψ hψ
    change ¬ IsMatricial ψ e
    intro hψmat
    obtain ⟨d, y, hd, hy⟩ :=
      (w_exists_extreme_not_matricial_s1 ψ e).mp hψmat (ε / 2) (half_pos hε) s
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hψ
    obtain ⟨w, hw, hwbad⟩ := hns d y hd
    have h1 := hy w hw
    have h2 := hψ w hw
    have h3 : ‖ntr (NonmatricialTrace.Challenge.wordEval y w) -
        φ (NonmatricialTrace.Challenge.wordEval e w)‖ < ε := by
      calc
        _ = ‖(ntr (NonmatricialTrace.Challenge.wordEval y w) -
            ψ (NonmatricialTrace.Challenge.wordEval e w)) +
            (ψ (NonmatricialTrace.Challenge.wordEval e w) -
              φ (NonmatricialTrace.Challenge.wordEval e w))‖ := by congr 1; ring
        _ ≤ ‖ntr (NonmatricialTrace.Challenge.wordEval y w) -
            ψ (NonmatricialTrace.Challenge.wordEval e w)‖ +
            ‖ψ (NonmatricialTrace.Challenge.wordEval e w) -
              φ (NonmatricialTrace.Challenge.wordEval e w)‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := by ring
    exact (not_lt_of_ge hwbad) h3
  have hTcompact : IsCompact (tracialStates B) :=
    w_exists_extreme_not_matricial_s3
  have hTclosed : IsClosed (tracialStates B) := hTcompact.isClosed
  have hTconv : Convex ℝ (tracialStates B) :=
    w_exists_extreme_not_matricial_s4
  have hSconv : Convex ℝ (tracialStates B ∩ M) :=
    w_exists_extreme_not_matricial_s2 e
  have hSclosed : IsClosed (tracialStates B ∩ M) := hTclosed.inter hMclosed
  have hkm := closure_convexHull_extremePoints hTcompact hTconv
  by_contra hnone
  push Not at hnone
  have hclosure : closure (convexHull ℝ ((tracialStates B).extremePoints ℝ)) ⊆
      tracialStates B ∩ M := by
    apply closure_minimal _ hSclosed
    apply convexHull_min _ hSconv
    intro φ hφ
    exact ⟨extremePoints_subset hφ, hnone φ hφ⟩
  have hτmem : τ.τ ∈ tracialStates B := ⟨τ.nonneg, τ.map_one, τ.map_mul_comm⟩
  have hτclosure : τ.τ ∈ closure (convexHull ℝ ((tracialStates B).extremePoints ℝ)) := by
    rw [hkm]
    exact hτmem
  exact h (hclosure hτclosure).2

/-- helper step of `extreme_gns_factor` (skeleton). -/
theorem w_extreme_gns_factor_s1 {B : Type} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (f : B →ₚ[ℂ] ℂ) (hf : f 1 = 1) :
    ‖((f.toPreGNS (1 : B) : f.PreGNS) : f.GNS)‖ = 1 ∧
      (∀ b, ⟪((f.toPreGNS (1 : B) : f.PreGNS) : f.GNS),
        f.gnsStarAlgHom b ((f.toPreGNS (1 : B) : f.PreGNS) : f.GNS)⟫_ℂ = f b) ∧
      ∀ b, f.gnsStarAlgHom b ∈ bicommutant (Set.range f.gnsStarAlgHom) := by
  let Ω : f.PreGNS := f.toPreGNS 1
  have hΩ : ‖(Ω : f.GNS)‖ = 1 := by
    rw [UniformSpace.Completion.norm_coe]
    simp [Ω, PositiveLinearMap.preGNS_norm_def, hf]
  refine ⟨hΩ, ?_, ?_⟩
  · intro b
    change ⟪(Ω : f.GNS), f.gnsNonUnitalStarAlgHom b (Ω : f.GNS)⟫_ℂ = f b
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]
    rw [UniformSpace.Completion.inner_coe]
    simp [PositiveLinearMap.preGNS_inner_def, Ω]
  · intro b
    change f.gnsStarAlgHom b ∈
      StarSubalgebra.centralizer ℂ
        (StarSubalgebra.centralizer ℂ (Set.range f.gnsStarAlgHom) : Set (f.GNS →L[ℂ] f.GNS))
    rw [StarSubalgebra.mem_centralizer_iff]
    intro g hg
    have hcomm (x : B) : f.gnsStarAlgHom x * g = g * f.gnsStarAlgHom x :=
      ((StarSubalgebra.mem_centralizer_iff ℂ).mp hg _ ⟨x, rfl⟩).1
    constructor
    · exact (hcomm b).symm
    · have hgs : star g ∈ StarSubalgebra.centralizer ℂ (Set.range f.gnsStarAlgHom) :=
        star_mem hg
      exact (((StarSubalgebra.mem_centralizer_iff ℂ).mp hgs _ ⟨b, rfl⟩).1).symm

lemma w_preGNS_norm_star {B : Type} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (f : B →ₚ[ℂ] ℂ)
    (htrace : ∀ m n : B, f (m * n) = f (n * m)) (a : f.PreGNS) :
    ‖f.toPreGNS (star (f.ofPreGNS a))‖ = ‖a‖ := by
  have hsq : ‖f.toPreGNS (star (f.ofPreGNS a))‖ ^ 2 = ‖a‖ ^ 2 := by
    have h₁ := congrArg Complex.re (PositiveLinearMap.preGNS_norm_sq f
      (f.toPreGNS (star (f.ofPreGNS a))))
    have h₂ := congrArg Complex.re (PositiveLinearMap.preGNS_norm_sq f a)
    simp only [← Complex.ofReal_pow, Complex.ofReal_re] at h₁ h₂
    rw [h₁, h₂]
    simp only [PositiveLinearMap.ofPreGNS_toPreGNS, star_star]
    exact congrArg Complex.re (htrace (f.ofPreGNS a) (star (f.ofPreGNS a)))
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

lemma w_exists_rightMulGNS {B : Type} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (f : B →ₚ[ℂ] ℂ)
    (htrace : ∀ m n : B, f (m * n) = f (n * m)) :
    ∃ ρ : B → f.GNS →L[ℂ] f.GNS,
      (∀ (b : B) (c : f.PreGNS),
        ρ b (c : f.GNS) = ((f.toPreGNS (f.ofPreGNS c * b) : f.PreGNS) : f.GNS)) ∧
      (∀ a b, f.gnsStarAlgHom a * ρ b = ρ b * f.gnsStarAlgHom a) ∧
      (∀ b, ρ b ((f.toPreGNS (1 : B) : f.PreGNS) : f.GNS) =
        ((f.toPreGNS b : f.PreGNS) : f.GNS)) ∧
      (∀ (b : B) (ζ : f.GNS),
        ⟪((f.toPreGNS (1 : B) : f.PreGNS) : f.GNS), ρ b ζ⟫_ℂ =
          ⟪((f.toPreGNS (star b) : f.PreGNS) : f.GNS), ζ⟫_ℂ) := by
  let rightPre : B → f.PreGNS →L[ℂ] f.PreGNS := fun b =>
    (f.toPreGNS.toLinearMap ∘ₗ LinearMap.mulRight ℂ b ∘ₗ f.ofPreGNS.toLinearMap).mkContinuous
      ‖f.leftMulMapPreGNS (star b)‖ (fun a => by
        have h := (f.leftMulMapPreGNS (star b)).le_opNorm
          (f.toPreGNS (star (f.ofPreGNS a)))
        rw [w_preGNS_norm_star f htrace] at h
        calc
          ‖f.toPreGNS (f.ofPreGNS a * b)‖ =
              ‖f.toPreGNS (star (f.ofPreGNS a * b))‖ :=
            (w_preGNS_norm_star f htrace (f.toPreGNS (f.ofPreGNS a * b))).symm
          _ = ‖f.leftMulMapPreGNS (star b) (f.toPreGNS (star (f.ofPreGNS a)))‖ := by
            simp only [PositiveLinearMap.ofPreGNS_toPreGNS, star_mul,
              PositiveLinearMap.leftMulMapPreGNS_apply]
          _ ≤ ‖f.leftMulMapPreGNS (star b)‖ * ‖a‖ := h)
  let ρ : B → f.GNS →L[ℂ] f.GNS := fun b => (rightPre b).completion
  have hρcoe (b : B) (c : f.PreGNS) :
      ρ b (c : f.GNS) = ((f.toPreGNS (f.ofPreGNS c * b) : f.PreGNS) : f.GNS) := by
    change (rightPre b).completion (c : f.GNS) = _
    rw [ContinuousLinearMap.completion_apply_coe]
    rfl
  have hgcoe (a : B) (c : f.PreGNS) :
      f.gnsStarAlgHom a (c : f.GNS) =
        ((f.toPreGNS (a * f.ofPreGNS c) : f.PreGNS) : f.GNS) := by
    change f.gnsNonUnitalStarAlgHom a (c : f.GNS) = _
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]
    rfl
  have hcomm (a b : B) : f.gnsStarAlgHom a * ρ b = ρ b * f.gnsStarAlgHom a := by
    ext ξ
    induction ξ using UniformSpace.Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih c =>
      simp only [mul_apply_eq_comp, hgcoe, hρcoe, PositiveLinearMap.ofPreGNS_toPreGNS,
        mul_assoc]
  have hρone (b : B) : ρ b ((f.toPreGNS (1 : B) : f.PreGNS) : f.GNS) =
      ((f.toPreGNS b : f.PreGNS) : f.GNS) := by
    simp only [hρcoe, PositiveLinearMap.ofPreGNS_toPreGNS, one_mul]
  have hinner (b : B) (ζ : f.GNS) :
      ⟪((f.toPreGNS (1 : B) : f.PreGNS) : f.GNS), ρ b ζ⟫_ℂ =
        ⟪((f.toPreGNS (star b) : f.PreGNS) : f.GNS), ζ⟫_ℂ := by
    induction ζ using UniformSpace.Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih c =>
      simp only [hρcoe, UniformSpace.Completion.inner_coe, PositiveLinearMap.preGNS_inner_def,
        PositiveLinearMap.ofPreGNS_toPreGNS, star_one, one_mul, star_star]
      exact htrace _ _
  exact ⟨ρ, hρcoe, hcomm, hρone, hinner⟩

/-- helper step of `extreme_gns_factor` (skeleton). -/
theorem w_extreme_gns_factor_s2 {B : Type} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (f : B →ₚ[ℂ] ℂ)
    (htrace : ∀ m n : B, f (m * n) = f (n * m))
    (x y : f.GNS →L[ℂ] f.GNS) (hx : x ∈ bicommutant (Set.range f.gnsStarAlgHom))
    (hy : y ∈ bicommutant (Set.range f.gnsStarAlgHom)) :
    ⟪((f.toPreGNS (1 : B) : f.PreGNS) : f.GNS),
      (x * y) ((f.toPreGNS (1 : B) : f.PreGNS) : f.GNS)⟫_ℂ =
    ⟪((f.toPreGNS (1 : B) : f.PreGNS) : f.GNS),
      (y * x) ((f.toPreGNS (1 : B) : f.PreGNS) : f.GNS)⟫_ℂ := by
  let Ω : f.GNS := ((f.toPreGNS (1 : B) : f.PreGNS) : f.GNS)
  obtain ⟨ρ, hρcoe, hcomm, hρone, hinner⟩ := w_exists_rightMulGNS f htrace
  change (∀ b, ρ b Ω = ((f.toPreGNS b : f.PreGNS) : f.GNS)) at hρone
  change (∀ (b : B) (ζ : f.GNS), ⟪Ω, ρ b ζ⟫_ℂ =
    ⟪((f.toPreGNS (star b) : f.PreGNS) : f.GNS), ζ⟫_ℂ) at hinner
  change ⟪Ω, (x * y) Ω⟫_ℂ = ⟪Ω, (y * x) Ω⟫_ℂ
  have hρmem (b : B) : ρ b ∈ StarSubalgebra.centralizer ℂ (Set.range f.gnsStarAlgHom) := by
    rw [StarSubalgebra.mem_centralizer_iff]
    rintro _ ⟨a, rfl⟩
    refine ⟨hcomm a b, ?_⟩
    rw [← map_star]
    exact hcomm (star a) b
  have comm_of_mem {z : f.GNS →L[ℂ] f.GNS} (hz : z ∈ bicommutant (Set.range f.gnsStarAlgHom))
      (b : B) : z * ρ b = ρ b * z := by
    have hz' : z ∈ StarSubalgebra.centralizer ℂ
        (StarSubalgebra.centralizer ℂ (Set.range f.gnsStarAlgHom) : Set (f.GNS →L[ℂ] f.GNS)) := hz
    rw [StarSubalgebra.mem_centralizer_iff] at hz'
    exact (hz' _ (hρmem b)).1.symm
  have exists_seq (ξ : f.GNS) : ∃ u : ℕ → f.PreGNS,
      Tendsto (fun n => (u n : f.GNS)) atTop (𝓝 ξ) := by
    have hmem : ξ ∈ closure (Set.range ((↑) : f.PreGNS → f.GNS)) := by
      rw [(UniformSpace.Completion.denseRange_coe (α := f.PreGNS)).closure_eq]
      exact Set.mem_univ _
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
    choose u hu using hu
    exact ⟨u, by simpa [hu] using hlim⟩
  have tendsto_trace {z : f.GNS →L[ℂ] f.GNS}
      (hz : z ∈ bicommutant (Set.range f.gnsStarAlgHom)) (η : f.GNS)
      (u v : ℕ → f.PreGNS)
      (hu : Tendsto (fun n => (u n : f.GNS)) atTop (𝓝 (z Ω)))
      (hv : Tendsto (fun n => (v n : f.GNS)) atTop (𝓝 η)) :
      Tendsto (fun n => f (f.ofPreGNS (v n) * f.ofPreGNS (u n))) atTop (𝓝 ⟪Ω, z η⟫_ℂ) := by
    have h1 : Tendsto (fun n => ⟪Ω, z (v n : f.GNS)⟫_ℂ) atTop (𝓝 ⟪Ω, z η⟫_ℂ) :=
      (continuous_const.inner z.continuous).continuousAt.tendsto.comp hv
    have h2 : ∀ n, z (v n : f.GNS) = ρ (f.ofPreGNS (v n)) (z Ω) := by
      intro n
      have hc := congrArg (fun T : f.GNS →L[ℂ] f.GNS => T Ω)
        (comm_of_mem hz (f.ofPreGNS (v n)))
      simpa only [mul_apply_eq_comp, hρone, PositiveLinearMap.toPreGNS_ofPreGNS] using hc
    have h3 : ∀ n, ⟪Ω, z (v n : f.GNS)⟫_ℂ - f (f.ofPreGNS (v n) * f.ofPreGNS (u n)) =
        ⟪((f.toPreGNS (star (f.ofPreGNS (v n))) : f.PreGNS) : f.GNS),
          z Ω - (u n : f.GNS)⟫_ℂ := by
      intro n
      rw [h2, hinner, inner_sub_right]
      congr 1
      simp only [UniformSpace.Completion.inner_coe, PositiveLinearMap.preGNS_inner_def,
        PositiveLinearMap.ofPreGNS_toPreGNS, star_star]
    have h4 : Tendsto (fun n => ⟪Ω, z (v n : f.GNS)⟫_ℂ -
        f (f.ofPreGNS (v n) * f.ofPreGNS (u n))) atTop (𝓝 0) := by
      simp_rw [h3]
      have hb : Tendsto (fun n => ‖(v n : f.GNS)‖) atTop (𝓝 ‖η‖) := hv.norm
      have hd : Tendsto (fun n => ‖z Ω - (u n : f.GNS)‖) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := z Ω)).sub hu |>.norm
      have hlim := hb.mul hd
      rw [mul_zero] at hlim
      refine squeeze_zero_norm (fun n => ?_) hlim
      refine (norm_inner_le_norm _ _).trans ?_
      rw [UniformSpace.Completion.norm_coe]
      have hn := w_preGNS_norm_star f htrace (v n)
      rw [hn, UniformSpace.Completion.norm_coe]
    have hlim := h1.sub h4
    simpa using hlim
  obtain ⟨u, hu⟩ := exists_seq (x Ω)
  obtain ⟨v, hv⟩ := exists_seq (y Ω)
  have h1 := tendsto_trace hx (y Ω) u v hu hv
  have h2 := tendsto_trace hy (x Ω) v u hv hu
  have h3 : (fun n => f (f.ofPreGNS (u n) * f.ofPreGNS (v n))) =
      fun n => f (f.ofPreGNS (v n) * f.ofPreGNS (u n)) := by
    ext n
    exact htrace _ _
  rw [h3] at h2
  exact tendsto_nhds_unique h1 h2

lemma w_gns_rightNorm_le {B : Type} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (f : B →ₚ[ℂ] ℂ)
    (htrace : ∀ m n : B, f (m * n) = f (n * m)) (b : B) (a : f.PreGNS) :
    ‖f.toPreGNS (f.ofPreGNS a * b)‖ ≤ ‖b‖ * ‖a‖ := by
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
    ← RCLike.ofReal_le_ofReal (K := ℂ)]
  simp only [RCLike.ofReal_mul, RCLike.ofReal_pow, RCLike.ofReal_eq_complex_ofReal,
    f.preGNS_norm_sq, f.ofPreGNS_toPreGNS]
  have hle := CStarAlgebra.star_right_conjugate_le_norm_smul
    (f.ofPreGNS a) (b * star b)
  calc
    f (star (f.ofPreGNS a * b) * (f.ofPreGNS a * b)) =
        f (f.ofPreGNS a * (b * star b) * star (f.ofPreGNS a)) := by
      rw [star_mul, htrace (star b * star (f.ofPreGNS a)) (f.ofPreGNS a * b)]
      congr 1
      noncomm_ring
    _ ≤ f (‖b * star b‖ • (f.ofPreGNS a * star (f.ofPreGNS a))) :=
      OrderHomClass.mono f hle
    _ = (‖b‖ : ℂ) ^ 2 * f (star (f.ofPreGNS a) * f.ofPreGNS a) := by
      have hnorm : ‖b * star b‖ = ‖b‖ ^ 2 := by
        simpa [pow_two] using CStarRing.norm_star_mul_self (x := star b)
      rw [← Complex.coe_smul, map_smul, hnorm,
        htrace (f.ofPreGNS a) (star (f.ofPreGNS a))]
      simp [smul_eq_mul, Complex.ofReal_pow]


/-- helper step of `extreme_gns_factor` (skeleton). -/
theorem w_extreme_gns_factor_s3 {B : Type} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (f : B →ₚ[ℂ] ℂ)
    (htrace : ∀ m n : B, f (m * n) = f (n * m))
    {x : f.GNS →L[ℂ] f.GNS} (hx : x ∈ bicommutant (Set.range f.gnsStarAlgHom))
    (hzero : ⟪((f.toPreGNS (1 : B) : f.PreGNS) : f.GNS),
      (star x * x) ((f.toPreGNS (1 : B) : f.PreGNS) : f.GNS)⟫_ℂ = 0) : x = 0 := by
  classical
  let Ω : f.GNS := ((f.toPreGNS (1 : B) : f.PreGNS) : f.GNS)
  have hxΩ : x Ω = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right] using hzero
  let rightPre : B → f.PreGNS →L[ℂ] f.PreGNS := fun b =>
    (f.toPreGNS.toLinearMap ∘ₗ LinearMap.mulRight ℂ b ∘ₗ f.ofPreGNS.toLinearMap).mkContinuous
      ‖b‖ (w_gns_rightNorm_le f htrace b)
  let right : B → f.GNS →L[ℂ] f.GNS := fun b => (rightPre b).completion
  have right_apply_coe (b : B) (a : f.PreGNS) :
      right b a = ((f.toPreGNS (f.ofPreGNS a * b) : f.PreGNS) : f.GNS) := by
    simp [right, rightPre]
    rfl
  have left_apply_coe (c : B) (a : f.PreGNS) :
      f.gnsStarAlgHom c a = ((f.toPreGNS (c * f.ofPreGNS a) : f.PreGNS) : f.GNS) := by
    change f.gnsNonUnitalStarAlgHom c a = _
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]
    rfl
  have hright_comm_left (b c : B) :
      f.gnsStarAlgHom c * right b = right b * f.gnsStarAlgHom c := by
    ext y
    induction y using UniformSpace.Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih a =>
      change f.gnsStarAlgHom c (right b a) = right b (f.gnsStarAlgHom c a)
      simp only [left_apply_coe, right_apply_coe]
      apply congrArg (fun z : f.PreGNS => (z : f.GNS))
      apply congrArg (fun z : B => f.toPreGNS z)
      simp [mul_assoc]
  have hright (b : B) :
      right b ∈ StarSubalgebra.centralizer ℂ (Set.range f.gnsStarAlgHom) := by
    rw [StarSubalgebra.mem_centralizer_iff]
    rintro _ ⟨c, rfl⟩
    refine ⟨hright_comm_left b c, ?_⟩
    rw [show star (f.gnsStarAlgHom c) = f.gnsStarAlgHom (star c) from (map_star _ _).symm]
    exact hright_comm_left b (star c)
  have hrightΩ (b : B) :
      right b Ω = ((f.toPreGNS b : f.PreGNS) : f.GNS) := by
    change right b ((f.toPreGNS (1 : B) : f.PreGNS) : f.GNS) = _
    rw [right_apply_coe]
    simp
  have hx_right (b : B) : x (right b Ω) = 0 := by
    have hcomm := ((StarSubalgebra.mem_centralizer_iff ℂ).mp hx (right b) (hright b)).1
    have happ := congrArg (fun T : f.GNS →L[ℂ] f.GNS => T Ω) hcomm
    change right b (x Ω) = x (right b Ω) at happ
    rw [hxΩ, map_zero] at happ
    exact happ.symm
  have hx_coe (a : f.PreGNS) : x (a : f.GNS) = 0 := by
    have h := hx_right (f.ofPreGNS a)
    rw [hrightΩ] at h
    simpa using h
  ext y
  induction y using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq x.continuous continuous_const
  | ih a => exact hx_coe a

/-- helper step of `extreme_gns_factor` (skeleton). -/
theorem w_extreme_gns_factor_s5 {B : Type} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] [TopologicalSpace.SeparableSpace B] (f : B →ₚ[ℂ] ℂ) :
    TopologicalSpace.SeparableSpace f.GNS := by
  have hbound : ∀ a : B, ‖f.toPreGNS a‖ ≤ Real.sqrt ‖f 1‖ * ‖a‖ := by
    intro a
    rw [PositiveLinearMap.preGNS_norm_def']
    simp only [PositiveLinearMap.ofPreGNS_toPreGNS]
    rw [← Real.sqrt_sq (norm_nonneg a), ← Real.sqrt_mul (norm_nonneg (f 1))]
    apply Real.sqrt_le_sqrt
    have h := PositiveLinearMap.norm_apply_le_of_nonneg f (star a * a)
      (star_mul_self_nonneg a)
    simpa [CStarRing.norm_star_mul_self, pow_two] using h
  let g : B →L[ℂ] f.PreGNS :=
    f.toPreGNS.toLinearMap.mkContinuous (Real.sqrt ‖f 1‖) hbound
  let : TopologicalSpace.SeparableSpace f.PreGNS :=
    f.toPreGNS.surjective.denseRange.separableSpace g.continuous
  infer_instance

/-- Helper step of `extreme_gns_factor`: a vector state as a sum of vector states. -/
theorem w_extreme_gns_factor_s4 {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Ω : H) :
    ∃ ξ : ℕ → H, Summable (fun k => ‖ξ k‖ ^ 2) ∧
      ∀ a : H →L[ℂ] H, HasSum (fun k => ⟪ξ k, a (ξ k)⟫_ℂ) ⟪Ω, a Ω⟫_ℂ := by
  classical
  refine ⟨fun k => if k = 0 then Ω else 0, ?_, ?_⟩
  · refine (hasSum_single 0 ?_).summable
    intro k hk
    simp [hk]
  · intro a
    convert hasSum_single (f := fun k => ⟪(if k = 0 then Ω else 0 : H),
      a (if k = 0 then Ω else 0 : H)⟫_ℂ) 0 ?_ using 1
    · simp
    · intro k hk
      simp [hk]

lemma w_gns_right_multiplication {B : Type} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (f : B →ₚ[ℂ] ℂ)
    (hf : ∀ m n : B, f (m * n) = f (n * m)) :
    ∃ R : B → (f.GNS →L[ℂ] f.GNS),
      (∀ a (x : f.PreGNS), R a (x : f.GNS) =
        ((f.toPreGNS (f.ofPreGNS x * a) : f.PreGNS) : f.GNS)) ∧
      (∀ a, star (R a) = R (star a)) ∧
      (∀ a b, f.gnsStarAlgHom b * R a = R a * f.gnsStarAlgHom b) := by
  let Rlin : B → f.PreGNS →ₗ[ℂ] f.PreGNS := fun a =>
    { toFun := fun x => f.toPreGNS (f.ofPreGNS x * a)
      map_add' := by intro x y; simp [add_mul]
      map_smul' := by intro c x; simp }
  have hnorm (a : B) (x : f.PreGNS) :
      ‖f.toPreGNS (f.ofPreGNS x * a)‖ ≤ ‖a‖ * ‖x‖ := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
      ← RCLike.ofReal_le_ofReal (K := ℂ)]
    simp only [RCLike.ofReal_mul, RCLike.ofReal_pow, RCLike.ofReal_eq_complex_ofReal,
      PositiveLinearMap.preGNS_norm_sq, PositiveLinearMap.ofPreGNS_toPreGNS]
    have hcycle : f (star (f.ofPreGNS x * a) * (f.ofPreGNS x * a)) =
        f (f.ofPreGNS x * (a * star a) * star (f.ofPreGNS x)) := by
      calc
        f (star (f.ofPreGNS x * a) * (f.ofPreGNS x * a)) =
            f (star a * (star (f.ofPreGNS x) * f.ofPreGNS x * a)) := by
              simp only [star_mul]
              congr 1
              noncomm_ring
        _ = f ((star (f.ofPreGNS x) * f.ofPreGNS x * a) * star a) :=
              hf (star a) (star (f.ofPreGNS x) * f.ofPreGNS x * a)
        _ = f (star (f.ofPreGNS x) *
              (f.ofPreGNS x * (a * star a))) := by
                congr 1
                noncomm_ring
        _ = f (f.ofPreGNS x * (a * star a) * star (f.ofPreGNS x)) :=
              hf (star (f.ofPreGNS x)) (f.ofPreGNS x * (a * star a))
    rw [hcycle]
    calc
      f (f.ofPreGNS x * (a * star a) * star (f.ofPreGNS x)) ≤
          f ((‖a‖ ^ 2 : ℝ) • (f.ofPreGNS x * star (f.ofPreGNS x))) := by
        have hle := CStarAlgebra.star_right_conjugate_le_norm_smul
          (f.ofPreGNS x) (a * star a)
        rw [CStarRing.norm_self_mul_star, ← pow_two] at hle
        exact OrderHomClass.mono f hle
      _ = (‖a‖ ^ 2 : ℂ) * f (star (f.ofPreGNS x) * f.ofPreGNS x) := by
        rw [← Complex.coe_smul, map_smul, smul_eq_mul, ← Complex.ofReal_pow,
          hf (f.ofPreGNS x) (star (f.ofPreGNS x))]
  let Rp : B → f.PreGNS →L[ℂ] f.PreGNS := fun a => (Rlin a).mkContinuous ‖a‖ (hnorm a)
  let R : B → (f.GNS →L[ℂ] f.GNS) := fun a => (Rp a).completion
  refine ⟨R, ?_, ?_, ?_⟩
  · intro a x
    simp [R, Rp, Rlin]
  · intro a
    rw [ContinuousLinearMap.star_eq_adjoint]
    symm
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro x y
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x y =>
      simp [R, Rp, Rlin, PositiveLinearMap.preGNS_inner_def]
      simp only [mul_assoc]
      rw [hf a (star (f.ofPreGNS x) * f.ofPreGNS y), mul_assoc]
  · intro a b
    ext x
    induction x using UniformSpace.Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x => simp [R, Rp, Rlin, mul_assoc]

lemma w_dominated_tracial_eq_smul {B : Type} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (f g : B →ₗ[ℂ] ℂ)
    (hf : f ∈ (tracialStates B).extremePoints ℝ)
    (hgpos : ∀ m : B, 0 ≤ g (star m * m))
    (hgtr : ∀ m n : B, g (m * n) = g (n * m))
    (hgf : ∀ m : B, g (star m * m) ≤ f (star m * m)) :
    g = g 1 • f := by
  have vanish_of_one_eq_zero {h : B →ₗ[ℂ] ℂ}
      (hpos : ∀ m : B, 0 ≤ h (star m * m)) (h1 : h 1 = 0) : h = 0 := by
    let hp : B →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ h (by
      intro a ha
      have hs : star (CFC.sqrt a) = CFC.sqrt a :=
        (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg a)).star_eq
      calc
        0 ≤ h (star (CFC.sqrt a) * CFC.sqrt a) := hpos _
        _ = h (CFC.sqrt a * CFC.sqrt a) := by rw [hs]
        _ = h a := by rw [CFC.sqrt_mul_sqrt_self a ha])
    have hs (a : B) : ‖h a‖ ≤ 0 := by
      have hs0 := PositiveLinearMap.norm_map_star_mul_le hp 1 a
      change ‖h (star 1 * a)‖ ≤ √‖h (star 1 * 1)‖ * √‖h (star a * a)‖ at hs0
      simpa only [star_one, one_mul, h1, norm_zero, Real.sqrt_zero, zero_mul] using hs0
    ext a
    exact norm_eq_zero.mp (le_antisymm (hs a) (norm_nonneg _))
  have normalized_state (h : B →ₗ[ℂ] ℂ) (r : ℝ) (hr : 0 < r)
      (hpos : ∀ m : B, 0 ≤ h (star m * m))
      (htr : ∀ m n : B, h (m * n) = h (n * m)) (h1 : h 1 = (r : ℂ)) :
      (r⁻¹ • h) ∈ tracialStates B := by
    refine ⟨?_, ?_, ?_⟩
    · intro m
      change 0 ≤ (r⁻¹ : ℝ) • h (star m * m)
      rw [Complex.real_smul]
      have hr0 : (0 : ℂ) ≤ ((r⁻¹ : ℝ) : ℂ) := by
        exact_mod_cast inv_nonneg.mpr hr.le
      exact mul_nonneg hr0 (hpos m)
    · change (r⁻¹ : ℝ) • h 1 = 1
      rw [h1, Complex.real_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hr.ne', Complex.ofReal_one]
    · intro m n
      change (r⁻¹ : ℝ) • h (m * n) = (r⁻¹ : ℝ) • h (n * m)
      rw [htr m n]
  have hg1nonneg : 0 ≤ g 1 := by simpa using hgpos 1
  let t : ℝ := (g 1).re
  have ht0 : 0 ≤ t := (Complex.nonneg_iff.mp hg1nonneg).1
  have hg1t : g 1 = (t : ℂ) := by
    apply Complex.ext <;> simp [t, (Complex.nonneg_iff.mp hg1nonneg).2]
  have ht1 : t ≤ 1 := by
    have h := (Complex.le_def.mp (by simpa using hgf 1)).1
    simpa [t, hf.1.2.1] using h
  rcases ht0.eq_or_lt with ht0' | ht0'
  · have hg10 : g 1 = 0 := by rw [← ht0'] at hg1t; simpa using hg1t
    have hg0 : g = 0 := vanish_of_one_eq_zero hgpos hg10
    rw [hg0]
    simp
  rcases ht1.eq_or_lt with ht1' | ht1'
  · have hg11 : g 1 = 1 := by rw [ht1'] at hg1t; simpa using hg1t
    have hcomp : f - g = 0 := vanish_of_one_eq_zero
      (fun m => sub_nonneg.mpr (hgf m)) (by simp [hf.1.2.1, hg11])
    have hfg : f = g := sub_eq_zero.mp hcomp
    rw [← hfg, hf.1.2.1, one_smul]
  · have hcomp1 : (f - g) 1 = ((1 - t : ℝ) : ℂ) := by
      simp only [LinearMap.sub_apply, hf.1.2.1, hg1t]
      norm_cast
    have hstate1 : (t⁻¹ • g) ∈ tracialStates B :=
      normalized_state g t ht0' hgpos hgtr hg1t
    have hstate2 : ((1 - t)⁻¹ • (f - g)) ∈ tracialStates B :=
      normalized_state (f - g) (1 - t) (sub_pos.mpr ht1')
        (fun m => sub_nonneg.mpr (hgf m))
        (fun m n => by simp only [LinearMap.sub_apply, hf.1.2.2, hgtr]) hcomp1
    have hopen : f ∈ openSegment ℝ (t⁻¹ • g) ((1 - t)⁻¹ • (f - g)) := by
      refine ⟨t, 1 - t, ht0', sub_pos.mpr ht1', by ring, ?_⟩
      ext a
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
      change t • ((t⁻¹ : ℝ) • g a) + (1 - t) • (((1 - t)⁻¹ : ℝ) • (f a - g a)) = f a
      simp only [smul_smul, mul_inv_cancel₀ ht0'.ne',
        mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm ht1'.ne)), one_smul]
      abel
    have heq := hf.2 hstate1 hstate2 hopen
    have hgt : g = t • f := by
      ext a
      have h := LinearMap.congr_fun heq a
      change (t⁻¹ : ℝ) • g a = f a at h
      calc
        g a = (t * t⁻¹) • g a := by rw [mul_inv_cancel₀ ht0'.ne', one_smul]
        _ = t • ((t⁻¹ : ℝ) • g a) := by rw [smul_smul]
        _ = t • f a := by rw [h]
    rw [hg1t, hgt]
    ext a
    simp [Complex.real_smul]

lemma w_gns_positive_central_eq_smul {B : Type} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (f : B →ₚ[ℂ] ℂ)
    (hf : f.toLinearMap ∈ (tracialStates B).extremePoints ℝ)
    (R : B → (f.GNS →L[ℂ] f.GNS))
    (hR : ∀ a (x : f.PreGNS), R a (x : f.GNS) =
      ((f.toPreGNS (f.ofPreGNS x * a) : f.PreGNS) : f.GNS))
    (hRstar : ∀ a, star (R a) = R (star a))
    (hRcomm : ∀ a b, f.gnsStarAlgHom b * R a = R a * f.gnsStarAlgHom b)
    {z : f.GNS →L[ℂ] f.GNS}
    (hzR : ∀ a, z * R a = R a * z)
    (hzπ : ∀ a, z * f.gnsStarAlgHom a = f.gnsStarAlgHom a * z)
    (hpos : z.IsPositive) (hcomp : (1 - z).IsPositive) :
    ∃ c : ℂ, z = c • 1 := by
  let Ω : f.GNS := ((f.toPreGNS (1 : B) : f.PreGNS) : f.GNS)
  have hΩ (a : B) : f.gnsStarAlgHom a Ω =
      ((f.toPreGNS a : f.PreGNS) : f.GNS) := by
    simp [Ω]
  have hRΩ (a : B) : R a Ω = f.gnsStarAlgHom a Ω := by
    rw [hR]
    simp [Ω]
  let g : B →ₗ[ℂ] ℂ :=
    { toFun := fun a => ⟪Ω, z (f.gnsStarAlgHom a Ω)⟫_ℂ
      map_add' := by intro a b; simp [map_add, inner_add_right]
      map_smul' := by intro c a; simp [map_smul, inner_smul_right] }
  have hg (a : B) : g a = ⟪Ω, z (f.gnsStarAlgHom a Ω)⟫_ℂ := rfl
  have hg_square (m : B) : g (star m * m) =
      ⟪((f.toPreGNS m : f.PreGNS) : f.GNS),
        z ((f.toPreGNS m : f.PreGNS) : f.GNS)⟫_ℂ := by
    rw [hg, map_mul]
    simp only [mul_apply_eq_comp, hΩ]
    rw [← mul_apply_eq_comp, hzπ (star m), mul_apply_eq_comp, map_star,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hΩ m]
  have hgpos (m : B) : 0 ≤ g (star m * m) := by
    rw [hg_square]
    exact hpos.inner_nonneg_right _
  have hgf (m : B) : g (star m * m) ≤ f (star m * m) := by
    rw [← sub_nonneg, hg_square]
    have h := hcomp.inner_nonneg_right ((f.toPreGNS m : f.PreGNS) : f.GNS)
    simpa only [sub_apply, one_apply_eq_self,
      inner_sub_right, sub_zero, UniformSpace.Completion.inner_coe,
      PositiveLinearMap.preGNS_inner_def,
      PositiveLinearMap.ofPreGNS_toPreGNS] using h
  have hgtr (m n : B) : g (m * n) = g (n * m) := by
    rw [hg, hg, map_mul, map_mul]
    simp only [mul_apply_eq_comp]
    calc
      ⟪Ω, z (f.gnsStarAlgHom m (f.gnsStarAlgHom n Ω))⟫_ℂ =
          ⟪f.gnsStarAlgHom (star m) Ω, z (f.gnsStarAlgHom n Ω)⟫_ℂ := by
            rw [← mul_apply_eq_comp, hzπ m, mul_apply_eq_comp]
            simp only [map_star, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪R (star m) Ω, z (f.gnsStarAlgHom n Ω)⟫_ℂ := by rw [hRΩ]
      _ = ⟪Ω, R m (z (f.gnsStarAlgHom n Ω))⟫_ℂ := by
            rw [← hRstar m, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪Ω, z (R m (f.gnsStarAlgHom n Ω))⟫_ℂ := by
            change ⟪Ω, (R m * z) (f.gnsStarAlgHom n Ω)⟫_ℂ =
              ⟪Ω, (z * R m) (f.gnsStarAlgHom n Ω)⟫_ℂ
            rw [← hzR m]
      _ = ⟪Ω, z (f.gnsStarAlgHom n (R m Ω))⟫_ℂ := by
            have hmn : R m (f.gnsStarAlgHom n Ω) =
                f.gnsStarAlgHom n (R m Ω) := by
              change (R m * f.gnsStarAlgHom n) Ω =
                (f.gnsStarAlgHom n * R m) Ω
              rw [← hRcomm m n]
            rw [hmn]
      _ = ⟪f.gnsStarAlgHom (star n) Ω, z (R m Ω)⟫_ℂ := by
            rw [← mul_apply_eq_comp, hzπ n, mul_apply_eq_comp]
            simp only [map_star, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪R (star n) Ω, z (R m Ω)⟫_ℂ := by rw [hRΩ (star n)]
      _ = ⟪f.gnsStarAlgHom (star n) Ω, z (f.gnsStarAlgHom m Ω)⟫_ℂ := by
            rw [hRΩ (star n), hRΩ m]
      _ = ⟪Ω, z (f.gnsStarAlgHom n (f.gnsStarAlgHom m Ω))⟫_ℂ := by
            rw [map_star, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_left]
            have hn : f.gnsStarAlgHom n (z (f.gnsStarAlgHom m Ω)) =
                z (f.gnsStarAlgHom n (f.gnsStarAlgHom m Ω)) := by
              change (f.gnsStarAlgHom n * z) (f.gnsStarAlgHom m Ω) =
                (z * f.gnsStarAlgHom n) (f.gnsStarAlgHom m Ω)
              rw [hzπ n]
            rw [hn]
  have hweighted := w_dominated_tracial_eq_smul f.toLinearMap g hf hgpos hgtr hgf
  let c : ℂ := g 1
  have hinner (x y : f.GNS) : ⟪x, z y⟫_ℂ = c * ⟪x, y⟫_ℂ := by
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp =>
      apply isClosed_eq <;>
        fun_prop
    | ih x y =>
      have h := LinearMap.congr_fun hweighted (star (f.ofPreGNS x) * f.ofPreGNS y)
      change ⟪Ω, z (f.gnsStarAlgHom
        (star (f.ofPreGNS x) * f.ofPreGNS y) Ω)⟫_ℂ =
          c * f (star (f.ofPreGNS x) * f.ofPreGNS y) at h
      rw [map_mul] at h
      simp only [mul_apply_eq_comp, hΩ] at h
      rw [← mul_apply_eq_comp, hzπ (star (f.ofPreGNS x)),
        mul_apply_eq_comp, map_star,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right] at h
      simpa only [hΩ, PositiveLinearMap.toPreGNS_ofPreGNS,
        UniformSpace.Completion.inner_coe, PositiveLinearMap.preGNS_inner_def] using h
  refine ⟨c, ?_⟩
  ext y
  change z y = c • y
  have hz0 : z y - c • y = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    calc
      ⟪z y - c • y, z y - c • y⟫_ℂ =
          ⟪z y - c • y, z y⟫_ℂ - c * ⟪z y - c • y, y⟫_ℂ := by
            simp only [inner_sub_right, inner_smul_right]
      _ = 0 := sub_eq_zero.mpr (hinner _ _)
  exact sub_eq_zero.mp hz0

lemma w_norm_le_half_add_shift_positive {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {z : H →L[ℂ] H}
    (hz : IsSelfAdjoint z) (hnorm : ‖z‖ ≤ (1 : ℝ) / 2) :
    (z + ((2 : ℂ)⁻¹ • 1)).IsPositive ∧ (((2 : ℂ)⁻¹ • 1) - z).IsPositive := by
  have hsymm : (z : H →ₗ[ℂ] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hz
  have hself2 : IsSelfAdjoint ((2 : ℂ)⁻¹ • (1 : H →L[ℂ] H)) := by
    apply IsSelfAdjoint.smul _ (IsSelfAdjoint.one _)
    norm_num [isSelfAdjoint_iff, Complex.star_def]
  have hbound (x : H) : ‖⟪x, z x⟫_ℂ‖ ≤ ‖x‖ ^ 2 / 2 := by
    calc
      ‖⟪x, z x⟫_ℂ‖ ≤ ‖x‖ * ‖z x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖z‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (z.le_opNorm x) (norm_nonneg _)
      _ ≤ ‖x‖ * ((1 / 2 : ℝ) * ‖x‖) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)) (norm_nonneg _)
      _ = ‖x‖ ^ 2 / 2 := by ring
  have hre (x : H) : -(‖x‖ ^ 2 / 2) ≤ (⟪x, z x⟫_ℂ).re := by
    have habs : |(⟪x, z x⟫_ℂ).re| ≤ ‖x‖ ^ 2 / 2 :=
      (Complex.abs_re_le_norm _).trans (hbound x)
    exact (neg_le_neg habs).trans (neg_abs_le _)
  have hplus (x : H) :
      (0 : ℂ) ≤ ((‖x‖ ^ 2 / 2 : ℝ) : ℂ) + ⟪x, z x⟫_ℂ := by
    rw [Complex.nonneg_iff]
    constructor
    · simp only [Complex.add_re, Complex.ofReal_re]
      have h := hre x
      linarith
    · have him : (⟪x, z x⟫_ℂ).im = 0 := hsymm.im_inner_self_apply (𝕜 := ℂ) x
      simpa only [Complex.add_im, Complex.ofReal_im, zero_add] using him.symm
  have hminus (x : H) :
      (0 : ℂ) ≤ ((‖x‖ ^ 2 / 2 : ℝ) : ℂ) - ⟪x, z x⟫_ℂ := by
    rw [Complex.nonneg_iff]
    constructor
    · have hre' : (⟪x, z x⟫_ℂ).re ≤ ‖x‖ ^ 2 / 2 :=
        (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hbound x))
      simp only [Complex.sub_re, Complex.ofReal_re]
      exact sub_nonneg.mpr hre'
    · have him : (⟪x, z x⟫_ℂ).im = 0 := hsymm.im_inner_self_apply (𝕜 := ℂ) x
      simp only [Complex.sub_im, Complex.ofReal_im, him, sub_zero]
  have hstar2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    exact map_natCast (starRingEnd ℂ) 2
  constructor
  · rw [ContinuousLinearMap.isPositive_iff']
    refine ⟨hz.add hself2, fun x => ?_⟩
    simpa [inner_add_left, inner_smul_left, inner_self_eq_norm_sq_to_K,
      hsymm.apply_clm x x, hstar2, div_eq_mul_inv, add_comm, mul_comm] using hplus x
  · rw [ContinuousLinearMap.isPositive_iff']
    refine ⟨hself2.sub hz, fun x => ?_⟩
    simpa [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K,
      hsymm.apply_clm x x, hstar2, div_eq_mul_inv, mul_comm] using hminus x

lemma w_gns_selfadjoint_central_eq_smul {B : Type} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (f : B →ₚ[ℂ] ℂ)
    (hf : f.toLinearMap ∈ (tracialStates B).extremePoints ℝ)
    (R : B → (f.GNS →L[ℂ] f.GNS))
    (hR : ∀ a (x : f.PreGNS), R a (x : f.GNS) =
      ((f.toPreGNS (f.ofPreGNS x * a) : f.PreGNS) : f.GNS))
    (hRstar : ∀ a, star (R a) = R (star a))
    (hRcomm : ∀ a b, f.gnsStarAlgHom b * R a = R a * f.gnsStarAlgHom b)
    {z : f.GNS →L[ℂ] f.GNS} (hz : IsSelfAdjoint z)
    (hzR : ∀ a, z * R a = R a * z)
    (hzπ : ∀ a, z * f.gnsStarAlgHom a = f.gnsStarAlgHom a * z) :
    ∃ c : ℂ, z = c • 1 := by
  let d : ℝ := 2 * (‖z‖ + 1)
  have hd : 0 < d := by dsimp [d]; positivity
  let u : f.GNS →L[ℂ] f.GNS := ((d⁻¹ : ℝ) : ℂ) • z
  have hu : IsSelfAdjoint u := by
    apply IsSelfAdjoint.smul _ hz
    simp [isSelfAdjoint_iff]
  have hunorm : ‖u‖ ≤ (1 : ℝ) / 2 := by
    rw [show ‖u‖ = d⁻¹ * ‖z‖ by
      simp [u, norm_smul, Real.norm_of_nonneg hd.le]]
    have hS : ‖z‖ + 1 ≠ 0 := by positivity
    calc
      d⁻¹ * ‖z‖ ≤ d⁻¹ * (‖z‖ + 1) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hd.le)
        linarith
      _ = 1 / 2 := by dsimp [d]; field_simp
  obtain ⟨hwpos, hwcomp0⟩ := w_norm_le_half_add_shift_positive hu hunorm
  let w : f.GNS →L[ℂ] f.GNS := u + (2 : ℂ)⁻¹ • 1
  have huR (a : B) : u * R a = R a * u := by
    simp only [u, smul_mul_assoc, mul_smul_comm]
    rw [hzR a]
  have huπ (a : B) : u * f.gnsStarAlgHom a = f.gnsStarAlgHom a * u := by
    simp only [u, smul_mul_assoc, mul_smul_comm]
    rw [hzπ a]
  have hwR (a : B) : w * R a = R a * w := by
    simp only [w, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    rw [huR a]
  have hwπ (a : B) : w * f.gnsStarAlgHom a = f.gnsStarAlgHom a * w := by
    simp only [w, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    rw [huπ a]
  have hwcomp : (1 - w).IsPositive := by
    rw [show 1 - w = (2 : ℂ)⁻¹ • 1 - u by dsimp [w]; module]
    exact hwcomp0
  obtain ⟨c, hc⟩ := w_gns_positive_central_eq_smul f hf R hR hRstar hRcomm hwR hwπ
    hwpos hwcomp
  have huc : u = (c - (2 : ℂ)⁻¹) • 1 := by
    calc
      u = w - (2 : ℂ)⁻¹ • 1 := by dsimp [w]; abel
      _ = c • 1 - (2 : ℂ)⁻¹ • 1 := by rw [hc]
      _ = (c - (2 : ℂ)⁻¹) • 1 := by rw [sub_smul]
  have hdu : (d : ℂ) • u = z := by
    simp [u, smul_smul, hd.ne']
  refine ⟨(d : ℂ) * (c - (2 : ℂ)⁻¹), ?_⟩
  rw [← hdu, huc, smul_smul]

/-- helper step of `extreme_gns_factor` (skeleton). -/
theorem w_extreme_gns_factor_s6 {B : Type} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (f : B →ₚ[ℂ] ℂ)
    (hf : f.toLinearMap ∈ (tracialStates B).extremePoints ℝ)
    {z : f.GNS →L[ℂ] f.GNS} (hz : z ∈ bicommutant (Set.range f.gnsStarAlgHom))
    (hcomm : ∀ a : (bicommutant (Set.range f.gnsStarAlgHom)).toStarSubalgebra,
      z * (a : f.GNS →L[ℂ] f.GNS) = (a : f.GNS →L[ℂ] f.GNS) * z) :
    ∃ c : ℂ, z = c • 1 := by
  obtain ⟨R, hR, hRstar, hRcomm⟩ := w_gns_right_multiplication f hf.1.2.2
  have hRmem (a : B) : R a ∈
      (↑(StarSubalgebra.centralizer ℂ (Set.range f.gnsStarAlgHom)) :
        Set (f.GNS →L[ℂ] f.GNS)) ∪
      star (↑(StarSubalgebra.centralizer ℂ (Set.range f.gnsStarAlgHom)) :
        Set (f.GNS →L[ℂ] f.GNS)) := by
    apply Set.mem_union_left
    intro y hy
    rcases hy with hy | hy
    · obtain ⟨b, hb⟩ := hy
      rw [← hb]
      exact hRcomm a b
    · obtain ⟨b, hb⟩ := hy
      have hy_eq : y = star (f.gnsStarAlgHom b) := by
        calc
          y = star (star y) := (star_star y).symm
          _ = star (f.gnsStarAlgHom b) := congrArg star hb.symm
      rw [hy_eq]
      simpa only [map_star] using hRcomm a (star b)
  have hπmem (b : B) :
      f.gnsStarAlgHom b ∈ bicommutant (Set.range f.gnsStarAlgHom) := by
    intro y hy
    rcases hy with hy | hy
    · exact (hy (f.gnsStarAlgHom b) (Or.inl ⟨b, rfl⟩)).symm
    · apply star_injective
      simp only [star_mul]
      simpa only [map_star] using
        hy (f.gnsStarAlgHom (star b)) (Or.inl ⟨star b, rfl⟩)
  have hzR (a : B) : z * R a = R a * z := (hz (R a) (hRmem a)).symm
  have hzπ (a : B) : z * f.gnsStarAlgHom a = f.gnsStarAlgHom a * z :=
    hcomm ⟨f.gnsStarAlgHom a, hπmem a⟩
  have hzstar : star z ∈ bicommutant (Set.range f.gnsStarAlgHom) := star_mem hz
  have hsR (a : B) : star z * R a = R a * star z := (hzstar (R a) (hRmem a)).symm
  have hsπ (a : B) : star z * f.gnsStarAlgHom a = f.gnsStarAlgHom a * star z := by
    apply star_injective
    calc
      star (star z * f.gnsStarAlgHom a) = star (f.gnsStarAlgHom a) * z := by
        rw [star_mul, star_star]
      _ = f.gnsStarAlgHom (star a) * z := by rw [map_star]
      _ = z * f.gnsStarAlgHom (star a) := (hzπ (star a)).symm
      _ = z * star (f.gnsStarAlgHom a) := by rw [map_star]
      _ = star (f.gnsStarAlgHom a * star z) := by rw [star_mul, star_star]
  let x : f.GNS →L[ℂ] f.GNS := (2 : ℂ)⁻¹ • (z + star z)
  let y : f.GNS →L[ℂ] f.GNS := (2 : ℂ)⁻¹ • ((-Complex.I) • (z - star z))
  have hhalf : IsSelfAdjoint ((2 : ℂ)⁻¹ : ℂ) := by
    norm_num [isSelfAdjoint_iff, Complex.star_def]
  have hx : IsSelfAdjoint x := by
    apply hhalf.smul
    simp
  have hy : IsSelfAdjoint y := by
    apply hhalf.smul
    rw [isSelfAdjoint_iff, star_smul, star_sub, star_star]
    simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg]
    module
  have hxR (a : B) : x * R a = R a * x := by
    simp only [x, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    rw [hzR a, hsR a]
  have hxπ (a : B) : x * f.gnsStarAlgHom a = f.gnsStarAlgHom a * x := by
    simp only [x, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    rw [hzπ a, hsπ a]
  have hyR (a : B) : y * R a = R a * y := by
    simp only [y, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    rw [hzR a, hsR a]
  have hyπ (a : B) : y * f.gnsStarAlgHom a = f.gnsStarAlgHom a * y := by
    simp only [y, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    rw [hzπ a, hsπ a]
  obtain ⟨cx, hcx⟩ := w_gns_selfadjoint_central_eq_smul f hf R hR hRstar hRcomm hx hxR hxπ
  obtain ⟨cy, hcy⟩ := w_gns_selfadjoint_central_eq_smul f hf R hR hRstar hRcomm hy hyR hyπ
  have hcoef : Complex.I * ((2 : ℂ)⁻¹ * -Complex.I) = (2 : ℂ)⁻¹ := by
    calc
      Complex.I * ((2 : ℂ)⁻¹ * -Complex.I) = (2 : ℂ)⁻¹ * (Complex.I * -Complex.I) := by ring
      _ = (2 : ℂ)⁻¹ := by simp [Complex.I_mul_I]
  refine ⟨cx + Complex.I * cy, ?_⟩
  calc
    z = x + Complex.I • y := by
      dsimp [x, y]
      simp only [smul_smul]
      rw [hcoef]
      module
    _ = cx • 1 + Complex.I • (cy • 1) := by rw [hcx, hcy]
    _ = (cx + Complex.I * cy) • 1 := by rw [smul_smul, add_smul]

/-- `lem:extreme-factor` Step 2. The GNS algebra of an extreme tracial state on a separable C*-algebra is a finite
factor on a separable Hilbert space. -/
theorem extreme_gns_factor {B : Type} [CStarAlgebra B] [TopologicalSpace.SeparableSpace B]
    (φ : B →ₗ[ℂ] ℂ) (hφ : φ ∈ (tracialStates B).extremePoints ℝ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℂ)
      (π : B →⋆ₐ[ℂ] M.toStarSubalgebra), IsFiniteFactor M τ ∧ ∀ b, τ (π b) = φ b := by
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  have hpos : ∀ a : B, 0 ≤ a → 0 ≤ φ a := by
    intro a ha
    rw [← CFC.sqrt_mul_sqrt_self a ha]
    simpa only [IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg a) |>.star_eq] using hφ.1.1 (CFC.sqrt a)
  let f : B →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ φ hpos
  have hfone : f 1 = 1 := hφ.1.2.1
  have hftrace : ∀ m n : B, f (m * n) = f (n * m) := hφ.1.2.2
  have hfext : f.toLinearMap ∈ (tracialStates B).extremePoints ℝ := hφ
  let Ω : f.GNS := ((f.toPreGNS (1 : B) : f.PreGNS) : f.GNS)
  obtain ⟨hΩ, hstate, hmem⟩ := w_extreme_gns_factor_s1 f hfone
  let M : VonNeumannAlgebra f.GNS := bicommutant (Set.range f.gnsStarAlgHom)
  let π : B →⋆ₐ[ℂ] M.toStarSubalgebra :=
    f.gnsStarAlgHom.codRestrict M.toStarSubalgebra (fun b => hmem b)
  let τ : M.toStarSubalgebra → ℂ := fun a => ⟪Ω, (a : f.GNS →L[ℂ] f.GNS) Ω⟫_ℂ
  let : TopologicalSpace.SeparableSpace f.GNS := w_extreme_gns_factor_s5 f
  refine ⟨f.GNS, inferInstance, inferInstance, inferInstance, inferInstance, M, τ, π, ?_, ?_⟩
  · refine
      { map_one := ?_
        map_add := ?_
        map_smul := ?_
        trace := ?_
        nonneg := ?_
        faithful := ?_
        normal := ?_
        factor := ?_ }
    · change ⟪Ω, Ω⟫_ℂ = 1
      rw [inner_self_eq_norm_sq_to_K, show ‖Ω‖ = 1 from hΩ]
      norm_num
    · intro a b
      change ⟪Ω, (a : f.GNS →L[ℂ] f.GNS) Ω + (b : f.GNS →L[ℂ] f.GNS) Ω⟫_ℂ =
        ⟪Ω, (a : f.GNS →L[ℂ] f.GNS) Ω⟫_ℂ + ⟪Ω, (b : f.GNS →L[ℂ] f.GNS) Ω⟫_ℂ
      rw [inner_add_right]
    · intro c a
      simp [τ]
    · intro a b
      exact w_extreme_gns_factor_s2 f hftrace (a : f.GNS →L[ℂ] f.GNS)
        (b : f.GNS →L[ℂ] f.GNS) a.property b.property
    · intro a
      change 0 ≤ ⟪Ω, (star (a : f.GNS →L[ℂ] f.GNS) * (a : f.GNS →L[ℂ] f.GNS)) Ω⟫_ℂ
      simp only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
      rw [inner_self_eq_norm_sq_to_K]
      positivity
    · intro a ha
      apply Subtype.ext
      exact w_extreme_gns_factor_s3 f hftrace a.property ha
    · obtain ⟨ξ, hξ, hsum⟩ := w_extreme_gns_factor_s4 Ω
      exact ⟨ξ, hξ, fun a => hsum (a : f.GNS →L[ℂ] f.GNS)⟩
    · intro z hz hcomm
      exact w_extreme_gns_factor_s6 f hfext hz hcomm
  · intro b
    exact hstate b

@[instance_reducible]
def w_traceCore {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (τ : A → ℂ) (hadd : ∀ a b, τ (a + b) = τ a + τ b)
    (hsmul : ∀ (c : ℂ) (a : A), τ (c • a) = c * τ a)
    (hnonneg : ∀ a, 0 ≤ τ (star a * a))
    (hfaithful : ∀ a, τ (star a * a) = 0 → a = 0) : InnerProductSpace.Core ℂ A where
  inner a b := τ (star a * b)
  conj_inner_symm a b := by
    have him (x : A) : (τ (star x * x)).im = 0 :=
      (Complex.nonneg_iff.mp (hnonneg x)).2.symm
    have hsum : τ (star (a + b) * (a + b)) =
        τ (star a * a) + τ (star a * b) + τ (star b * a) + τ (star b * b) := by
      simp only [star_add, add_mul, mul_add, hadd]
      ring
    have hi : τ (star (a + Complex.I • b) * (a + Complex.I • b)) =
        τ (star a * a) + Complex.I * τ (star a * b) -
          Complex.I * τ (star b * a) + τ (star b * b) := by
      simp only [star_add, star_smul, Complex.star_def, Complex.conj_I, add_mul, mul_add,
        smul_mul_assoc, mul_smul_comm, hadd, hsmul]
      have hii : Complex.I * (-Complex.I * τ (star b * b)) = τ (star b * b) := by
        calc
          Complex.I * (-Complex.I * τ (star b * b)) =
              -(Complex.I * Complex.I) * τ (star b * b) := by ring
          _ = τ (star b * b) := by rw [Complex.I_mul_I]; ring
      rw [hii]
      ring
    have hsum0 := him (a + b)
    have hi0 := him (a + Complex.I • b)
    rw [hsum] at hsum0
    rw [hi] at hi0
    have haa := him a
    have hbb := him b
    simp only [Complex.add_im, haa, hbb, zero_add] at hsum0
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, haa, hbb, zero_add, one_mul, zero_mul] at hi0
    apply Complex.ext
    · simp only [Complex.conj_re]
      linarith
    · simp only [Complex.conj_im]
      linarith
  re_inner_nonneg a := (Complex.nonneg_iff.mp (hnonneg a)).1
  add_left a b c := by simp only [star_add, add_mul, hadd]
  smul_left a b c := by
    change τ (star (c • a) * b) = star c * τ (star a * b)
    rw [star_smul, smul_mul_assoc, hsmul]
  definite a ha := by
    change τ (star a * a) = 0 at ha
    exact hfaithful a ha

lemma w_hasOrthogonalProjection_of_finiteDimensional {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (K : Submodule ℂ E) :
    K.HasOrthogonalProjection := by
  let : CompleteSpace K := FiniteDimensional.complete ℂ K
  infer_instance

lemma w_isSimpleRing_of_finiteFactor {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {τ : M.toStarSubalgebra → ℂ} (hM : IsFiniteFactor M τ)
    (hfin : FiniteDimensional ℂ M.toStarSubalgebra) : IsSimpleRing M.toStarSubalgebra := by
  let : FiniteDimensional ℂ M.toStarSubalgebra := hfin
  let A := M.toStarSubalgebra
  have htau0 : τ 0 = 0 := by simpa using hM.map_smul 0 0
  have hone_ne : (1 : A) ≠ 0 := by
    intro h
    have hmap1 := hM.map_one
    rw [h, htau0] at hmap1
    exact zero_ne_one hmap1
  let : Nontrivial A := ⟨⟨1, 0, hone_ne⟩⟩
  let core : InnerProductSpace.Core ℂ A :=
    w_traceCore τ hM.map_add hM.map_smul hM.nonneg hM.faithful
  let na : NormedAddCommGroup A :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (cd := core)
  let : @InnerProductSpace ℂ A _ na.toSeminormedAddCommGroup :=
    InnerProductSpace.ofCore { core with }
  let : CompleteSpace A := FiniteDimensional.complete ℂ A
  have hinner (a b : A) : ⟪a, b⟫_ℂ = τ (star a * b) := rfl
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  let J : Submodule ℂ A :=
    { carrier := I
      zero_mem' := I.zero_mem
      add_mem' := fun ha hb => I.add_mem ha hb
      smul_mem' := by
        intro c a ha
        rw [Algebra.smul_def]
        exact I.mul_mem_left _ _ ha }
  let : J.HasOrthogonalProjection := w_hasOrthogonalProjection_of_finiteDimensional J
  have hp_left (a b : A) : J.starProjection (a * b) = a * J.starProjection b := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact I.mul_mem_left _ _ (J.starProjection_apply_mem b)
    · intro w hw
      rw [← mul_sub]
      calc
        ⟪a * (b - J.starProjection b), w⟫_ℂ =
            ⟪b - J.starProjection b, star a * w⟫_ℂ := by
              simp only [hinner, star_mul, mul_assoc]
        _ = 0 := J.starProjection_inner_eq_zero _ _ (I.mul_mem_left _ _ hw)
  have hp_right (a b : A) : J.starProjection (a * b) = J.starProjection a * b := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact I.mul_mem_right _ _ (J.starProjection_apply_mem a)
    · intro w hw
      rw [← sub_mul]
      calc
        ⟪(a - J.starProjection a) * b, w⟫_ℂ =
            τ (star b * (star (a - J.starProjection a) * w)) := by
              simp only [hinner, star_mul, mul_assoc]
        _ = τ ((star (a - J.starProjection a) * w) * star b) := hM.trace _ _
        _ = ⟪a - J.starProjection a, w * star b⟫_ℂ := by
              simp only [hinner, mul_assoc]
        _ = 0 := J.starProjection_inner_eq_zero _ _ (I.mul_mem_right _ _ hw)
  let z : A := J.starProjection 1
  have hpz (a : A) : z * a = a * z := by
    calc
      z * a = J.starProjection (1 * a) := by simpa only [z] using (hp_right 1 a).symm
      _ = J.starProjection (a * 1) := by rw [one_mul, mul_one]
      _ = a * z := by simpa only [z] using hp_left a 1
  have hzI : z ∈ I := J.starProjection_apply_mem 1
  have hz2 : z * z = z := by
    calc
      z * z = J.starProjection (z * 1) := (hp_left z 1).symm
      _ = J.starProjection z := by rw [mul_one]
      _ = z := J.starProjection_eq_self_iff.mpr hzI
  obtain ⟨c, hc⟩ := hM.factor z z.property (fun a => congrArg Subtype.val (hpz a))
  have hzc : z = c • (1 : A) := Subtype.ext hc
  have h1ne : (1 : A) ≠ 0 := hone_ne
  have hs : (c * c) • (1 : A) = c • (1 : A) := by
    calc
      (c * c) • (1 : A) = (c • (1 : A)) * (c • (1 : A)) := by simp [mul_smul]
      _ = z * z := by rw [← hzc]
      _ = z := hz2
      _ = c • (1 : A) := hzc
  have hc2 : c * c = c := by
    have hs0 : (c * c - c) • (1 : A) = 0 := by rw [sub_smul, hs, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hs0).resolve_right h1ne)
  have hc01 : c = 0 ∨ c = 1 := by
    have hf : c * (c - 1) = 0 := by
      calc
        c * (c - 1) = c * c - c := by ring
        _ = 0 := sub_eq_zero.mpr hc2
    rcases mul_eq_zero.mp hf with hc0 | hc1
    · exact Or.inl hc0
    · exact Or.inr (sub_eq_zero.mp hc1)
  rcases hc01 with hc0 | hc1
  · left
    ext a
    constructor
    · intro ha
      have hfix := J.starProjection_eq_self_iff.mpr ha
      have hpzero : J.starProjection a = 0 := by
        calc
          J.starProjection a = J.starProjection (1 * a) := by rw [one_mul]
          _ = z * a := by simpa only [z] using hp_right 1 a
          _ = 0 := by rw [hzc, hc0, zero_smul, zero_mul]
      rw [hpzero] at hfix
      exact hfix.symm
    · intro ha
      exact ha ▸ I.zero_mem
  · right
    ext a
    constructor
    · intro ha
      trivial
    · intro ha
      have hpa : J.starProjection a = a := by
        calc
          J.starProjection a = J.starProjection (1 * a) := by rw [one_mul]
          _ = z * a := by simpa only [z] using hp_right 1 a
          _ = a := by rw [hzc, hc1, one_smul, one_mul]
      rw [← hpa]
      exact J.starProjection_apply_mem a

lemma w_trace_eq_ntr {d : ℕ} [NeZero d] (f : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ)
    (h1 : f 1 = 1) (htr : ∀ a b, f (a * b) = f (b * a))
    (x : Matrix (Fin d) (Fin d) ℂ) : f x = ntr x := by
  classical
  let i0 : Fin d := Fin.pos_iff_nonempty.mp (NeZero.pos d) |>.some
  have hdiag (i j : Fin d) : f (Matrix.single i i 1) = f (Matrix.single j j 1) := by
    simpa using htr (Matrix.single i j 1) (Matrix.single j i 1)
  have hoff (i j : Fin d) (hij : i ≠ j) : f (Matrix.single i j 1) = 0 := by
    have h := htr (Matrix.single i j 1) (Matrix.single j j 1)
    simpa [hij, Ne.symm hij] using h
  have hone : ∑ i : Fin d, f (Matrix.single i i 1) = 1 := by
    rw [← map_sum, Matrix.sum_single_one, h1]
  have hc : (d : ℂ) * f (Matrix.single i0 i0 1) = 1 := by
    simpa [hdiag _ i0] using hone
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hsingle (i j : Fin d) :
      f (Matrix.single i j 1) = if i = j then (d : ℂ)⁻¹ else 0 := by
    split_ifs with hij
    · subst j
      rw [hdiag i i0]
      field_simp
      simpa [mul_comm] using hc
    · exact hoff i j hij
  calc
    f x = ∑ i : Fin d, ∑ j : Fin d, x i j * f (Matrix.single i j 1) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single x]
      simp only [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [show Matrix.single i j (x i j) = x i j • Matrix.single i j 1 by simp,
        map_smul, smul_eq_mul]
    _ = ∑ i : Fin d, x i i * (d : ℂ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [hsingle]
    _ = ntr x := by rw [← Finset.sum_mul, ntr, Matrix.trace, mul_comm]; rfl

lemma w_trace_unique {A : Type} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    [IsSimpleRing A] (τ σ : A →ₗ[ℂ] ℂ) (hτ1 : τ 1 = 1) (hσ1 : σ 1 = 1)
    (hτtr : ∀ a b, τ (a * b) = τ (b * a)) (hσtr : ∀ a b, σ (a * b) = σ (b * a))
    (a : A) : τ a = σ a := by
  obtain ⟨d, hd, ⟨E⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed ℂ A
  let : NeZero d := hd
  have hτ : ∀ x : Matrix (Fin d) (Fin d) ℂ, τ (E.symm x) = ntr x := by
    apply w_trace_eq_ntr (τ.comp E.symm.toLinearMap)
    · simpa using hτ1
    · intro x y
      simpa using hτtr (E.symm x) (E.symm y)
  have hσ : ∀ x : Matrix (Fin d) (Fin d) ℂ, σ (E.symm x) = ntr x := by
    apply w_trace_eq_ntr (σ.comp E.symm.toLinearMap)
    · simpa using hσ1
    · intro x y
      simpa using hσtr (E.symm x) (E.symm y)
  calc
    τ a = τ (E.symm (E a)) := by rw [E.symm_apply_apply]
    _ = ntr (E a) := hτ (E a)
    _ = σ (E.symm (E a)) := (hσ (E a)).symm
    _ = σ a := by rw [E.symm_apply_apply]

lemma w_isMatricial_of_starAlgHom {A : Type} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
    {d : ℕ} (hd : 0 < d) (E : A →⋆ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hτ : ∀ a, τ a = ntr (E a)) {m : ℕ} (e : Fin m → A) : IsMatricial τ e := by
  refine ⟨pure 0, fun _ => d, fun _ j => E (e j), fun _ => hd, fun w => ?_⟩
  have hw : Challenge.wordEval (fun j => E (e j)) w = E (Challenge.wordEval e w) := by
    induction w with
    | nil => simp [Challenge.wordEval]
    | cons l w ih =>
      simp only [Challenge.wordEval, ih]
      split_ifs <;> simp only [map_star, map_mul]
  change Tendsto (fun _ : ℕ => ntr (Challenge.wordEval (fun j => E (e j)) w))
    (pure 0) (𝓝 (τ (Challenge.wordEval e w)))
  rw [hw, hτ]
  exact tendsto_const_nhds

/-- routine: Step 3. A finite factor of finite dimension is a matrix algebra with its normalised trace, so
every tracial state that factors through it is matricial. -/
theorem matricial_of_finiteDimensional {B : Type} [CStarAlgebra B] {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {τ : M.toStarSubalgebra → ℂ} (hM : IsFiniteFactor M τ)
    (hfin : FiniteDimensional ℂ M.toStarSubalgebra) (π : B →⋆ₐ[ℂ] M.toStarSubalgebra)
    (φ : B →ₗ[ℂ] ℂ) (hφ : ∀ b, τ (π b) = φ b) {m : ℕ} (e : Fin m → B) :
    IsMatricial φ e := by
  let A := M.toStarSubalgebra
  have hsimple : IsSimpleRing A := w_isSimpleRing_of_finiteFactor hM hfin
  have htau0 : τ 0 = 0 := by simpa using hM.map_smul 0 0
  have hone_ne : (1 : A) ≠ 0 := by
    intro h
    have hmap1 := hM.map_one
    rw [h, htau0] at hmap1
    exact zero_ne_one hmap1
  let : Nontrivial A := ⟨⟨1, 0, hone_ne⟩⟩
  let : FiniteDimensional ℂ A := hfin
  let : IsSimpleRing A := hsimple
  let core : InnerProductSpace.Core ℂ A :=
    w_traceCore τ hM.map_add hM.map_smul hM.nonneg hM.faithful
  let na : NormedAddCommGroup A :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (cd := core)
  let : @InnerProductSpace ℂ A _ na.toSeminormedAddCommGroup :=
    InnerProductSpace.ofCore { core with }
  have hinner (a b : A) : ⟪a, b⟫_ℂ = τ (star a * b) := rfl
  let L : A →⋆ₐ[ℂ] (A →ₗ[ℂ] A) :=
    { Algebra.lmul ℂ A with
      map_star' := by
        intro a
        rw [LinearMap.star_eq_adjoint]
        apply (LinearMap.eq_adjoint_iff _ _).mpr
        intro x y
        change τ (star (star a * x) * y) = τ (star x * (a * y))
        simp only [star_mul, star_star, mul_assoc] }
  let N : ℕ := Module.finrank ℂ A
  let b : OrthonormalBasis (Fin N) ℂ A := stdOrthonormalBasis ℂ A
  let E0 : A →⋆ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    (LinearMap.toMatrixOrthonormal b).toStarAlgHom.comp L
  have hN : 0 < N := Module.finrank_pos
  let ρ : A →ₗ[ℂ] ℂ :=
    { toFun := fun a => ntr (E0 a)
      map_add' := by
        intro a b
        simp only [map_add, ntr, Matrix.trace_add, mul_add]
      map_smul' := by
        intro c a
        simp only [map_smul, ntr, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hρ1 : ρ 1 = 1 := by
    change ntr (E0 1) = 1
    simp [ntr, Matrix.trace_one, hN0]
  have hρtr : ∀ a b : A, ρ (a * b) = ρ (b * a) := by
    intro a b
    change ntr (E0 (a * b)) = ntr (E0 (b * a))
    simp only [map_mul, ntr]
    rw [Matrix.trace_mul_comm]
  let τL : A →ₗ[ℂ] ℂ :=
    { toFun := τ
      map_add' := hM.map_add
      map_smul' := by
        intro c a
        simpa only [smul_eq_mul, RingHom.id_apply] using hM.map_smul c a }
  have hu (a : A) : τL a = ρ a :=
    w_trace_unique τL ρ hM.map_one hρ1 hM.trace hρtr a
  apply w_isMatricial_of_starAlgHom hN (E0.comp π)
  intro a
  calc
    φ a = τ (π a) := (hφ a).symm
    _ = ρ (π a) := hu (π a)
    _ = ntr ((E0.comp π) a) := rfl

end NonmatricialTrace.Connes
