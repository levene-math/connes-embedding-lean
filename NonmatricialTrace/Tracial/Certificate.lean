/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Modifications copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick, Rupert Levene

This file is a modification of `MIPRE/Foundations/Tsirelson/Certificate.lean`,
`MIPRE/Foundations/Tsirelson/Positivstellensatz.lean` of MIPRE
(https://github.com/vidick/MIPRE-formalization, commit 5926bdff5db621f44682a101007ef2fe3ae8d970,
Apache 2.0). Changes: the decomposition and rounding of cone elements, the residual, and the
soundness and completeness of certificates are adapted from the commuting-operator value to the
tracial value, with an additional summand of commutators of words. The bounds on the tracial value
in the middle of the file are new.
-/
module

public import MIPRE.Foundations.Tsirelson.Certificate
public import MIPRE.Foundations.Tsirelson.Closed
public import NonmatricialTrace.Tracial.Positivstellensatz
public import NonmatricialTrace.Tracial.WordCommutators

@[expose] public section

/-!
# Exact certificates for the value on tracial game-algebra states

A tracial certificate consists of hermitian squares, ideal monomials for the
**ordinary** game relations, and scalar-linear commutator summands. The last
must not be enlarged to a two-sided ideal: a general tracial state need not
vanish on `u * [a,b] * v`.

`tracialConeValue` is the supremum over states of the linear-commutator cone.
Its relation to `commValue` is established separately.

This file adapts the soundness and completeness of exact certificates in
`MIPRE/Foundations/Tsirelson/Certificate.lean` to the tracial cone. It reuses the dominance and
rounding lemmas of that file. The word-commutator summand has no counterpart there.
-/

noncomputable section

namespace NonmatricialTrace.Tracial

open MIPRE MIPRE.Tsirelson

namespace Tsirelson

open NCPoly ComplexConjugate

section LinearCommutators

variable {G : Type*}

/-- A tracial cone state kills every linear commutator expression. -/
theorem map_wordCommutatorPoly {X A : Type*} [Fintype A]
    {L : NCPoly (SyncGen X A) →ₗ[ℂ] ℂ} (hL : IsTracialConeState L)
    (γ : List (ℂ × FreeMonoid (SyncGen X A) × FreeMonoid (SyncGen X A))) :
    L (wordCommutatorPoly γ) = 0 := by
  induction γ with
  | nil => simp
  | cons t γ ih =>
    rw [wordCommutatorPoly_cons, map_add, ih, map_smul, hL.map_commutator, smul_zero,
      add_zero]

/-- Rounding only the scalars of linear commutator terms. -/
def roundWordCommutator (N : ℕ) (γ : List (ℂ × FreeMonoid G × FreeMonoid G)) :
    List (ℂ × FreeMonoid G × FreeMonoid G) :=
  γ.map fun t => (roundC ((N : ℂ) ^ 2 * t.1), t.2)

/-- Rounding scalar-linear commutator terms has the same error estimate as for
an ideal monomial, with the bracket's `ℓ¹` norm as the coefficient cost. -/
theorem l1_sq_smul_wordCommutatorPoly_sub_le (N : ℕ)
    (γ : List (ℂ × FreeMonoid G × FreeMonoid G)) :
    l1 (((N : ℂ) ^ 2) • wordCommutatorPoly γ -
      wordCommutatorPoly (roundWordCommutator N γ)) ≤
    (γ.map fun t =>
      l1 (single t.2.1 1 * single t.2.2 1 - single t.2.2 1 * single t.2.1 1)).sum := by
  induction γ with
  | nil => simp [roundWordCommutator]
  | cons t γ ih =>
    simp only [roundWordCommutator, List.map_cons, wordCommutatorPoly_cons,
      List.sum_cons] at ih ⊢
    rw [smul_add, add_sub_add_comm]
    refine (l1_add_le _ _).trans (add_le_add ?_ ih)
    have h := l1_sq_smul_sub_roundC_le N t.1 (1 : FreeMonoid G) 1
      (single t.2.1 1 * single t.2.2 1 - single t.2.2 1 * single t.2.1 1)
    have hm : (single (1 : FreeMonoid G) 1) *
          (single t.2.1 1 * single t.2.2 1 - single t.2.2 1 * single t.2.1 1) *
        (single (1 : FreeMonoid G) 1) =
          single t.2.1 1 * single t.2.2 1 - single t.2.2 1 * single t.2.1 1 := by
      change (1 : NCPoly G) *
        (single t.2.1 1 * single t.2.2 1 - single t.2.2 1 * single t.2.1 1) * 1 = _
      simp
    rwa [hm] at h

/-- **Decomposition of the linear-commutator cone.** Ordinary ideal monomials
may carry surrounding words; the added commutator terms may not. -/
theorem exists_decomp_of_mem_tracialCone {X A : Type*} [Fintype A]
    {m : NCPoly (SyncGen X A)} (hm : m ∈ tracialCone X A) :
    ∃ (σ : List (Option (SyncGen X A) × NCPoly (SyncGen X A)))
      (ι : List (ℂ × FreeMonoid (SyncGen X A) × {ρ // ρ ∈ syncRels X A} ×
        FreeMonoid (SyncGen X A)))
      (γ : List (ℂ × FreeMonoid (SyncGen X A) × FreeMonoid (SyncGen X A)))
      (a : NCPoly (SyncGen X A)),
      star a = -a ∧ m = sosPoly σ + idealPoly ι + wordCommutatorPoly γ + a := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    rcases hx with hx | ⟨c, u, v, rfl⟩
    · obtain ⟨σ, j, a, hj, ha, rfl⟩ := exists_decomp_of_mem_qmod hx
      obtain ⟨ι, rfl⟩ := exists_idealPoly_eq_of_mem_relSpan hj
      exact ⟨σ, ι, [], a, ha, by simp⟩
    · obtain ⟨γ, hγ⟩ := exists_wordCommutatorPoly_smul c u v
      exact ⟨[], [], γ, 0, by simpa using hγ.symm⟩
  | zero => exact ⟨[], [], [], 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨σ₁, ι₁, γ₁, a₁, ha₁, rfl⟩ := hx
    obtain ⟨σ₂, ι₂, γ₂, a₂, ha₂, rfl⟩ := hy
    refine ⟨σ₁ ++ σ₂, ι₁ ++ ι₂, γ₁ ++ γ₂, a₁ + a₂, by rw [star_add, ha₁, ha₂]; abel, ?_⟩
    simp only [sosPoly_append, idealPoly_append, wordCommutatorPoly_append]
    abel
  | smul c x _ hx =>
    obtain ⟨σ, ι, γ, a, ha, rfl⟩ := hx
    have hr : ∀ z : NCPoly (SyncGen X A), c • z = ((c : ℝ) : ℂ) • z := fun _ => rfl
    have hsq : conj ((Real.sqrt c : ℝ) : ℂ) * ((Real.sqrt c : ℝ) : ℂ) = ((c : ℝ) : ℂ) := by
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt c.2]
    refine ⟨σ.map fun p => (p.1, ((Real.sqrt c : ℝ) : ℂ) • p.2),
      ι.map fun t => (((c : ℝ) : ℂ) * t.1, t.2),
      γ.map fun t => (((c : ℝ) : ℂ) * t.1, t.2), ((c : ℝ) : ℂ) • a,
      by rw [star_smul, ha, smul_neg, Complex.star_def, Complex.conj_ofReal], ?_⟩
    rw [hr, sosPoly_map_smul, hsq, idealPoly_map_mul, wordCommutatorPoly_map_mul,
      smul_add, smul_add, smul_add]

end LinearCommutators

section Value

variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A]

/-- The game value on states of the linear-commutator cone. -/
noncomputable def tracialConeValue (G : SynchronousGame X A) : ℝ :=
  ⨆ L : {L : NCPoly (SyncGen X A) →ₗ[ℂ] ℂ // IsTracialConeState L},
    (L.1 (syncGamePoly G)).re

omit [Fintype X] [DecidableEq A] in
/-- Normalisation of the unique synchronous measurement family. -/
theorem map_sum_syncE {L : NCPoly (SyncGen X A) →ₗ[ℂ] ℂ} (hL : IsTracialConeState L)
    (x : X) : L (∑ a, syncE x a) = 1 := by
  have hz := hL.toIsConeState.map_eq_zero_of_mem_relSpan
    (sum_eG_sub_one_mem_relSpan (Y := Empty) (B := Empty) x)
  rw [map_sub, hL.map_one, sub_eq_zero] at hz
  have heq : (∑ a : A, syncE x a) =
      ∑ a : A, eG (X := X) (Y := Empty) (A := A) (B := Empty) x a := by
    rfl
  rw [heq]
  exact hz

omit [Fintype X] [DecidableEq A] in
/-- Normalisation belongs to the projective relation ideal. -/
theorem sum_syncE_sub_one_mem_syncRelSpan {L : NCPoly (SyncGen X A) →ₗ[ℂ] ℂ}
    (_hL : IsTracialConeState L) (x : X) :
    (∑ a, syncE x a) - 1 ∈ NCPoly.relSpan (syncRels X A) :=
  base_relSpan_le_syncRelSpan X A
    (sum_eG_sub_one_mem_relSpan (Y := Empty) (B := Empty) x)

omit [Fintype X] [DecidableEq A] in
/-- Right multiplication by a fixed outcome preserves normalised PVM states. -/
theorem map_mul_sum_syncE {L : NCPoly (SyncGen X A) →ₗ[ℂ] ℂ}
    (hL : IsTracialConeState L) (x y : X) (a : A) :
    L (syncE x a * ∑ b, syncE y b) = L (syncE x a) := by
  classical
  have hz := hL.map_eq_zero_of_mem_syncRelSpan
    (NCPoly.mul_mem_relSpan (sum_syncE_sub_one_mem_syncRelSpan hL y) (syncE x a) 1)
  rw [mul_one, mul_sub, map_sub, mul_one] at hz
  exact sub_eq_zero.mp hz

/-- The real part of the game polynomial, expanded as the tracial game value. -/
theorem re_map_syncGamePoly {L : NCPoly (SyncGen X A) →ₗ[ℂ] ℂ}
    (G : SynchronousGame X A) : (L (syncGamePoly G)).re =
      ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * (if G.D x y a b then 1 else 0) *
        (L (syncE x a * syncE y b)).re := by
  rw [syncGamePoly]
  simp only [map_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  cases G.D x y a b <;> simp

omit [Fintype X] [DecidableEq A] in
/-- Right-wrapped idempotence follows from normalisation and orthogonality. -/
theorem map_syncE_mul_self_mul {L : NCPoly (SyncGen X A) →ₗ[ℂ] ℂ}
    (hL : IsTracialConeState L) (x : X) (a : A) (z : NCPoly (SyncGen X A)) :
    L (syncE x a * syncE x a * z) = L (syncE x a * z) := by
  classical
  calc
    L (syncE x a * syncE x a * z) = ∑ b : A, L (syncE x b * syncE x a * z) := by
      symm
      apply Finset.sum_eq_single a
      · intro b _ hba
        simpa only [one_mul] using hL.map_eq_zero_of_mem_syncRelSpan
          (NCPoly.mul_mem_relSpan (syncOrth_mem_relSpan x hba) 1 z)
      · intro ha
        exact False.elim (ha (Finset.mem_univ a))
    _ = L (syncE x a * z) := by
      rw [← map_sum, ← Finset.sum_mul, ← Finset.sum_mul]
      have hz := hL.map_eq_zero_of_mem_syncRelSpan
        (NCPoly.mul_mem_relSpan (sum_syncE_sub_one_mem_syncRelSpan hL x) 1 (syncE x a * z))
      have hz' : L ((∑ b, syncE x b) * syncE x a * z - syncE x a * z) = 0 := by
        simpa only [one_mul, sub_mul, mul_assoc, map_sub] using hz
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact hz'

omit [Fintype X] [DecidableEq A] in
/-- Products of two entries of the synchronous family have nonnegative trace. -/
theorem re_map_syncE_mul_nonneg {L : NCPoly (SyncGen X A) →ₗ[ℂ] ℂ}
    (hL : IsTracialConeState L) (x y : X) (a b : A) :
    0 ≤ (L (syncE x a * syncE y b)).re := by
  have heq : L (syncE x a * syncE y b) = L (star (syncE x a) * syncE y b * syncE x a) := by
    rw [show star (syncE x a) = syncE x a by simp [syncE],
      hL.map_mul_comm (syncE x a * syncE y b) (syncE x a)]
    conv_rhs => rw [← mul_assoc, map_syncE_mul_self_mul hL x a]
  rw [heq]
  apply hL.re_nonneg
  apply syncCone_le_tracialCone
  exact NCPoly.star_mul_mul_mem_qmod_of_mem
    (NCPoly.gen_mem_qmod (R := syncRels X A) (Sum.inl (y, b))) (syncE x a)

omit [Fintype X] [DecidableEq A] in
/-- The sum of all response probabilities at a fixed question pair is one. -/
theorem sum_re_map_syncE_mul {L : NCPoly (SyncGen X A) →ₗ[ℂ] ℂ}
    (hL : IsTracialConeState L) (x y : X) :
    ∑ a, ∑ b, (L (syncE x a * syncE y b)).re = 1 := by
  have hlin : ∑ a, ∑ b, L (syncE x a * syncE y b) = 1 := by
    have ha (a : A) : ∑ b, L (syncE x a * syncE y b) = L (syncE x a) := by
      rw [← map_sum, ← Finset.mul_sum, map_mul_sum_syncE hL x y a]
    simp_rw [ha]
    rw [← map_sum, map_sum_syncE hL x]
  have h := congrArg Complex.re hlin
  simpa [Complex.re_sum] using h

/-- The one-family game value of any enlarged-cone state is nonnegative. -/
theorem re_map_syncGamePoly_nonneg {L : NCPoly (SyncGen X A) →ₗ[ℂ] ℂ}
    (hL : IsTracialConeState L) (G : SynchronousGame X A) :
    0 ≤ (L (syncGamePoly G)).re := by
  rw [re_map_syncGamePoly]
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  have hind : (0 : ℝ) ≤ if G.D x y a b then 1 else 0 := by split_ifs <;> norm_num
  exact mul_nonneg (mul_nonneg (G.μ_nonneg x y) hind) (re_map_syncE_mul_nonneg hL x y a b)

/-- The one-family game value of any enlarged-cone state is at most one. -/
theorem re_map_gamePoly_le_one_of_tracial
    {L : NCPoly (SyncGen X A) →ₗ[ℂ] ℂ} (hL : IsTracialConeState L)
    (G : SynchronousGame X A) : (L (syncGamePoly G)).re ≤ 1 := by
  rw [re_map_syncGamePoly]
  calc _ ≤ ∑ x, ∑ y, G.μ x y * ∑ a, ∑ b, (L (syncE x a * syncE y b)).re := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        cases hD : G.D x y a b with
        | false =>
          simpa [hD] using mul_nonneg (G.μ_nonneg x y) (re_map_syncE_mul_nonneg hL x y a b)
        | true => simp
    _ = 1 := by
      simp_rw [sum_re_map_syncE_mul hL, mul_one]
      exact G.μ_sum_one

/-- The tracial cone value is nonnegative. -/
theorem tracialConeValue_nonneg (G : SynchronousGame X A) : 0 ≤ tracialConeValue G :=
  Real.iSup_nonneg fun L => re_map_syncGamePoly_nonneg L.2 G

/-- Values of tracial cone states are bounded above. -/
theorem bddAbove_range_tracialConeState (G : SynchronousGame X A) :
    BddAbove (Set.range fun
      L : {L : NCPoly (SyncGen X A) →ₗ[ℂ] ℂ // IsTracialConeState L} =>
        (L.1 (syncGamePoly G)).re) :=
  ⟨1, by rintro _ ⟨L, rfl⟩; exact re_map_gamePoly_le_one_of_tracial L.2 G⟩

/-- Every state value is at most the tracial cone value. -/
theorem re_map_gamePoly_le_tracialConeValue
    {L : NCPoly (SyncGen X A) →ₗ[ℂ] ℂ} (hL : IsTracialConeState L)
    (G : SynchronousGame X A) : (L (syncGamePoly G)).re ≤ tracialConeValue G :=
  le_ciSup (bddAbove_range_tracialConeState G) ⟨L, hL⟩

/-- The residual of a scaled tracial certificate. -/
def tracialResidual (G : SynchronousGame X A) (κ r : ℝ) (N : ℕ)
    (σ : List (Option (SyncGen X A) × NCPoly (SyncGen X A)))
    (ι : List (ℂ × FreeMonoid (SyncGen X A) × {ρ // ρ ∈ syncRels X A} ×
      FreeMonoid (SyncGen X A)))
    (γ : List (ℂ × FreeMonoid (SyncGen X A) × FreeMonoid (SyncGen X A))) :
    NCPoly (SyncGen X A) :=
  ((N : ℂ) ^ 2) • ((κ * r) • (1 : NCPoly (SyncGen X A)) - κ • syncGamePoly G) -
    sosPoly σ - idealPoly ι - wordCommutatorPoly γ

/-- Soundness at the supremum, assuming that the tracial cone states are nonempty.
This holds by `nonempty_tracialConeState`. -/
theorem tracialConeValue_lt_of_certificate
    [Nonempty {L : NCPoly (SyncGen X A) →ₗ[ℂ] ℂ // IsTracialConeState L}]
    (G : SynchronousGame X A) {κ r : ℝ} (hκ : 0 < κ) {N : ℕ} (hN : 1 ≤ N)
    (σ : List (Option (SyncGen X A) × NCPoly (SyncGen X A)))
    (ι : List (ℂ × FreeMonoid (SyncGen X A) × {ρ // ρ ∈ syncRels X A} ×
      FreeMonoid (SyncGen X A)))
    (γ : List (ℂ × FreeMonoid (SyncGen X A) × FreeMonoid (SyncGen X A)))
    (hdom : Dominant (tracialResidual G κ r N σ ι γ + star (tracialResidual G κ r N σ ι γ))) :
    tracialConeValue G < r := by
  classical
  have hN0 : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  set κ' := N ^ 2 * κ with hκ'def
  have hκ' : 0 < κ' := mul_pos hN0 hκ
  have hreal : ∀ (c : ℝ) (x : NCPoly (SyncGen X A)), c • x = (c : ℂ) • x := fun _ _ => rfl
  set T := (κ' * r) • (1 : NCPoly (SyncGen X A)) - κ' • syncGamePoly G -
    sosPoly σ - idealPoly ι - wordCommutatorPoly γ with hTdef
  have hT : T = tracialResidual G κ r N σ ι γ := by
    rw [hTdef, tracialResidual, hreal, hreal, hreal, hreal, smul_sub, smul_smul, smul_smul,
      hκ'def]
    push_cast
    ring_nf
  rw [← hT, dominant_iff] at hdom
  set δ := ((T + star T).coeff 1).re - ∑ w ∈ (T + star T).coeff.support.erase 1,
    (|((T + star T).coeff w).re| + |((T + star T).coeff w).im|)
  have hδpos : 0 < δ := sub_pos.mpr hdom
  have hmargin : 0 < δ / (2 * κ') := div_pos hδpos (mul_pos (by norm_num) hκ')
  suffices hle : tracialConeValue G ≤ r - δ / (2 * κ') by linarith
  refine ciSup_le fun L => ?_
  have hδ : δ ≤ (L.1 (T + star T)).re :=
    re_map_ge_of_norm_le L.1 L.2.map_one L.2.toIsConeState.norm_map_single_one_le _
  have hherm : (L.1 (T + star T)).re = 2 * (L.1 T).re := by
    rw [map_add, L.2.map_star, Complex.add_re, Complex.conj_re]
    ring
  have hsos : 0 ≤ (L.1 (sosPoly σ)).re :=
    L.2.re_nonneg _ (cone_le_tracialCone X A (sosPoly_mem_qmod σ))
  have hj0 : L.1 (idealPoly ι) = 0 :=
    L.2.map_eq_zero_of_mem_syncRelSpan (idealPoly_mem_relSpan ι)
  have hγ0 : L.1 (wordCommutatorPoly γ) = 0 := map_wordCommutatorPoly L.2 γ
  have heval : (L.1 T).re = κ' * r - κ' * (L.1 (syncGamePoly G)).re - (L.1 (sosPoly σ)).re := by
    rw [hTdef, map_sub, map_sub, map_sub, map_sub, hreal, hreal, map_smul, map_smul,
      L.2.map_one, hj0, hγ0]
    simp
  have hbound : δ ≤ 2 * κ' * (r - (L.1 (syncGamePoly G)).re) := by nlinarith
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (mul_pos (by norm_num) hκ')]
  linarith


/-- **Completeness of Gaussian-integer tracial certificates.** The `N²` scale
supplies a positive residual margin after coefficientwise rounding. -/
theorem exists_tracialCertificate_of_lt (G : SynchronousGame X A) {κ r : ℝ} (hκ : 0 < κ)
    (hlt : tracialConeValue G < r) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ (σ : List (Option (SyncGen X A) × NCPoly (SyncGen X A)))
      (ι : List (ℂ × FreeMonoid (SyncGen X A) × {ρ // ρ ∈ syncRels X A} ×
        FreeMonoid (SyncGen X A)))
      (γ : List (ℂ × FreeMonoid (SyncGen X A) × FreeMonoid (SyncGen X A))),
      (∀ p ∈ σ, ∀ w, ∃ m n : ℤ, p.2.coeff w = m + n * Complex.I) ∧
      (∀ t ∈ ι, ∃ m n : ℤ, t.1 = m + n * Complex.I) ∧
      (∀ t ∈ γ, ∃ m n : ℤ, t.1 = m + n * Complex.I) ∧
      Dominant (tracialResidual G κ r N σ ι γ + star (tracialResidual G κ r N σ ι γ)) := by
  obtain ⟨r', hr'1, hr'2⟩ := exists_between hlt
  have hstates : ∀ L : NCPoly (SyncGen X A) →ₗ[ℂ] ℂ, IsTracialConeState L →
      (L (syncGamePoly G)).re < r' := fun L hL =>
    (re_map_gamePoly_le_tracialConeValue hL G).trans_lt hr'1
  have hm := PointedCone.smul_mem _ hκ.le
    (sub_gamePoly_mem_tracialCone_of_forall_lt G hstates)
  obtain ⟨σ₀, ι₀, γ₀, a, ha, hdec⟩ := exists_decomp_of_mem_tracialCone hm
  set ε := κ * (r - r') with hεdef
  have hε : 0 < ε := mul_pos hκ (sub_pos.mpr hr'2)
  have hh₀ : (κ * r) • (1 : NCPoly (SyncGen X A)) - κ • syncGamePoly G =
      ε • 1 + (sosPoly σ₀ + idealPoly ι₀ + wordCommutatorPoly γ₀ + a) := by
    rw [← hdec, hεdef]
    module
  set C := (σ₀.map fun p => 2 * (p.2.coeff.support.card : ℝ) * l1 p.2 +
    (p.2.coeff.support.card : ℝ) ^ 2).sum + (ι₀.map fun t => l1 t.2.2.1.1).sum +
    (γ₀.map fun t =>
      l1 (single t.2.1 1 * single t.2.2 1 - single t.2.2 1 * single t.2.1 1)).sum with hC
  obtain ⟨n, hn⟩ := exists_nat_gt (C / ε)
  have hN1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
  have hNC : C < ((n + 1 : ℕ) : ℝ) * ε := by
    rw [div_lt_iff₀ hε] at hn
    push_cast
    nlinarith
  refine ⟨n + 1, hN1, roundSos (n + 1) σ₀, roundIdeal (n + 1) ι₀,
    roundWordCommutator (n + 1) γ₀, ?_, ?_, ?_, ?_⟩
  · intro p hp w
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact exists_coeff_roundPoly_eq _ _
  · intro t ht
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    exact exists_roundC_eq _
  · intro t ht
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    exact exists_roundC_eq _
  set N : ℕ := n + 1
  set E := (((N : ℂ) ^ 2) • sosPoly σ₀ - sosPoly (roundSos N σ₀)) +
    (((N : ℂ) ^ 2) • idealPoly ι₀ - idealPoly (roundIdeal N ι₀)) +
    (((N : ℂ) ^ 2) • wordCommutatorPoly γ₀ -
      wordCommutatorPoly (roundWordCommutator N γ₀)) with hE
  have hreal : ∀ (c : ℝ) (x : NCPoly (SyncGen X A)), c • x = (c : ℂ) • x := fun _ _ => rfl
  have hT : tracialResidual G κ r N (roundSos N σ₀) (roundIdeal N ι₀)
      (roundWordCommutator N γ₀) =
      ((N : ℂ) ^ 2 * ε) • 1 + (((N : ℂ) ^ 2) • a + E) := by
    rw [tracialResidual, hh₀, hE, hreal ε, smul_add, smul_add, smul_add, smul_add, smul_smul]
    abel
  have hsa : star (((N : ℂ) ^ 2) • a) = -(((N : ℂ) ^ 2) • a) := by
    rw [star_smul, ha, smul_neg, Complex.star_def, map_pow, Complex.conj_natCast]
  have hsc : star (((N : ℂ) ^ 2 * ε) • (1 : NCPoly (SyncGen X A))) =
      ((N : ℂ) ^ 2 * ε) • 1 := by
    rw [star_smul, star_one, Complex.star_def, map_mul, map_pow, Complex.conj_natCast,
      Complex.conj_ofReal]
  rw [hT, star_add, star_add, hsa, hsc]
  have hTT : ((N : ℂ) ^ 2 * ε) • (1 : NCPoly (SyncGen X A)) + (((N : ℂ) ^ 2) • a + E) +
      (((N : ℂ) ^ 2 * ε) • 1 + (-(((N : ℂ) ^ 2) • a) + star E)) =
      ((2 * (N ^ 2 * ε) : ℝ) : ℂ) • 1 + (E + star E) := by
    push_cast
    module
  rw [hTT]
  apply dominant_smul_one_add
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hCι : 0 ≤ (ι₀.map fun t => l1 t.2.2.1.1).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
      exact l1_nonneg _
  have hCγ : 0 ≤ (γ₀.map fun t =>
      l1 (single t.2.1 1 * single t.2.2 1 - single t.2.2 1 * single t.2.1 1)).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
      exact l1_nonneg _
  have hEle : l1 E ≤ N * C := by
    refine (l1_add_le _ _).trans ?_
    have h1 := l1_sq_smul_sosPoly_sub_le hN1 σ₀
    have h2 := l1_sq_smul_idealPoly_sub_le N ι₀
    have h3 := l1_sq_smul_wordCommutatorPoly_sub_le N γ₀
    rw [hC, mul_add, mul_add]
    nlinarith [l1_add_le
      (((N : ℂ) ^ 2) • sosPoly σ₀ - sosPoly (roundSos N σ₀))
      (((N : ℂ) ^ 2) • idealPoly ι₀ - idealPoly (roundIdeal N ι₀))]
  calc l1 (E + star E) ≤ l1 E + l1 E := by simpa using l1_add_le E (star E)
    _ ≤ 2 * (N * C) := by linarith
    _ < 2 * (N ^ 2 * ε) := by
        have hN0 : (0 : ℝ) < N := by linarith
        nlinarith

end Value

end Tsirelson

end NonmatricialTrace.Tracial

end
