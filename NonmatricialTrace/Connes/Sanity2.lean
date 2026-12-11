/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module

public import Mathlib
public import NonmatricialTrace.Connes.Sanity

@[expose] public section

/-!
Further sanity checks on `R^ω`.

The ring structure of `R^ω` gets a `StarRing` and a `StarModule ℂ` structure and `R^ω` is
nontrivial. The trace `trω` on `R^ω` is the limit along `ω` of `τ_R` of a representing sequence. It
is well defined on the quotient, so the definition of `TracialEmbedding`, which quantifies over all
representing sequences, is equivalent to the one that quantifies over some representing sequence.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NonmatricialTrace.Connes

open Filter Topology
open scoped ComplexOrder InnerProductSpace

section Star

variable (ω : Ultrafilter ℕ)

theorem star_mk (f : Ell) : star ((f : Ell) : Rω ω) = ((star f : Ell) : Rω ω) := rfl

noncomputable instance instStarRingRω : StarRing (Rω ω) where
  star_involutive x := by
    refine Quotient.inductionOn' x (fun f => ?_)
    show ((star (star f) : Ell) : Rω ω) = (f : Rω ω)
    rw [star_star]
  star_mul x y := by
    refine Quotient.inductionOn₂' x y (fun f g => ?_)
    show ((star (f * g) : Ell) : Rω ω) = ((star g * star f : Ell) : Rω ω)
    rw [star_mul]
  star_add x y := by
    refine Quotient.inductionOn₂' x y (fun f g => ?_)
    show ((star (f + g) : Ell) : Rω ω) = ((star f + star g : Ell) : Rω ω)
    rw [star_add]

noncomputable instance instStarModuleRω : StarModule ℂ (Rω ω) where
  star_smul r x := by
    refine Quotient.inductionOn' x (fun f => ?_)
    show ((star (r • f) : Ell) : Rω ω) = ((star r • star f : Ell) : Rω ω)
    rw [star_smul]

end Star

/-- The representation of `UHF0` on `HR` lands in `R`. -/
theorem rep_mem_R (a : UHF0) : rep a ∈ R := by
  show rep a ∈ StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (Set.range rep) : Set (HR →L[ℂ] HR))
  rw [StarSubalgebra.mem_centralizer_iff]
  intro c hc
  have h1 := (StarSubalgebra.mem_centralizer_iff ℂ).1 hc (rep a) ⟨a, rfl⟩
  have h2 := (StarSubalgebra.mem_centralizer_iff ℂ).1 hc (rep (star a)) ⟨star a, rfl⟩
  refine ⟨h1.1.symm, ?_⟩
  have h3 := congrArg star h2.1
  simpa [star_mul, map_star] using h3

theorem one_ne_zero_R : (1 : R.toStarSubalgebra) ≠ 0 := by
  intro h
  have h1 : (1 : HR →L[ℂ] HR) = 0 := by simpa using congrArg Subtype.val h
  have h2 : Ω = 0 := by simpa using congrArg (fun T => T Ω) h1
  have h3 := norm_Ω
  rw [h2, norm_zero] at h3
  exact zero_ne_one h3

instance instNontrivialRω (ω : Ultrafilter ℕ) : Nontrivial (Rω ω) :=
  ⟨⟨1, 0, fun h => one_ne_zero_R (diag_injective ω (by rw [map_one, map_zero]; exact h))⟩⟩

/-! ### The trace on `R^ω` -/

theorem norm_τR_le_norm (x : HR →L[ℂ] HR) : ‖τR x‖ ≤ ‖x‖ := by
  unfold τR
  calc ‖⟪Ω, x Ω⟫_ℂ‖ ≤ ‖Ω‖ * ‖x Ω‖ := norm_inner_le_norm _ _
    _ ≤ ‖Ω‖ * (‖x‖ * ‖Ω‖) := by gcongr; exact x.le_opNorm Ω
    _ = ‖x‖ := by rw [norm_Ω]; ring

theorem exists_tendsto_τR (ω : Ultrafilter ℕ) (f : Ell) :
    ∃ L : ℂ, Tendsto (fun n => τR (f.1 n)) (ω : Filter ℕ) (𝓝 L) := by
  obtain ⟨-, C, hC⟩ := f.2
  have hmem : ∀ n, τR (f.1 n) ∈ Metric.closedBall (0 : ℂ) C := fun n => by
    rw [mem_closedBall_zero_iff]; exact (norm_τR_le_norm _).trans (hC n)
  obtain ⟨L, -, hL⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds
    (ω.map (fun n => τR (f.1 n)) : Ultrafilter ℂ) (by
      rw [le_principal_iff]
      exact Filter.mem_map.2 (Filter.univ_mem' hmem))
  exact ⟨L, hL⟩

/-- The trace of a bounded sequence, the limit along `ω` of `τ_R`. -/
noncomputable def trEll (ω : Ultrafilter ℕ) (f : Ell) : ℂ :=
  limUnder (ω : Filter ℕ) (fun n => τR (f.1 n))

theorem tendsto_trEll (ω : Ultrafilter ℕ) (f : Ell) :
    Tendsto (fun n => τR (f.1 n)) (ω : Filter ℕ) (𝓝 (trEll ω f)) :=
  tendsto_nhds_limUnder (exists_tendsto_τR ω f)

theorem trEll_eq_of_rel {ω : Ultrafilter ℕ} {f g : Ell} (h : f - g ∈ nullIdeal ω) :
    trEll ω f = trEll ω g := by
  have h1 := (tendsto_trEll ω f).sub (tendsto_trEll ω g)
  have h2 := tendsto_τR_of_rel h
  exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)

/-- The trace on `R^ω`. -/
noncomputable def trω (ω : Ultrafilter ℕ) : Rω ω → ℂ :=
  Quotient.lift (s := (nullIdeal ω).ringCon.toSetoid) (trEll ω) (by
    intro a b h
    exact trEll_eq_of_rel ((TwoSidedIdeal.rel_iff _ _ _).1 h))

theorem trω_mk (ω : Ultrafilter ℕ) (f : Ell) : trω ω ((f : Ell) : Rω ω) = trEll ω f := rfl

theorem tendsto_trω_mk (ω : Ultrafilter ℕ) (f : Ell) :
    Tendsto (fun n => τR (f.1 n)) (ω : Filter ℕ) (𝓝 (trω ω ((f : Ell) : Rω ω))) :=
  tendsto_trEll ω f

/-- Any representing sequence has trace equal to the trace of the class. -/
theorem trω_eq_of_tendsto {ω : Ultrafilter ℕ} {f : Ell} {L : ℂ}
    (h : Tendsto (fun n => τR (f.1 n)) (ω : Filter ℕ) (𝓝 L)) : trω ω ((f : Ell) : Rω ω) = L :=
  tendsto_nhds_unique (tendsto_trω_mk ω f) h

theorem trω_one (ω : Ultrafilter ℕ) : trω ω 1 = 1 :=
  trω_eq_of_tendsto (f := 1) (by simp [τR_one])

theorem trω_zero (ω : Ultrafilter ℕ) : trω ω 0 = 0 :=
  trω_eq_of_tendsto (f := 0) (by
    have h : (fun n => τR ((0 : Ell).1 n)) = fun _ => (0 : ℂ) := by
      funext n; simp [τR]
    rw [h]; exact tendsto_const_nhds)

theorem trω_add {ω : Ultrafilter ℕ} (x y : Rω ω) : trω ω (x + y) = trω ω x + trω ω y := by
  refine Quotient.inductionOn₂' x y (fun f g => ?_)
  show trω ω ((f + g : Ell) : Rω ω) = trω ω (f : Rω ω) + trω ω (g : Rω ω)
  exact trω_eq_of_tendsto (f := f + g) (by
    have := (tendsto_trω_mk ω f).add (tendsto_trω_mk ω g)
    simpa [τR, inner_add_right] using this)

theorem trω_smul {ω : Ultrafilter ℕ} (c : ℂ) (x : Rω ω) : trω ω (c • x) = c * trω ω x := by
  refine Quotient.inductionOn' x (fun f => ?_)
  show trω ω ((c • f : Ell) : Rω ω) = c * trω ω (f : Rω ω)
  exact trω_eq_of_tendsto (f := c • f) (by
    have := (tendsto_trω_mk ω f).const_mul c
    simpa [τR, inner_smul_right] using this)

theorem trω_mul_comm {ω : Ultrafilter ℕ} (x y : Rω ω) : trω ω (x * y) = trω ω (y * x) := by
  refine Quotient.inductionOn₂' x y (fun f g => ?_)
  have h1 : trω ω ((f * g : Ell) : Rω ω) = trω ω ((g * f : Ell) : Rω ω) := by
    refine trω_eq_of_tendsto (f := f * g) ?_
    have h : (fun n => τR ((f * g).1 n)) = fun n => τR ((g * f).1 n) := by
      funext n; exact τR_mul_comm (f.2.1 n) (g.2.1 n)
    rw [h]; exact tendsto_trω_mk ω (g * f)
  exact h1

theorem τR_star (x : HR →L[ℂ] HR) : τR (star x) = star (τR x) := by
  simp [τR, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_conj_symm]

theorem trω_star {ω : Ultrafilter ℕ} (x : Rω ω) : trω ω (star x) = star (trω ω x) := by
  refine Quotient.inductionOn' x (fun f => ?_)
  show trω ω ((star f : Ell) : Rω ω) = star (trω ω (f : Rω ω))
  exact trω_eq_of_tendsto (f := star f) (by
    have := (tendsto_trω_mk ω f).star
    simpa [τR_star] using this)

theorem trω_star_mul_self_nonneg {ω : Ultrafilter ℕ} (x : Rω ω) : 0 ≤ trω ω (star x * x) := by
  refine Quotient.inductionOn' x (fun f => ?_)
  show 0 ≤ trω ω ((star f * f : Ell) : Rω ω)
  refine ge_of_tendsto' (tendsto_trω_mk ω (star f * f)) (fun n => ?_)
  show 0 ≤ τR (star (f.1 n) * f.1 n)
  rw [τR_star_mul_self]
  exact Complex.zero_le_real.2 (sq_nonneg _)

/-- The 2-norm on `R^ω`. -/
noncomputable def norm2ω {ω : Ultrafilter ℕ} (x : Rω ω) : ℝ := √(trω ω (star x * x)).re

theorem tendsto_norm2_mk (ω : Ultrafilter ℕ) (f : Ell) :
    Tendsto (fun n => norm2 (f.1 n)) (ω : Filter ℕ) (𝓝 (norm2ω ((f : Ell) : Rω ω))) := by
  have h := ((Complex.continuous_re.tendsto _).comp (tendsto_trω_mk ω (star f * f))).sqrt
  refine h.congr (fun n => ?_)
  show √(τR (star (f.1 n) * f.1 n)).re = norm2 (f.1 n)
  rw [τR_star_mul_self, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]
  rfl

/-! ### Representing sequences, `∀` versus `∃` -/

theorem exists_rep {ω : Ultrafilter ℕ} (x : Rω ω) : ∃ f : Ell, ((f : Ell) : Rω ω) = x :=
  Quotient.exists_rep x

section Embedding

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℂ) (ω : Ultrafilter ℕ)

/-- `TracialEmbedding` says that `trω ∘ π = τ`. -/
theorem tracialEmbedding_iff_trω :
    TracialEmbedding M τ ω ↔ ∃ π : M.toStarSubalgebra →⋆ₐ[ℂ] Rω ω, ∀ a, trω ω (π a) = τ a := by
  constructor
  · rintro ⟨π, hπ⟩
    refine ⟨π, fun a => ?_⟩
    obtain ⟨f, hf⟩ := exists_rep (π a)
    rw [← hf]
    exact trω_eq_of_tendsto (hπ a f hf)
  · rintro ⟨π, hπ⟩
    refine ⟨π, fun a f hf => ?_⟩
    rw [← hπ a, ← hf]
    exact tendsto_trω_mk ω f

/-- The version of `TracialEmbedding` with `∃` representing sequences is equivalent to the one with
`∀`. -/
theorem tracialEmbedding_iff_exists :
    TracialEmbedding M τ ω ↔ ∃ π : M.toStarSubalgebra →⋆ₐ[ℂ] Rω ω, ∀ a, ∃ f : Ell,
      ((f : Ell) : Rω ω) = π a ∧ Tendsto (fun n => τR (f.1 n)) (ω : Filter ℕ) (𝓝 (τ a)) := by
  rw [tracialEmbedding_iff_trω]
  constructor
  · rintro ⟨π, hπ⟩
    refine ⟨π, fun a => ?_⟩
    obtain ⟨f, hf⟩ := exists_rep (π a)
    refine ⟨f, hf, ?_⟩
    rw [← hπ a, ← hf]
    exact tendsto_trω_mk ω f
  · rintro ⟨π, hπ⟩
    refine ⟨π, fun a => ?_⟩
    obtain ⟨f, hf, ht⟩ := hπ a
    rw [← hf]
    exact trω_eq_of_tendsto ht

variable {M τ ω}

/-- A tracial embedding preserves `τ(a* a)`, so it is isometric for the 2-norms. -/
theorem trω_star_mul_self_of_embedding {π : M.toStarSubalgebra →⋆ₐ[ℂ] Rω ω}
    (hπ : ∀ a, trω ω (π a) = τ a) (a : M.toStarSubalgebra) :
    trω ω (star (π a) * π a) = τ (star a * a) := by
  rw [← map_star, ← map_mul, hπ]

theorem norm2ω_of_embedding {π : M.toStarSubalgebra →⋆ₐ[ℂ] Rω ω}
    (hπ : ∀ a, trω ω (π a) = τ a) (a : M.toStarSubalgebra) :
    norm2ω (π a) = √(τ (star a * a)).re := by
  unfold norm2ω
  rw [trω_star_mul_self_of_embedding hπ]

/-- A tracial embedding for a faithful `τ` is injective. -/
theorem injective_of_embedding {π : M.toStarSubalgebra →⋆ₐ[ℂ] Rω ω}
    (hπ : ∀ a, trω ω (π a) = τ a) (hf : ∀ a, τ (star a * a) = 0 → a = 0) :
    Function.Injective π := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  apply hf
  rw [← trω_star_mul_self_of_embedding hπ, ha, star_zero, zero_mul, trω_zero]

end Embedding

end NonmatricialTrace.Connes
