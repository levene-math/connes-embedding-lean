/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module

public import Mathlib
public import NonmatricialTrace.Connes.Sanity3

@[expose] public section

/-!
# Elementary sanity checks for the tracial ultrapower

This module records the elementary quotient and null-ideal calculations, definiteness of `norm2ω`
and of `trω` on positive squares, the direct diagonal trace formula, and the usual characterization
of nonprincipal ultrafilters.  The proofs use the quotient relation, `tendsto_norm2_mk`, `exists_rep`,
and `trω_eq_of_tendsto` from the preceding sanity modules.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NonmatricialTrace.Connes

open Filter Topology
open scoped ComplexOrder InnerProductSpace

/-- A representing sequence has zero class in `R^ω` exactly when it belongs to `nullIdeal ω`. -/
theorem Rω_mk_eq_zero_iff_mem_nullIdeal {ω : Ultrafilter ℕ} (f : Ell) :
    ((f : Ell) : Rω ω) = 0 ↔ f ∈ nullIdeal ω := by
  constructor
  · intro h
    have h' : ((f : Ell) : Rω ω) = ((0 : Ell) : Rω ω) := h
    have hmem : f - 0 ∈ nullIdeal ω :=
      (TwoSidedIdeal.rel_iff _ _ _).1 ((RingCon.eq _).1 h')
    simpa using hmem
  · intro h
    have hmem : f - 0 ∈ nullIdeal ω := by simpa using h
    exact (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2 hmem)

/-- Two representing sequences have the same class exactly when their difference is null. -/
theorem Rω_mk_eq_mk_iff_sub_mem_nullIdeal {ω : Ultrafilter ℕ} (f g : Ell) :
    ((f : Ell) : Rω ω) = ((g : Ell) : Rω ω) ↔ f - g ∈ nullIdeal ω := by
  constructor
  · intro h
    exact (TwoSidedIdeal.rel_iff _ _ _).1 ((RingCon.eq _).1 h)
  · intro h
    exact (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2 h)

/-- The zero bounded sequence belongs to every null ideal. -/
theorem zero_mem_nullIdeal (ω : Ultrafilter ℕ) : (0 : Ell) ∈ nullIdeal ω :=
  (nullIdeal ω).zero_mem

/-- The unit bounded sequence is never null, so the null ideal is proper. -/
theorem one_notMem_nullIdeal (ω : Ultrafilter ℕ) : (1 : Ell) ∉ nullIdeal ω := by
  intro h
  have ht := (mem_nullIdeal (1 : Ell)).1 h
  have ht' : Tendsto (fun _ : ℕ => (1 : ℝ)) (ω : Filter ℕ) (𝓝 0) := by
    simp [norm2, norm_Ω] at ht
  have hone : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht'
  exact one_ne_zero hone

/-- A constant sequence is null along `ω` exactly when its represented operator has zero 2-norm. -/
theorem constEll_mem_nullIdeal_iff_norm2_eq_zero {ω : Ultrafilter ℕ}
    (a : R.toStarSubalgebra) :
    constEll a ∈ nullIdeal ω ↔ norm2 (a : HR →L[ℂ] HR) = 0 := by
  rw [mem_nullIdeal]
  change Tendsto (fun _ : ℕ => norm2 (a : HR →L[ℂ] HR)) (ω : Filter ℕ) (𝓝 0) ↔ _
  constructor
  · intro h
    exact tendsto_nhds_unique tendsto_const_nhds h
  · intro h
    rw [h]
    exact tendsto_const_nhds

/-- The ultrapower 2-norm is definite: its value at `x` is zero exactly when `x` is zero. -/
theorem norm2ω_eq_zero_iff {ω : Ultrafilter ℕ} (x : Rω ω) :
    norm2ω x = 0 ↔ x = 0 := by
  obtain ⟨f, hf⟩ := exists_rep x
  rw [← hf]
  constructor
  · intro h
    apply (Rω_mk_eq_zero_iff_mem_nullIdeal f).2
    rw [mem_nullIdeal]
    have ht := tendsto_norm2_mk ω f
    rw [h] at ht
    exact ht
  · intro h
    have hmem := (Rω_mk_eq_zero_iff_mem_nullIdeal f).1 h
    have ht := (mem_nullIdeal f).1 hmem
    exact tendsto_nhds_unique (tendsto_norm2_mk ω f) ht

/-- The ultrapower trace is faithful on elements of the form `star x * x`. -/
theorem eq_zero_of_trω_star_mul_self_eq_zero {ω : Ultrafilter ℕ} {x : Rω ω}
    (h : trω ω (star x * x) = 0) : x = 0 := by
  apply (norm2ω_eq_zero_iff x).1
  unfold norm2ω
  rw [h]
  simp

/-- The diagonal embedding has the expected trace, directly from the constant trace limit. -/
theorem trω_diag (ω : Ultrafilter ℕ) (a : R.toStarSubalgebra) :
    trω ω (diag ω a) = τR (a : HR →L[ℂ] HR) := by
  change trω ω ((constEll a : Ell) : Rω ω) = τR (a : HR →L[ℂ] HR)
  apply trω_eq_of_tendsto
  change Tendsto (fun _ : ℕ => τR (a : HR →L[ℂ] HR)) (ω : Filter ℕ)
    (𝓝 (τR (a : HR →L[ℂ] HR)))
  exact tendsto_const_nhds

/-- An ultrafilter on `ℕ` is nonprincipal, encoded by being below `cofinite`, exactly when it is
not equal to any principal ultrafilter `pure k`.  Existence is already proved by
`exists_nonprincipal`. -/
theorem le_cofinite_iff_ne_pure (ω : Ultrafilter ℕ) :
    (ω : Filter ℕ) ≤ Filter.cofinite ↔ ∀ k : ℕ, ω ≠ pure k := by
  constructor
  · intro hle k h
    have hm := hle (Set.finite_singleton k).compl_mem_cofinite
    rw [h] at hm
    simp at hm
  · intro h
    rcases ω.le_cofinite_or_eq_pure with hω | ⟨k, hk⟩
    · exact hω
    · exact (h k hk).elim

end NonmatricialTrace.Connes
