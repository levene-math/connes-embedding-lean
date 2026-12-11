/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module

public import Mathlib
public import NonmatricialTrace.Connes.Sanity2

@[expose] public section

/-!
Sanity checks on the junk in `UHF0`, the null ideal, and the choice of ultrafilter.

`UHF0` is the `*`-algebra of sequences that are eventually compatible, so it contains sequences with
arbitrary entries at finitely many indices. We show that these entries are invisible to the trace and
to the representation on `L²`, and that `UHF0` does contain a nonzero element that acts as `0`. We
also show that the null ideal written with `√(τ_R(x* x))` is the one used in the code, that `R^ω`
for a principal ultrafilter is `R` itself, and that nonprincipal ultrafilters exist.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NonmatricialTrace.Connes

open Filter Topology
open scoped ComplexOrder InnerProductSpace

/-! ### Junk values in `UHF0` -/

theorem UHF0.tr_eq_zero_of_eventually_zero (z : UHF0) {N : ℕ} (hz : ∀ n, N ≤ n → z.1 n = 0) :
    UHF0.tr z = 0 :=
  tendsto_nhds_unique (UHF0.tendsto_tr z)
    ((tendsto_const_nhds (x := (0 : ℂ))).congr'
      (eventually_atTop.2 ⟨N, fun n hn => by simp [Challenge.ntr, hz n hn]⟩))

/-- An element of `UHF0` that vanishes from some index on acts as `0` on `HR`. -/
theorem rep_eq_zero_of_eventually_zero (x : UHF0) {N : ℕ} (hx : ∀ n, N ≤ n → x.1 n = 0) :
    rep x = 0 := by
  ext c
  induction c using UniformSpace.Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih c =>
    rw [rep_coe]
    have h1 : ‖((L2.toL2 (x * L2.ofL2 c) : L2) : HR)‖ = 0 := by
      rw [UniformSpace.Completion.norm_coe]
      have h2 : ‖L2.toL2 (x * L2.ofL2 c)‖ ^ 2 = 0 := by
        rw [L2.norm_sq_re, UHF0.tr_eq_zero_of_eventually_zero _ (N := N) (fun n hn => by
          simp [hx n hn]), Complex.zero_re]
      exact pow_eq_zero_iff two_ne_zero |>.1 h2
    show _ = (0 : HR)
    exact norm_eq_zero.1 h1

/-- Elements of `UHF0` that agree from some index on have the same trace. -/
theorem UHF0.tr_eq_of_eventually_eq (x y : UHF0) {N : ℕ} (h : ∀ n, N ≤ n → x.1 n = y.1 n) :
    UHF0.tr x = UHF0.tr y :=
  tendsto_nhds_unique (UHF0.tendsto_tr x)
    ((UHF0.tendsto_tr y).congr' (eventually_atTop.2 ⟨N, fun n hn => by
      show Challenge.ntr (y.1 n) = Challenge.ntr (x.1 n)
      rw [h n hn]⟩))

/-- Elements of `UHF0` that agree from some index on have the same representation on `HR`. -/
theorem rep_eq_of_eventually_eq (x y : UHF0) {N : ℕ} (h : ∀ n, N ≤ n → x.1 n = y.1 n) :
    rep x = rep y := by
  have : rep (x - y) = 0 := rep_eq_zero_of_eventually_zero (x - y) (N := N) (fun n hn => by
    simp [h n hn])
  rw [map_sub] at this
  exact sub_eq_zero.1 this

/-- The sequence that is `1` at index `0` and `0` elsewhere lies in `UHF0`. -/
def junkSeq : UHF0 :=
  ⟨fun n => if n = 0 then 1 else 0, 1, fun n hn => by
    have hn0 : n ≠ 0 := by omega
    have : step n 0 = 0 := by simpa using step_smul n 0 (0 : Mat n)
    simp [hn0, this]⟩

/-- `UHF0` is bigger than the direct limit, since it contains a nonzero element that acts as `0`. -/
theorem junkSeq_ne_zero : junkSeq ≠ 0 := by
  intro h
  have h1 : (1 : Mat 0) = 0 := by simpa [junkSeq] using congrFun (congrArg Subtype.val h) 0
  have h2 := congrFun (congrFun h1 (⟨0, by norm_num⟩ : Fin (2 ^ 0))) ⟨0, by norm_num⟩
  simp at h2

theorem rep_junkSeq : rep junkSeq = 0 :=
  rep_eq_zero_of_eventually_zero junkSeq (N := 1) (fun n hn => by
    have hn0 : n ≠ 0 := by omega
    simp [junkSeq, hn0])

/-! ### The null ideal -/

theorem norm2_eq_sqrt_τR (x : HR →L[ℂ] HR) : norm2 x = √(τR (star x * x)).re := by
  rw [τR_star_mul_self, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]
  rfl

/-- The null ideal in the form `lim ‖x_n‖₂ = 0` with `‖x‖₂ = √(τ_R(x* x))`. -/
theorem mem_nullIdeal_iff_sqrt {ω : Ultrafilter ℕ} (f : Ell) :
    f ∈ nullIdeal ω ↔
      Tendsto (fun n => √(τR (star (f.1 n) * f.1 n)).re) (ω : Filter ℕ) (𝓝 0) := by
  rw [mem_nullIdeal]
  have : (fun n => √(τR (star (f.1 n) * f.1 n)).re) = fun n => norm2 (f.1 n) :=
    funext fun n => (norm2_eq_sqrt_τR _).symm
  rw [this]

/-! ### Principal ultrafilters -/

/-- For a principal ultrafilter `R^ω` is `R`. The diagonal map is a bijection `R → R^ω`. -/
theorem diag_surjective_pure (k : ℕ) : Function.Surjective (diag (pure k)) := by
  intro x
  refine Quotient.inductionOn' x (fun f => ⟨⟨f.1 k, f.2.1 k⟩, ?_⟩)
  show ((constEll ⟨f.1 k, f.2.1 k⟩ : Ell) : Rω (pure k)) = (f : Rω (pure k))
  refine (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2 ?_)
  rw [mem_nullIdeal, Ultrafilter.coe_pure, tendsto_pure_left]
  intro s hs
  have : norm2 ((constEll ⟨f.1 k, f.2.1 k⟩ - f).1 k) = 0 := by simp [norm2, constEll]
  rw [this]
  exact mem_of_mem_nhds hs

theorem diag_bijective_pure (k : ℕ) : Function.Bijective (diag (pure k)) :=
  ⟨diag_injective _, diag_surjective_pure k⟩

/-! ### Nonprincipal ultrafilters -/

theorem exists_nonprincipal :
    ∃ ω : Ultrafilter ℕ, (ω : Filter ℕ) ≤ Filter.cofinite ∧ ∀ k, ω ≠ pure k := by
  have hle : ((Ultrafilter.of Filter.cofinite : Ultrafilter ℕ) : Filter ℕ) ≤ Filter.cofinite :=
    Ultrafilter.of_le _
  refine ⟨Ultrafilter.of Filter.cofinite, hle, fun k h => ?_⟩
  have hm := hle (Set.finite_singleton k).compl_mem_cofinite
  rw [h] at hm
  simp at hm

end NonmatricialTrace.Connes
