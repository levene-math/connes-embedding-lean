/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module

public import Mathlib
public import NonmatricialTrace.Connes.Hyperfinite

@[expose] public section

/-!
The trace on the hyperfinite II_1 factor: right multiplication commutes with `R`, and this gives
`τ(xy) = τ(yx)` and faithfulness.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NonmatricialTrace.Connes

open Filter Topology
open scoped ComplexOrder InnerProductSpace
open UniformSpace Completion

namespace L2

theorem norm_star_eq (x : UHF0) : ‖toL2 (star x)‖ = ‖toL2 x‖ := by
  have h : ‖toL2 (star x)‖ ^ 2 = ‖toL2 x‖ ^ 2 := by
    rw [norm_sq_re, norm_sq_re]
    simp [UHF0.tr_mul_comm (star x) x]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem norm_mul_right_le (a : L2) (b : UHF0) :
    ‖toL2 (ofL2 a * b)‖ ≤ √(bound (star b)) * ‖a‖ := by
  have h1 : ‖toL2 (ofL2 a * b)‖ = ‖toL2 (star b * ofL2 (toL2 (star (ofL2 a))))‖ := by
    rw [← norm_star_eq]; simp
  rw [h1]
  refine (norm_mul_le (star b) _).trans ?_
  have h2 : ‖toL2 (star (ofL2 a))‖ = ‖a‖ := by simpa using norm_star_eq (ofL2 a)
  rw [h2]

/-- Right multiplication by an element of `UHF0` on the pre-Hilbert space. -/
noncomputable def rightMul (b : UHF0) : L2 →L[ℂ] L2 :=
  (toL2.toLinearMap ∘ₗ LinearMap.mulRight ℂ b ∘ₗ ofL2.toLinearMap).mkContinuous
    (√(bound (star b))) (fun a => norm_mul_right_le a b)

@[simp] theorem rightMul_apply (b : UHF0) (a : L2) : rightMul b a = toL2 (ofL2 a * b) := rfl

end L2

/-- Right multiplication by `b ∈ UHF0` on `HR`, which commutes with `R`. -/
noncomputable def ρ (b : UHF0) : HR →L[ℂ] HR := (L2.rightMul b).completion

theorem ρ_coe (b : UHF0) (c : L2) : ρ b (c : HR) = ((L2.toL2 (L2.ofL2 c * b) : L2) : HR) := by
  simp [ρ, ContinuousLinearMap.completion_apply_coe]

theorem rep_coe (a : UHF0) (c : L2) : rep a (c : HR) = ((L2.toL2 (a * L2.ofL2 c) : L2) : HR) := by
  simp [rep, ContinuousLinearMap.completion_apply_coe]

theorem rep_ρ_comm (a b : UHF0) : rep a * ρ b = ρ b * rep a := by
  ext c
  induction c using induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih c => simp [ρ_coe, rep_coe, mul_assoc]

theorem ρ_Ω (b : UHF0) : ρ b Ω = ((L2.toL2 b : L2) : HR) := by
  simp [Ω, ρ_coe]

theorem inner_Ω_ρ (b : UHF0) (ζ : HR) :
    ⟪Ω, ρ b ζ⟫_ℂ = ⟪((L2.toL2 (star b) : L2) : HR), ζ⟫_ℂ := by
  induction ζ using induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih c =>
    simp only [Ω, ρ_coe, Completion.inner_coe, L2.inner_def]
    simp [UHF0.tr_mul_comm b]

theorem ρ_mem_commutant (b : UHF0) :
    ρ b ∈ StarSubalgebra.centralizer ℂ (Set.range rep) := by
  rw [StarSubalgebra.mem_centralizer_iff]
  rintro _ ⟨a, rfl⟩
  exact ⟨rep_ρ_comm a b, by rw [← map_star]; exact rep_ρ_comm _ b⟩

theorem ρ_comm_of_mem {x : HR →L[ℂ] HR} (hx : x ∈ R) (b : UHF0) : x * ρ b = ρ b * x := by
  have h : x ∈ StarSubalgebra.centralizer ℂ
      (StarSubalgebra.centralizer ℂ (Set.range rep) : Set (HR →L[ℂ] HR)) := hx
  rw [StarSubalgebra.mem_centralizer_iff] at h
  exact (h _ (ρ_mem_commutant b)).1.symm

theorem exists_seq (ξ : HR) : ∃ u : ℕ → L2, Tendsto (fun n => (u n : HR)) atTop (𝓝 ξ) := by
  have : ξ ∈ closure (Set.range ((↑) : L2 → HR)) := by
    rw [(Completion.denseRange_coe (α := L2)).closure_eq]; exact Set.mem_univ _
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1 this
  choose u hu using hw
  exact ⟨u, by simpa [hu] using hlim⟩


/-- Approximating `xΩ` and `η` by elements of `UHF0`, `⟨Ω, xη⟩` is the limit of `tr(v_n u_n)`. -/
theorem tendsto_trace {x : HR →L[ℂ] HR} (hx : x ∈ R) (η : HR) (u v : ℕ → L2)
    (hu : Tendsto (fun n => (u n : HR)) atTop (𝓝 (x Ω)))
    (hv : Tendsto (fun n => (v n : HR)) atTop (𝓝 η)) :
    Tendsto (fun n => UHF0.tr (L2.ofL2 (v n) * L2.ofL2 (u n))) atTop (𝓝 ⟪Ω, x η⟫_ℂ) := by
  have h1 : Tendsto (fun n => ⟪Ω, x (v n : HR)⟫_ℂ) atTop (𝓝 ⟪Ω, x η⟫_ℂ) :=
    (continuous_const.inner (x.continuous)).continuousAt.tendsto.comp hv
  have h2 : ∀ n, x (v n : HR) = ρ (L2.ofL2 (v n)) (x Ω) := by
    intro n
    have := congrArg (fun T => T Ω) (ρ_comm_of_mem hx (L2.ofL2 (v n)))
    simp only [mul_apply_eq_comp, ρ_Ω] at this
    simpa using this
  have h3 : ∀ n, ⟪Ω, x (v n : HR)⟫_ℂ - UHF0.tr (L2.ofL2 (v n) * L2.ofL2 (u n)) =
      ⟪((L2.toL2 (star (L2.ofL2 (v n))) : L2) : HR), x Ω - (u n : HR)⟫_ℂ := by
    intro n
    rw [h2, inner_Ω_ρ, inner_sub_right]
    congr 1
    simp [Completion.inner_coe, L2.inner_def]
  have h4 : Tendsto (fun n => ⟪Ω, x (v n : HR)⟫_ℂ - UHF0.tr (L2.ofL2 (v n) * L2.ofL2 (u n)))
      atTop (𝓝 0) := by
    simp_rw [h3]
    have hb : Tendsto (fun n => ‖(v n : HR)‖) atTop (𝓝 ‖η‖) := hv.norm
    have hd : Tendsto (fun n => ‖x Ω - (u n : HR)‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := x Ω)).sub hu |>.norm
    have := hb.mul hd
    rw [mul_zero] at this
    refine squeeze_zero_norm (fun n => ?_) this
    refine (norm_inner_le_norm _ _).trans ?_
    rw [Completion.norm_coe]
    have := L2.norm_star_eq (L2.ofL2 (v n))
    simp only [L2.toL2_ofL2] at this
    rw [this, Completion.norm_coe]
  have := h1.sub h4
  simpa using this

theorem τR_mul_comm {x y : HR →L[ℂ] HR} (hx : x ∈ R) (hy : y ∈ R) :
    τR (x * y) = τR (y * x) := by
  obtain ⟨u, hu⟩ := exists_seq (x Ω)
  obtain ⟨v, hv⟩ := exists_seq (y Ω)
  have h1 := tendsto_trace hx (y Ω) u v hu hv
  have h2 := tendsto_trace hy (x Ω) v u hv hu
  have h3 : (fun n => UHF0.tr (L2.ofL2 (u n) * L2.ofL2 (v n))) =
      fun n => UHF0.tr (L2.ofL2 (v n) * L2.ofL2 (u n)) := by
    ext n; exact UHF0.tr_mul_comm _ _
  rw [h3] at h2
  exact tendsto_nhds_unique h1 h2

theorem τR_star_mul_self_eq_zero {x : HR →L[ℂ] HR} (hx : x ∈ R) (h : τR (star x * x) = 0) :
    x = 0 := by
  have hn : ‖x Ω‖ ^ 2 = 0 := by
    have : τR (star x * x) = ((‖x Ω‖ ^ 2 : ℝ) : ℂ) := by
      simp only [τR, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      simp [inner_self_eq_norm_sq_to_K]
    rw [this] at h; exact_mod_cast h
  have hz : x Ω = 0 := by simpa using hn
  ext ζ
  induction ζ using induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih c =>
    have := congrArg (fun T => T Ω) (ρ_comm_of_mem hx (L2.ofL2 c))
    simp only [mul_apply_eq_comp, ρ_Ω, hz, map_zero] at this
    simpa using this

end NonmatricialTrace.Connes
