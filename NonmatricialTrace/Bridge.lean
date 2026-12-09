/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module
public import NonmatricialTrace.PSSTW.UniversalTrace
public import UnivCStar.Instances

@[expose] public section

/-!
# Bridge: the concrete universal PVM algebra is a `NonmatricialTrace.PSSTW.UniversalPVM`

`NonmatricialTrace.PSSTW.UniversalPVM X A` is the interface for the universal algebra used in the
dictionary between traces and correlations (an algebra with a distinguished projective measurement
and a lifting property). `UnivCStar.PVMAlgebra n k` is the concrete universal C*-algebra from the
generators-and-relations library. This file shows the latter satisfies the former.

The only gap between them is orthogonality: MIPRE's `ProjectiveMeasurement` does not carry
`P x a * P x b = 0` for `a ≠ b`, while `pvm_exists_unique_lift` needs it. It follows from the
projections summing to `1` (`proj_orth_of_sum`).
-/

namespace NonmatricialTrace

open UnivCStar
open scoped CStarAlgebra

/-- Self-adjoint idempotents summing to `1` in a C*-algebra are pairwise orthogonal.
Proof idea: for `c = p a` and `b ≠ a`, `∑_{b ≠ a} (c * p b) * star (c * p b) = c (1 - c) c = 0`;
each summand is positive, hence zero, hence `c * p b = 0` by the C*-identity. -/
theorem proj_orth_of_sum {B : Type} [CStarAlgebra B] {k : ℕ} (p : Fin k → B)
    (hsa : ∀ a, star (p a) = p a) (hid : ∀ a, p a * p a = p a) (hsum : ∑ a, p a = 1)
    {a b : Fin k} (hab : a ≠ b) : p a * p b = 0 := by
  classical
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  have hsum_erase : ∑ d ∈ Finset.univ.erase a, p d = 1 - p a := by
    have h := Finset.sum_erase_add Finset.univ p (Finset.mem_univ a)
    rw [hsum] at h
    exact eq_sub_of_add_eq h
  have hzero : ∑ d ∈ Finset.univ.erase a,
      (p a * p d) * star (p a * p d) = 0 := by
    calc
      ∑ d ∈ Finset.univ.erase a, (p a * p d) * star (p a * p d) =
          ∑ d ∈ Finset.univ.erase a, p a * p d * p a := by
        apply Finset.sum_congr rfl
        intro d hd
        calc
          (p a * p d) * star (p a * p d) = p a * (p d * p d) * p a := by
            simp only [star_mul, hsa, mul_assoc]
          _ = p a * p d * p a := by rw [hid d]
      _ = p a * (∑ d ∈ Finset.univ.erase a, p d) * p a := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ = p a * (1 - p a) * p a := by rw [hsum_erase]
      _ = 0 := by
        calc
          p a * (1 - p a) * p a = p a * p a - p a * p a * p a := by noncomm_ring
          _ = 0 := by simp only [hid a, sub_self]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun d (_ : d ∈ Finset.univ.erase a) => mul_star_self_nonneg (p a * p d))).mp hzero
  have hb : b ∈ Finset.univ.erase a :=
    Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
  exact (CStarRing.mul_star_self_eq_zero_iff (p a * p b)).mp (hterm b hb)

theorem e_star (n k : ℕ) (x : Fin n) (a : Fin k) :
    star (PVMAlgebra.e n k x a) = PVMAlgebra.e n k x a := by
  change star (gen (pvmRelations n k) (pvmRelations_bounded n k) (x, a)) =
    gen (pvmRelations n k) (pvmRelations_bounded n k) (x, a)
  have h := gen_satisfies (pvmRelations n k) (pvmRelations_bounded n k)
    (star (FreeStar.x (Fin n × Fin k) (x, a)) - FreeStar.x (Fin n × Fin k) (x, a), 0)
    (Or.inl ⟨x, a, rfl⟩)
  simpa only [map_sub, evalAlg_star, evalAlg_x, NNReal.coe_zero,
    norm_le_zero_iff, sub_eq_zero, PVMAlgebra.e] using h

theorem e_idem (n k : ℕ) (x : Fin n) (a : Fin k) :
    PVMAlgebra.e n k x a * PVMAlgebra.e n k x a = PVMAlgebra.e n k x a := by
  change gen (pvmRelations n k) (pvmRelations_bounded n k) (x, a) *
    gen (pvmRelations n k) (pvmRelations_bounded n k) (x, a) =
    gen (pvmRelations n k) (pvmRelations_bounded n k) (x, a)
  have h := gen_satisfies (pvmRelations n k) (pvmRelations_bounded n k)
    (FreeStar.x (Fin n × Fin k) (x, a) * FreeStar.x (Fin n × Fin k) (x, a) -
      FreeStar.x (Fin n × Fin k) (x, a), 0)
    (Or.inr (Or.inl ⟨x, a, rfl⟩))
  simpa only [map_sub, map_mul, evalAlg_x, NNReal.coe_zero,
    norm_le_zero_iff, sub_eq_zero, PVMAlgebra.e] using h

theorem e_sum (n k : ℕ) (x : Fin n) : ∑ a, PVMAlgebra.e n k x a = 1 := by
  change (∑ a, gen (pvmRelations n k) (pvmRelations_bounded n k) (x, a)) = 1
  have h := gen_satisfies (pvmRelations n k) (pvmRelations_bounded n k)
    (∑ a, FreeStar.x (Fin n × Fin k) (x, a) - 1, 0)
    (Or.inr (Or.inr (Or.inr ⟨x, rfl⟩)))
  simpa only [map_sub, map_sum, map_one, evalAlg_x, NNReal.coe_zero,
    norm_le_zero_iff, sub_eq_zero, PVMAlgebra.e] using h

/-- The distinguished projective measurement of the universal algebra. -/
noncomputable def pvmP (n k : ℕ) :
    MIPRE.ProjectiveMeasurement (Fin n) (Fin k) (PVMAlgebra n k) where
  M := PVMAlgebra.e n k
  selfAdjoint := e_star n k
  projective := e_idem n k
  normalized := e_sum n k

/-- Every projective measurement in a C*-algebra `B` is the image of the generators under a
*-homomorphism from the universal PVM algebra. -/
theorem pvm_lift_exists (n k : ℕ) {B : Type} [CStarAlgebra B]
    (Q : MIPRE.ProjectiveMeasurement (Fin n) (Fin k) B) :
    ∃ φ : PVMAlgebra n k →⋆ₐ[ℂ] B, ∀ x a, φ (PVMAlgebra.e n k x a) = Q.M x a :=
  (pvm_exists_unique_lift n k (B := B) Q.M Q.selfAdjoint Q.projective
    (fun x _a _b hab => proj_orth_of_sum (Q.M x) (Q.selfAdjoint x) (Q.projective x)
      (Q.normalized x) hab) Q.normalized).exists

/-- The concrete universal PVM algebra satisfies the MIPRE interface `UniversalPVM`. -/
noncomputable def pvmUniversal (n k : ℕ) :
    NonmatricialTrace.PSSTW.UniversalPVM (Fin n) (Fin k) where
  alg := PVMAlgebra n k
  P := pvmP n k
  lift := fun _ _ Q => Classical.choose (pvm_lift_exists n k Q)
  lift_apply := fun _ _ Q x a => Classical.choose_spec (pvm_lift_exists n k Q) x a

end NonmatricialTrace

