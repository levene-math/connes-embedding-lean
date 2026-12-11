module

public import Mathlib
public import NonmatricialTrace.Connes.Route
public import NonmatricialTrace.Connes.Sanity4

@[expose] public section

/-!
# Basic sanity checks for tracial embeddings and finite factors

This module records the elementary consequences of the definitions of `TracialEmbedding`,
`IsFiniteFactor`, and `IsII₁Factor`: faithful trace-preserving embeddings are injective, the centre
of a II₁ factor is scalar, a II₁ factor is precisely an infinite-dimensional finite factor, and a
subsingleton algebra cannot carry a II₁-factor structure.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NonmatricialTrace.Connes

open Filter Topology
open scoped ComplexOrder InnerProductSpace

section Embedding

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℂ) (ω : Ultrafilter ℕ)

/-- If `τ` is faithful, then a tracial embedding is equivalently a unital `*`-algebra homomorphism
whose underlying function is injective and which intertwines the ultrapower trace `trω` with `τ`. -/
theorem tracialEmbedding_iff_injective_trω
    (hf : ∀ a, τ (star a * a) = 0 → a = 0) :
    TracialEmbedding M τ ω ↔
      ∃ π : M.toStarSubalgebra →⋆ₐ[ℂ] Rω ω,
        Function.Injective π ∧ ∀ a, trω ω (π a) = τ a := by
  constructor
  · intro h
    obtain ⟨π, hπ⟩ := (tracialEmbedding_iff_trω M τ ω).mp h
    exact ⟨π, injective_of_embedding hπ hf, hπ⟩
  · rintro ⟨π, -, hπ⟩
    exact (tracialEmbedding_iff_trω M τ ω).mpr ⟨π, hπ⟩

end Embedding

section Factor

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {τ : M.toStarSubalgebra → ℂ}

/-- In a II₁ factor, membership in `M` together with commutation with every element of `M` is
equivalent to being a complex scalar multiple of the identity. -/
theorem IsII₁Factor.mem_center_iff (h : IsII₁Factor M τ) (z : H →L[ℂ] H) :
    (z ∈ M ∧ ∀ a : M.toStarSubalgebra,
      z * (a : H →L[ℂ] H) = (a : H →L[ℂ] H) * z) ↔
      ∃ c : ℂ, z = c • 1 := by
  constructor
  · rintro ⟨hz, hcomm⟩
    exact h.factor z hz hcomm
  · rintro ⟨c, rfl⟩
    refine ⟨M.toStarSubalgebra.smul_mem (one_mem _) c, fun a => ?_⟩
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- Forget the infinite-dimensionality field of a II₁ factor, leaving a finite factor. -/
theorem IsII₁Factor.toIsFiniteFactor (h : IsII₁Factor M τ) : IsFiniteFactor M τ where
  map_one := h.map_one
  map_add := h.map_add
  map_smul := h.map_smul
  trace := h.trace
  nonneg := h.nonneg
  faithful := h.faithful
  normal := h.normal
  factor := h.factor

/-- A trace and von Neumann algebra form a II₁ factor exactly when they form a finite factor and
the underlying `*`-algebra is not finite-dimensional over `ℂ`. -/
theorem isII₁Factor_iff_isFiniteFactor :
    IsII₁Factor M τ ↔
      IsFiniteFactor M τ ∧ ¬ FiniteDimensional ℂ M.toStarSubalgebra := by
  constructor
  · intro h
    exact ⟨h.toIsFiniteFactor, h.infinite⟩
  · rintro ⟨h, hinf⟩
    exact h.isII₁Factor hinf

/-- A subsingleton algebra cannot be a II₁ factor: unitality gives `τ 1 = 1`, whereas complex
linearity and `1 = 0` give `τ 1 = 0`. -/
theorem not_isII1_of_subsingleton [Subsingleton M.toStarSubalgebra] :
    ¬ IsII₁Factor M τ := by
  intro h
  have hτ0 : τ 0 = 0 := by
    have hsmul := h.map_smul (0 : ℂ) (0 : M.toStarSubalgebra)
    simpa using hsmul
  have h10 : (1 : ℂ) = 0 := by
    calc
      (1 : ℂ) = τ 1 := h.map_one.symm
      _ = τ 0 := congrArg τ (Subsingleton.elim 1 0)
      _ = 0 := hτ0
  exact one_ne_zero h10

end Factor

end NonmatricialTrace.Connes
