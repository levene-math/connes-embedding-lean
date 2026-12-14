# connes-embedding-lean

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)

A Lean 4 / Mathlib formalisation of the failure of the Connes embedding property.
There are two main results, each stated independently for Palomar submission 
with Lean core and Mathlib only. The package is called `NonmatricialTrace`.

## Connes nonembedding

[![Palomar: PALOMAR-2026-12-14-000048](https://img.shields.io/badge/Palomar-PALOMAR--2026--12--14--000048-2b7a78.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000048)

[`NonmatricialTrace/ConnesChallenge.lean`](NonmatricialTrace/ConnesChallenge.lean) states the original
embedding problem of [Connes, 1976](https://doi.org/10.2307/1971057), page 105:

```lean
theorem NonmatricialTrace.ConnesChallenge.exists_II1_factor_not_embeddable :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra → ℂ),
      IsII₁Factor M τ ∧
      ∀ ω : Ultrafilter ℕ, (ω : Filter ℕ) ≤ Filter.cofinite → ¬ TracialEmbedding M τ ω
```

Here `M` is infinite dimensional with trivial centre and a faithful normal trace.
[`ConnesSolution.lean`](NonmatricialTrace/ConnesSolution.lean) transports the proof provided by
[`NonmatricialTrace.Connes.exists_II1_factor_not_embeddable`](NonmatricialTrace/Connes/Final.lean),
without changing the statement. The proof passes through an extreme trace and its GNS factor,
and uses the bicommutant theorem and Kaplansky density.

## Non-matricial moments

[`NonmatricialTrace/Challenge.lean`](NonmatricialTrace/Challenge.lean) states:

```lean
theorem NonmatricialTrace.Challenge.not_all_matricial :
    ¬ ∀ (B : Type) [CStarAlgebra B] (τ : TracialState B) (m : ℕ) (e : Fin m → B),
      IsMatricial τ.τ e
```

A tracial state `τ` with a finite family `e` is matricial if, for some ultrafilter `ω` on `ℕ`,
traces of words in the elements of `e` and their adjoints can be obtained as limits of normalised
traces of the corresponding matrix words. The matrices are not required to be norm bounded.
[`NonmatricialTrace/Solution.lean`](NonmatricialTrace/Solution.lean) proves this theorem.

The two statements use separate public definitions. Their general equivalence is not formalised here.

## Layout

* [`NonmatricialTrace/`](NonmatricialTrace): the moment-form proof and its tracial separation machinery,
  built on MIPRE. The original-form development is in [`Connes/`](NonmatricialTrace/Connes).
* [`UnivCStar/`](UnivCStar): universal C\*-algebras on generators and relations.
* [`blueprint/`](blueprint): the [proof guide and dependency graph](https://levene-math.github.io/connes-embedding-lean/),
  generated with `leanblueprint`.
* [`scripts/`](scripts) and [`.github/workflows/`](.github/workflows): checks and CI.

## Build and check

Lean and Mathlib are pinned to `v4.35.0-rc3` (see [`lean-toolchain`](lean-toolchain)).

```bash
lake exe cache get
lake build
lake build NonmatricialTraceConnesChallenge NonmatricialTraceConnesSolution
lake build NonmatricialTraceChallenge NonmatricialTraceSolution
lake comparator --config comparator-connes.json
lake comparator
```

Both Comparator configurations permit `propext`, `Quot.sound` and `Classical.choice`.
`lake comparator` needs Linux with `bubblewrap` installed; building the blueprint also requires a
TeX Live installation and `leanblueprint` (`pip install leanblueprint`).

MIPRE (Vidick, <https://github.com/vidick/MIPRE-formalization>) is pinned to commit
`5926bdff5db621f44682a101007ef2fe3ae8d970`, and is unmodified. Files adapted from it retain its
copyright line and describe the modifications in their headers.

## Use of AI

AI coding agents assisted with the formalisation, exposition, reviews and packaging under the
author's direction. The statement in [`Challenge.lean`](NonmatricialTrace/Challenge.lean) was written
and reviewed by the author. No independent human review is claimed; see
[`formalization.yaml`](formalization.yaml) for the disclosure and review status.

## Sources

The development uses [MIPRE](https://github.com/vidick/MIPRE-formalization), Frei's lifting and spectral-rounding arguments, the KPS deformation of
approximate projective measurements, and the tracial/correlation dictionary of PSSTW. The original
embedding statement is Connes's 1976 paper linked above; the operator-algebra argument follows
Murphy, Chapter 4. Full citations are in the blueprint and [`formalization.yaml`](formalization.yaml).

## Licence

Copyright (c) 2026 Rupert Levene. Licensed under Apache-2.0, see [`LICENSE`](LICENSE).
