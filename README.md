# connes-embedding-lean

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)

A Lean 4 / Mathlib formalisation of the existence of a tracial state on a unital C*-algebra, together
with finitely many elements of the algebra, whose moments are not matricial.
This is the failure of the Connes embedding property in moment form. The Lean package is called `NonmatricialTrace`.

## The Challenge

The statement and its proof are a Challenge and Solution pair in the format of Palomar, a registry of
formalisations checked by comparing the statement file against the proof file with Lean's kernel.
[`NonmatricialTrace/Challenge.lean`](NonmatricialTrace/Challenge.lean) (Lean core and Mathlib only) states

```lean
theorem NonmatricialTrace.Challenge.not_all_matricial :
    ¬ ∀ (B : Type) [CStarAlgebra B] (τ : TracialState B) (m : ℕ) (e : Fin m → B),
      IsMatricial τ.τ e
```

A tracial state `τ` on `B` with elements `e 1, …, e m` is *matricial* if, for some ultrafilter `ω` on `ℕ`,
dimensions `d i ≥ 1` and matrices `y i j ∈ M_{d i}(ℂ)`, every word `w` in the `e j` and `(e j)*`
satisfies `τ (w (e)) = lim_{i → ω} tr_{d i} (w (y i))`, with `tr_d` the normalised trace. The existence
of a non-matricial trace is the failure of the Connes embedding property for II₁ factors (Connes 1976;
Pisier, *Tensor products of C\*-algebras and operator spaces*, §12.1, with Kirchberg's criterion).
This equivalence is not formalised here.

[`NonmatricialTrace/Solution.lean`](NonmatricialTrace/Solution.lean) repeats every Challenge declaration verbatim and proves the theorem.

## Layout

* [`NonmatricialTrace/Challenge.lean`](NonmatricialTrace/Challenge.lean), [`Solution.lean`](NonmatricialTrace/Solution.lean): the compared pair ([`comparator.json`](comparator.json)).
* [`NonmatricialTrace/`](NonmatricialTrace), the rest: the proof, built on the library MIPRE (synchronous games,
  commuting-operator and tracial values, MIP\* = RE), with guards in [`Axioms.lean`](NonmatricialTrace/Axioms.lean) and a positive
  boundary test in [`SelfTest.lean`](NonmatricialTrace/SelfTest.lean). The directories follow the namespaces:
  [`Tracial/`](NonmatricialTrace/Tracial) (tracial separation), [`PSSTW/`](NonmatricialTrace/PSSTW) and
  [`KPS/`](NonmatricialTrace/KPS) (results of the literature), and the matricial moments and main theorem in the top directory.
* [`UnivCStar/`](UnivCStar): universal C\*-algebras on generators and relations.
* [`blueprint/`](blueprint): the [blueprint](https://levene-math.github.io/connes-embedding-lean/), with a dependency graph linked to the Lean declarations.
* [`scripts/`](scripts), [`.github/workflows/`](.github/workflows): the Palomar checks, the blueprint tooling and CI.

## Build and check

Lean `v4.35.0-rc3` (see [`lean-toolchain`](lean-toolchain)), Mathlib `v4.35.0-rc3`.

```
lake exe cache get      # Mathlib cache
lake build              # builds MIPRE (about 1600 files) from the pinned commit, then this package
lake build NonmatricialTraceChallenge NonmatricialTraceSolution
lake comparator         # Challenge versus Solution, permitted axioms propext, Quot.sound, Classical.choice
```

`lake comparator` needs Linux with `bubblewrap` installed. The blueprint is built with
`leanblueprint` (`pip install leanblueprint`) and a TeX Live installation.

The dependency MIPRE (Vidick, <https://github.com/vidick/MIPRE-formalization>) is a Lake `git` require
pinned to the full commit `5926bdff5db621f44682a101007ef2fe3ae8d970`. It is not modified. Declarations written
here that follow MIPRE or the literature are in the namespaces `NonmatricialTrace.Tracial`,
`NonmatricialTrace.PSSTW` and `NonmatricialTrace.KPS`, and nothing is added to the namespace `MIPRE`. Files that adapt MIPRE files keep the original copyright line and have a statement of the changes in their headers.

## Use of AI

Most of the Lean and of the blueprint text was written by AI coding agents, mainly Claude (Anthropic),
and directed by the author. The kernel checks the Lean and the proof chain is `sorry`-free.
The statement in `Challenge.lean` was written and reviewed by the author. See [`formalization.yaml`](formalization.yaml) for the
full disclosure.

## Sources

The proof combines the synchronous-game formalisation MIPRE (Vidick, built on Ji, Natarajan, Vidick,
Wright and Yuen, *MIP\* = RE*), the deformation of approximate projective measurements of Kim, Paulsen
and Schafhauser, the correspondence between synchronous commuting correlations and tracial states of
Paulsen, Severini, Stahlke, Todorov and Winter, and the synchronous route of Frei, *Connes implies
Tsirelson: a simple proof*. The blueprint, chapter 2, gives the precise statements used and their
sources, and [`formalization.yaml`](formalization.yaml) lists the references.

## Licence

Copyright (c) 2026 Rupert Levene. Licensed under Apache-2.0, see [`LICENSE`](LICENSE).
