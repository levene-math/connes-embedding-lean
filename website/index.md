---
layout: default
title: NonmatricialTrace
---

<header class="page-header">
  <h1>{{ site.title }}</h1>
</header>

A Lean 4 / Mathlib formalization that some tracial state on a unital C\*-algebra, together
with finitely many elements of the algebra, has moments that are not matricial. This is the
failure of the Connes embedding property in moment form. The statement is
[`NonmatricialTrace/Challenge.lean`](https://github.com/levene-math/connes-embedding-lean/blob/main/NonmatricialTrace/Challenge.lean),
which imports Mathlib only.

It also formalises [Connes' original embedding problem](https://doi.org/10.2307/1971057): there is a separable II₁ factor that has no
trace-preserving embedding into the tracial ultrapower of the hyperfinite II₁ factor for any
nonprincipal ultrafilter. The standalone statement is
[`NonmatricialTrace/ConnesChallenge.lean`](https://github.com/levene-math/connes-embedding-lean/blob/main/NonmatricialTrace/ConnesChallenge.lean).

## Links

- [Blueprint](blueprint/): the proof plan with its dependency graph
- [Blueprint (pdf)](blueprint.pdf)
- [GitHub repository](https://github.com/levene-math/connes-embedding-lean)
