/-
Copyright (c) 2026 Rupert Levene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rupert Levene
-/
module

public import NonmatricialTrace.Connes.Sanity6
public import NonmatricialTrace.Connes.SanityUltrapower
public import NonmatricialTrace.Connes.SanityFactor
public import NonmatricialTrace.Connes.SanityUHF
public import NonmatricialTrace.Connes.SanityHyperfinite
public import NonmatricialTrace.Connes.SanityRFactor

@[expose] public section

/-!
# Connes statement self-tests

`Sanity6` imports `Sanity` and `Sanity2` through `Sanity5` transitively. Together these modules
check the hyperfinite construction's trace and diagonal embedding, the tracial ultrapower and its
2-norm, injectivity of trace-preserving embeddings, and negative controls for the `IsII₁Factor`
definition and related faithfulness and centrality properties. `SanityHyperfinite` proves infinite
dimensionality of `R`. `SanityRFactor` completes the positive control by proving the full
`IsII₁Factor` predicate, including triviality of the centre using uniqueness of the UHF trace.
-/
