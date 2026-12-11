# Two routes to `matricial_of_tracialEmbedding`

Decision (2026-12-10): go with Route K first. Keep Route P open as a documented alternative, to be developed later and compared. If P turns out easier, it may be publishable, though its originality is unchecked.

Current status (source inspection, 2026-12-11): **Route K is fully implemented in the source**. The direct final theorem is `NonmatricialTrace.Connes.exists_II1_factor_not_embeddable`. Route P remains unproved. This note records the current source layout; final compilation of the current tree is still pending, and no fresh build or Sonic verification is claimed here.

## Route K (implemented): Kaplansky density plus bicommutant

Textbook route, Murphy ch. 4. The double-commutant approximation and the self-adjoint Kaplansky density theorem are proved in `Connes/KaplanskyRoute.lean` as `bicommutant_strongApprox` and `kaplansky_selfAdjoint`. The approximation chain is also available with `KaplanskySelfAdjoint` as an explicit hypothesis through the `_of` lemmas. The route ends in `matricial_of_tracialEmbedding_K` and `routeK : MatricialOfTracialEmbedding`; the old target is no longer a `sorry`.

The assembly in `Connes/Final.lean` applies `exists_II1_factor_not_embeddable_of` to `routeK`, producing `NonmatricialTrace.Connes.exists_II1_factor_not_embeddable` directly. The old sorried `Statement.lean` target and the former `.Final` namespace workaround are both gone: `Statement.lean` now contains the definitions `IsII₁Factor` and `TracialEmbedding`, while the proved theorem lives directly in `NonmatricialTrace.Connes`.

## Route P (alternative, unproved): L2-projection shortcut

Avoid Kaplansky. Project in L2 onto the span of the matrix images and bound the norm through rank-one test matrices. Partial material already lives in `Connes/Embed.lean` (`emb`, `tr_emb`) and the route-neutral target is `MatricialOfTracialEmbedding` in `Connes/Core.lean`. P-only ingredients already written include `Connes/Bound.lean` (`ntr_mono`, `ntr_conj_le`) and the L2 norm API in `Connes/Hilbert.lean`.

No Route P proof body, `RouteP.lean`, `FinalP.lean`, or `AxiomsP.lean` exists in the current source. In particular, there is no existing `FinalP` import switch or alternative proved final theorem. Route P remains a documented plan, not a second implementation.

## Branching and route-neutrality rule

Work shared by both routes (statements, `Embed.lean` embedding and trace lemmas, `Sanity.lean`, and the assembly in `Core.lean`) stays route-neutral. When K replaces P-specific steps, do not delete the P material. Move it to branch `route-P` (or keep it in `Connes/RouteP/`) with a header comment saying which lemma it was meant to prove.

At the divergence point record for each route: line count, number of auxiliary lemmas, whether it needs Mathlib gaps filled, and wall-clock effort, so the two can be compared. The divergence point is the first route-specific lemma. K: Kaplansky for the unit ball of `lambda(A0)` in `R`. P: the norm bound for the L2 projection onto the span of the `emb n` images.

## Current layout (source inspection, 2026-12-11)

- `Connes/Statement.lean`: route-neutral definitions `IsII₁Factor` and `TracialEmbedding`; no old sorried final-statement stub.
- `Connes/Route.lean`: everything up to the route-specific step. `extreme_gns_factor` is proved, and the old sorried `matricial_of_tracialEmbedding` and separate assembly were removed earlier.
- `Connes/Core.lean`: imports `Route` but no route. It defines `MatricialOfTracialEmbedding : Prop` and proves `exists_II1_factor_not_embeddable_of (h : MatricialOfTracialEmbedding)`, the route-neutral assembly.
- `Connes/KaplanskyRoute.lean`: imports `Core` and contains the complete Route K implementation, including `bicommutant_strongApprox`, `kaplansky_selfAdjoint`, `KaplanskySelfAdjoint`, the `_of` lemmas, `matricial_of_tracialEmbedding_K`, and `routeK`.
- `Connes/Final.lean`: imports `Core` and `KaplanskyRoute`; proves `NonmatricialTrace.Connes.exists_II1_factor_not_embeddable := exists_II1_factor_not_embeddable_of routeK`. There is no `NonmatricialTrace.Connes.Final` namespace.
- `Connes/Axioms.lean`: the axiom guard for Route K. It contains `#guard_sorry_free` checks for `extreme_gns_factor`, `bicommutant_strongApprox`, `kaplansky_selfAdjoint`, `routeK`, and the direct final theorem, together with `#print axioms` commands. It also retains the explicit-hypothesis helpers `routeK_of_kaplansky` and `exists_II1_factor_not_embeddable_of_kaplansky_gns`; the latter's `ExtremeGNSFactor` hypothesis is unnecessary but harmless.
- `NonmatricialTrace.lean`: imports `Connes.Final` and `Connes.Axioms`, so the Route K result and its guard are part of the current root-module source layout.

Source search finds no proof `sorry` in `Connes/`; the only matches are prose saying that `Route.lean` and `KaplanskyRoute.lean` contain no `sorry`. The success of the guards and the printed axiom dependencies for this exact tree must still be confirmed by the pending final compilation.

## Adding and comparing Route P later

Develop P against the same route-neutral `MatricialOfTracialEmbedding` interface, preserving the completed K implementation and the direct public theorem name. Any alternative final assembly or axiom checks should be designed only once P actually proves that interface; the present tree has no `FinalP` switch. Keep the shared core unchanged where possible, retain P-specific work separately, and use the measurements in the branching rule for a substantive future K/P comparison rather than treating the current K completion as evidence about P's difficulty.

## Verification status

This inventory comes from reading the current source files only. No Lean build, Git/GitHub operation, or Sonic job was run while preparing this note. Final compilation and verification of the current tree remain pending; no fresh Sonic verification is asserted.
