# Provenance of the MIPRE downstream arguments

## Source scope

The authoritative source for this inventory is MIPRE `origin/main` at commit
`5926bdff5db621f44682a101007ef2fe3ae8d970`, the commit pinned by this repository. In particular, the
references below are TeX labels in the pinned
[`blueprint/src/content/08_downstream.tex`](https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/blueprint/src/content/08_downstream.tex),
not numbers from a derived PDF. This is a source-scoped attribution, not an account of later public
branches or a claim about priority or comparative development speed.

## Architecture supplied by MIPRE

The commuting-operator Positivstellensatz route is in `sec:ds-positivstellensatz`. Its main components
at the pinned commit are:

- `lem:cone-state-gns`, the cone-state GNS construction and its identification of commuting-operator
  correlations;
- `lem:cqc-compact`, compactness of `Cqc`;
- `thm:nc-positivstellensatz`, the Archimedean-cone and Riesz-separation argument;
- `lem:sos-certificates`, exact sum-of-squares certificates with Gaussian-integer coefficients;
- `lem:valco-upper-re`, the coded certificate checker and upper semidecision of the
  commuting-operator value; and
- `thm:separation`, the Kleene fixed-point separation, with compactness giving an attaining
  correlation.

MIPRE therefore supplies the cone/GNS/Riesz-separation, exact-certificate, coded-checker and Kleene
fixed-point architecture. Blueprint Section 2 distinguishes declarations applied unchanged from the
tracial adaptations made here.

## Modifications and other literature used here

This repository uses a single family with projective relations, adds commutators as linear constraints
rather than imposing a commutator ideal, and supplies the tracial GNS completion and attainment. It
also constructs the universal PVM algebra and completes the matricial-moment assembly. These are not
attributed to the pinned MIPRE commuting-operator development.

The other source roles are distinct. Frei supplies the synchronous matrix approximation and spectral
rounding. Kim, Paulsen and Schafhauser supply the approximate-PVM deformation. Paulsen, Severini,
Stahlke, Todorov and Winter supply the tracial correlation dictionary. In particular, Frei is not the
source of the tracial-cone fixed-point engine.

## Further material at the same MIPRE pin

Projective dilation is already formalised upstream. The early NPA roadmap leaves `lem:npa-dilation`
open, but the later `lem:co-dilation` proves commutation-preserving dilation and
`thm:co-value-projective` proves projective realisation of every commuting-operator correlation. Its
principal declarations include
`MIPRE.CommutingOperatorStrategy.exists_isProjective_correlation_eq`,
`MIPRE.CommutingOperatorStrategy.exists_isProjective_value_eq` and
`MIPRE.commutingOperatorValue_eq_iSup_isProjective`. Full NPA convergence under
`thm:npa-convergence` nevertheless remains an open roadmap item. The cone proof of compactness and
upper semidecision does not establish that hierarchy or a convergence rate.

The pinned source also contains the projective commuting-operator and bipartite model infrastructure
under `sec:ds-mipco-projective` and `def:bipartite-model`, together with the proved MIPco theorem
`thm:mipco-eq-core-unconditional`. These results are real upstream developments, but their deeper
declarations are outside this repository's root import closure and are not results of this project.

## Roadmap boundaries

The pinned downstream chapter contains proposed CEP and QWEP chains. Its forward Kirchberg implication
is admitted, and its alternative real-closed-field route also has an admitted decision result. Those
roadmap assumptions are not ingredients of the proof here.

Neither this repository's two main theorems nor the compactness and separation results above are cheap
formalisations of QWEP, the general equivalence of CEP with equality of correlation sets, nonclosure of
the unclosed set `Cq`, or NPA convergence and rates. Those claims require separate work and should not
be inferred from the adapted tracial separation argument.
