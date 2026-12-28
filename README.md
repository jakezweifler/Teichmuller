# Teichmuller

This Lean library constructs a path-connected marked metric quotient for every
genus `g` and every number `n` of distinct ordered labels. The map to
biholomorphism classes of labelled compact Riemann surfaces is surjective.
[Connectedness](Teichmuller/Connectedness.lean) contains the main theorems.

* `standardReference g` gives one surface for all label counts.
* `marked_pathConnected_and_surjective g` gives the existence statement
  simultaneously for all `n`.
* `R.marked_pathConnected_and_surjective n` works for any `R : Reference g`.
* `R.analyticEquiv n` is a bijection of the unmarked conformal quotient with
  `AnalyticClasses g n`. Its composite with `R.forget n` is `R.analyticMap n`.

For `n = 0` the marked space is `R.Tg`. For positive `n` the labels move in
an ordered configuration. The marking homotopy is on the underlying closed
surface. It need not fix punctures. The metric quotients carry the quotient
topology. The bijection above is a statement about sets and makes no choice
of topology on the analytic classes.

## Build

From the project root run

```sh
lake env lean --version
lake exe cache get
lake build
```

Skip the cache step if the matching mathlib cache is already populated. The
project uses Lean **4.36.0** and mathlib
[`6c9a0a07bbbce9b0205b16c83a17b8458f4bcdf9`](https://github.com/leanprover-community/mathlib4/tree/6c9a0a07bbbce9b0205b16c83a17b8458f4bcdf9).
Mathlib is the only direct package dependency. The selected third-party Lean
sources in [Vendor](Vendor) are built locally with the same toolchain. No
sibling project is required. A first build includes the topology and analysis
libraries used in the proofs. Smaller targets include `Teichmuller.Reference`,
`Teichmuller.Planar`, `Teichmuller.ChartFamily` and `Teichmuller.Paths`.

The [axiom audit](Checks/Axioms.lean) checks the main declarations.
The example below exercises the public interface.

## Check the interface

The following example imports the public library and uses no input beyond
the genus and number of labels. The final example spells out the map used
for any supplied reference.

```sh
lake env lean --stdin <<'LEAN'
module
import Teichmuller
open Teichmuller

example (g : ℕ) : ∃ R : Reference g, HasMarkings R ∧ Isothermal R :=
  analytic_inputs g

example (g n : ℕ) :
    PathConnectedSpace ((standardReference g).Marked n) ∧
    Function.Surjective ((standardReference g).analyticMap n) :=
  (standardReference g).marked_pathConnected_and_surjective n

example {g : ℕ} (R : Reference g) (n : ℕ) :
    PathConnectedSpace (R.Marked n) ∧
    Function.Surjective (Reference.toAnalytic R.isothermal n) :=
  R.marked_pathConnected_and_surjective n

#print axioms reference_exists
#print axioms oriented_classification
#print axioms smooth_classification
#print axioms planar
#print axioms planeChartConvergence
#print axioms metricSegment_charts_converge
#print axioms analytic_inputs
#print axioms Reference.analyticEquiv
#print axioms marked_pathConnected_and_surjective
LEAN
```

For the complete public axiom audit run
`lake env lean Checks/Axioms.lean`. The expected dependencies are
`propext`, `Classical.choice` and `Quot.sound`.

## Proof guide

### Topology, smoothness and orientation

[Reference](Teichmuller/Reference.lean) uses the Riemann sphere for genus zero
and a disc with pairwise identified boundary arcs for positive genus.
Logarithmic half-discs and sectors give complex charts at seams and the vertex.
Conjugation descends to a reflection. Its real determinant is −1 at a chosen
point. [ReferenceTorus](Teichmuller/ReferenceTorus.lean) gives an independent
square-torus construction.

[Classification](Teichmuller/Classification.lean) applies the
[ported topological classification](Vendor/ClassificationOfSurfaces/README.md).
Planar invariance of domain excludes boundary components. The
[orientable polygon](Teichmuller/ClassificationHandles.lean) has integral
abelianization of rank `2 * g`, while the
[nonorientable models](Teichmuller/ClassificationCrosscaps.lean) have nonzero
two-torsion. The invariant `HasGenus S g` uses the same integral group as
`Reference.genus`.

[SmoothSurface](Teichmuller/SmoothSurface.lean) constructs a diffeomorphism
between homeomorphic compact smooth surfaces. It applies the
[local smoothing results](Vendor/DifferentialGeometry/README.md) to a fine
triangulation in each chart, preserving smoothness on the previously treated
closed set. [OrientedClassification](Teichmuller/OrientedClassification.lean)
corrects the orientation by the reference reflection. Its hypotheses use real
smooth charts with positive transition determinants. Holomorphic charts
satisfy this condition.

### Analysis and families

[Planar](Teichmuller/Planar.lean) proves `PlaneIntegrability` using the
[Tau Ceti port](Vendor/TauCeti/README.md). Its Cauchy transform estimate
uses second differences of the kernel. [IsothermalAtlas](Teichmuller/IsothermalAtlas.lean)
assembles the smooth local solutions into a complex atlas.
[ChartFamily](Teichmuller/ChartFamily.lean) proves `PlaneChartConvergence`
under the original common Lipschitz bound and uniform convergence assumptions.
Its metric-segment specialization gives locally uniform convergence of charts
and their first derivatives at each fixed parameter.

### From metrics to curves

[Paths](Teichmuller/Paths.lean) proves path connectedness of the marked
quotient. [Integrated](Teichmuller/Integrated.lean) characterizes the
analytic map and its fibers. To realize a given labelled curve, pull back
its Hermitian metric and all its labels along one positive marking.
The original conditional results in [Analytic](Teichmuller/Analytic.lean)
remain available.

[Algebraization](Teichmuller/Algebraization.lean) and
[Transfer](Teichmuller/Transfer.lean) specify the downstream comparison.
The downstream moduli project handles analytification, GAGA, the topology
of the moduli atlas, and descent to the algebraic stack.
