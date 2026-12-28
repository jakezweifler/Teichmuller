# Tau Ceti analysis

The upstream source is [TauCetiProject/TauCeti at 617cc34f](https://github.com/TauCetiProject/TauCeti/tree/617cc34fb8f279b195f05ed70f40ca849ebab6b2).
Its [Apache 2.0 license](LICENSE) applies here. The module names and original
authorship notices have been retained. Lake builds this selection from source
against the project's mathlib pin.

The starting point was the import closure of
[Beltrami/Isothermal.lean](https://github.com/TauCetiProject/TauCeti/blob/617cc34fb8f279b195f05ed70f40ca849ebab6b2/TauCeti/Analysis/Complex/Beltrami/Isothermal.lean).
The port from Lean 4.37.0-rc1 to 4.36.0 includes API and proof adjustments.
The main mathematical changes are in the Cauchy integral estimates.

* [SecondDifference](Analysis/Complex/Pompeiu/SecondDifference.lean) and
  [KernelDifference](Analysis/Complex/Pompeiu/KernelDifference.lean) are new.
  The first recovers a Hölder bound on the derivative by dyadic subdivision.
  The second estimates the integral of the absolute second difference of the
  reciprocal kernel against a Hölder increment.
* [Schauder](Analysis/Complex/Pompeiu/Schauder.lean) combines odd cancellation
  with these estimates. This removes the dependency on the general elliptic
  regularity library. We also omitted unrelated auxiliary results in
  [Beurling](Analysis/Complex/Pompeiu/Holder/Beurling.lean).
* [HigherHolder](Analysis/Complex/Beltrami/HigherHolder.lean) exposes a
  bounded solution operator through `exists_beltrami_operator` so one operator
  can be used throughout a converging family.

The applications to the project are [Planar](../../Teichmuller/Planar.lean)
and [ChartFamily](../../Teichmuller/ChartFamily.lean).
