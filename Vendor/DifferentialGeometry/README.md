# DifferentialGeometry surface smoothing

The source is [qinz1yang/differential-geometry at 260d78bd](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f).
See [LICENSE](LICENSE) and [NOTICE](NOTICE) and the attribution and modification
records under [External](External). That directory contains upstream adaptations
of results from CanonicalTopology, ClassificationOfSurfaces, Schoenflies and
Tau Ceti. The source maps describe the original upstream import. Full upstream
archives and unrelated developments are available at the linked revision.

The selected modules provide local smoothing at points, on segments and
inside disks, the geometry of triangulations, and change of model space.
The Teichmuller port shares overlapping planar geometry modules with
[ClassificationOfSurfaces](../ClassificationOfSurfaces/README.md) and adapts
proofs to the project's exact mathlib revision, including the orientation of
the commuting square for `cokernel.map`. The upstream sources already target
Lean 4.36.0. The global compact-surface argument lives in `Teichmuller/`.

The changes also supply the scalar parameters introduced in
`ContinuousLinearMap.smulRightL` and disambiguate a smooth-transition lemma
shared with Tau Ceti. The adaptations of the simplicial skeleton and
triangle replacement arguments in [SmoothSurfaceSkeleton](../../Teichmuller/SmoothSurfaceSkeleton.lean)
and [SmoothSurfaceTriangles](../../Teichmuller/SmoothSurfaceTriangles.lean)
retain the upstream notices. They allow boundary edges and protect a
specified closed subset of the smooth locus.
