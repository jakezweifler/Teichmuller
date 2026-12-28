# Classification of surfaces

These files are adapted from [mccorvie/classification-of-surfaces at e3c7230f](https://github.com/mccorvie/classification-of-surfaces/tree/e3c7230fe78d7b056a415d9ecae6f77887046b32)
under the [Apache 2.0 license](LICENSE). The selection consists of
[EvalStatement](EvalStatement.lean) and its imports. The result classifies
compact connected topological surfaces with boundary.

The Teichmuller port converts the Lean 4.32 sources to the Lean 4.36 module
system, updates mathlib names and syntax, and adapts proof steps to changes
in elaboration, typeclass inference, transparency, induction and rewriting.
Where needed, declarations used by exposed definitions are public.
Some files use Lean's compatibility setting for definitional equality.
The planar piecewise linear constructions are also used by the
[DifferentialGeometry port](../DifferentialGeometry/README.md).
