module

public import Teichmuller.Metrics
public import Mathlib.LinearAlgebra.Determinant

/-!
# The local isothermal equation

The unknown is a single smooth complex-valued function on a neighbourhood.
Its differential rescales the metric to the Euclidean squared norm and
preserves orientation. Neither a local inverse nor transition functions
are part of the equation.
-/

@[expose] public noncomputable section
open scoped Manifold ContDiff Topology

namespace Teichmuller

local notation "J" => 𝓘(ℝ, ℂ)
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Real derivative of a complex coordinate function in the chosen chart. -/
def localD (w : S → ℂ) (x : S) : ℂ →ₗ[ℝ] ℂ :=
  ((tangentSpaceCastModel J (w x)).toLinearEquiv.toLinearMap).comp
    ((mfderiv J J w x).toLinearMap.comp
      (tangentSpaceCastModel J x).symm.toLinearEquiv.toLinearMap)

variable [IsManifold J ∞ S]

/-- Local oriented solutions of the metric equation. Values outside the
neighbourhood are irrelevant. -/
def LocalSolutions (q : SmoothMetric S) : Prop :=
  ∀ x : S, ∃ w : S → ℂ, ∀ᶠ y in 𝓝 x, ContMDiffAt J J ∞ w y ∧
    0 < LinearMap.det (localD w y) ∧
    ∃ a : ℝ, 0 < a ∧ ∀ z : ℂ, ‖localD w y z‖ ^ 2 =
      a * q.val ⟨y, (tangentSpaceCastModel J y).symm z⟩

end Teichmuller
end
