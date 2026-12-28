module

public import Teichmuller.Markings
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Local Beltrami equation in an ordinary complex coordinate -/

@[expose] public section
open scoped ContDiff
namespace Teichmuller

/-- A local smooth solution with nonvanishing complex derivative suffices.
No global solution, normalization at infinity, or parameter dependence occurs here. -/
def PlaneSolve : Prop :=
  ∀ {U : Set ℂ} {c : ℂ} {μ : ℂ → ℂ}, IsOpen U → c ∈ U → ContDiffOn ℝ ∞ μ U →
    (∀ z ∈ U, ‖μ z‖ < 1) →
    ∃ (w : ℂ → ℂ) (V : Set ℂ), IsOpen V ∧ c ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ w V ∧
      ∀ z ∈ V, Wirtinger.dz (fderiv ℝ w z) ≠ 0 ∧
        Wirtinger.dbar (fderiv ℝ w z) = μ z * Wirtinger.dz (fderiv ℝ w z)

end Teichmuller
end
