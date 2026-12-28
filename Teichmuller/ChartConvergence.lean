module

public import Teichmuller.SegmentCoefficient
public import Teichmuller.PlaneReduction
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Local convergence of isothermal charts along metric segments

The planar input asks only for Lipschitz coefficients on a disk converging
uniformly with a common Lipschitz constant. We supply those estimates and
recover the scaling identity for the actual metrics in the reference chart.
The choices are local to the fixed parameter t₀.
-/

@[expose] public noncomputable section
open Set Metric Filter Complex
open scoped Manifold ContDiff NNReal Topology
namespace Teichmuller
open Wirtinger

/-- A nonsingular C¹ chart integrating the complex structure defined by μ. -/
def IntegratesOn (μ : ℂ → ℂ) (V : Set ℂ) (e : OpenPartialHomeomorph ℂ ℂ) : Prop :=
  e.source = V ∧ ContDiffOn ℝ 1 e V ∧ (∀ z ∈ V, (fderiv ℝ e z).IsInvertible) ∧
  ∀ z ∈ V, ∀ v, fderiv ℝ e z (planeStructure (μ z) v) = I * fderiv ℝ e z v

/-- The specialization of the planar convergence theorem used below. -/
def PlaneChartConvergence : Prop :=
  ∀ {c : ℂ} {ρ : ℝ} {C : ℝ≥0} {μ : unitInterval → ℂ → ℂ} {t₀ : unitInterval},
    0 < ρ → (∀ t, ∀ z ∈ ball c ρ, ‖μ t z‖ < 1) →
    (∀ t, HolderOnWith C 1 (μ t) (ball c ρ)) →
    TendstoUniformlyOn μ (μ t₀) (𝓝 t₀) (ball c ρ) →
    ∃ V : Set ℂ, IsOpen V ∧ c ∈ V ∧ V ⊆ ball c ρ ∧
      ∃ (e : OpenPartialHomeomorph ℂ ℂ) (es : unitInterval → OpenPartialHomeomorph ℂ ℂ),
        IntegratesOn (μ t₀) V e ∧ (∀ᶠ t in 𝓝 t₀, IntegratesOn (μ t) V (es t)) ∧
        TendstoUniformlyOn (fun t => ⇑(es t)) e (𝓝 t₀) V ∧
        TendstoUniformlyOn (fun t => fderiv ℝ (es t)) (fderiv ℝ e) (𝓝 t₀) V

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- The metric condition in the coordinates of the original reference chart. -/
def ConformalOn (q : SmoothMetric S) (x : S) (V : Set ℂ)
    (e : OpenPartialHomeomorph ℂ ℂ) : Prop :=
  e.source = V ∧ ContDiffOn ℝ 1 e V ∧
    ∀ z ∈ V, 0 < LinearMap.det (fderiv ℝ e z).toLinearMap ∧
      ∃ a : ℝ, 0 < a ∧ ∀ v, ‖fderiv ℝ e z v‖ ^ 2 = a * chartMetric q x z v

theorem IntegratesOn.conformal {q : SmoothMetric S} {x : S} {V : Set ℂ}
    {e : OpenPartialHomeomorph ℂ ℂ} (h : IntegratesOn (chartMu q x) V e)
    (hs : V ⊆ (chartAt ℂ x).target) : ConformalOn q x V e := by
  refine ⟨h.1, h.2.1, fun z hz => ?_⟩
  have hq := planeMetric_chartMetric q x (hs hz)
  apply hq.scales_of_injective
  · obtain ⟨A, ha⟩ := h.2.2.1 z hz
    rw [← ha]
    exact A.injective
  · exact dbar_of_planeStructure (norm_chartMu_lt_one q x (hs hz)) (h.2.2.2 z hz)

/-- At every fixed parameter, there are charts on a common neighbourhood
which converge there together with their real derivatives. -/
theorem segment_charts_converge (solve : PlaneChartConvergence)
    (p q : SmoothMetric S) (x : S) (t₀ : unitInterval) :
    ∃ V : Set ℂ, IsOpen V ∧ (chartAt ℂ x) x ∈ V ∧ V ⊆ (chartAt ℂ x).target ∧
      ∃ (e : OpenPartialHomeomorph ℂ ℂ) (es : unitInterval → OpenPartialHomeomorph ℂ ℂ),
        ConformalOn (metricSegment p q t₀) x V e ∧
        (∀ᶠ t in 𝓝 t₀, ConformalOn (metricSegment p q t) x V (es t)) ∧
        TendstoUniformlyOn (fun t => ⇑(es t)) e (𝓝 t₀) V ∧
        TendstoUniformlyOn (fun t => fderiv ℝ (es t)) (fderiv ℝ e) (𝓝 t₀) V := by
  let E := chartAt ℂ x
  have hm : E x ∈ E.target := E.map_source (mem_chart_source ℂ x)
  obtain ⟨ρ, hρ, hs⟩ := nhds_basis_closedBall.mem_iff.mp (E.open_target.mem_nhds hm)
  have hk := isCompact_closedBall (E x) ρ
  obtain ⟨C, hC⟩ := uniform_lipschitz_chartMu_segment p q x hk hs
  have ht := (tendstoUniformlyOn_chartMu_segment p q x hk hs t₀).mono ball_subset_closedBall
  obtain ⟨V, ho, hmem, hV, e, es, he, hes, hu, hd⟩ := solve (C := C) hρ
    (fun t z hz => norm_chartMu_lt_one (metricSegment p q t) x (hs (ball_subset_closedBall hz)))
    (fun t => ((hC t).mono ball_subset_closedBall).holderOnWith) ht
  have hsub := hV.trans (ball_subset_closedBall.trans hs)
  exact ⟨V, ho, hmem, hsub, e, es, he.conformal hsub,
    hes.mono (fun _ h => h.conformal hsub), hu, hd⟩

end Teichmuller
end
