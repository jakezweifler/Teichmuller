module

public import Teichmuller.SmoothCoefficient
public import Teichmuller.PlaneReduction

/-!
# Solving the metric equation in a reference chart

We apply the planar result only on the target of one chart. Composing the
solution with the chart gives a coordinate on the original surface. The
chain rule and the inverse-chart identity eliminate the coordinate metric.
-/

@[expose] public noncomputable section
open scoped Manifold ContDiff Topology
namespace Teichmuller
local notation "J" => 𝓘(ℝ, ℂ)
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Chain rule with the derivatives expressed in the chosen charts. -/
theorem localD_postcomp {e : S → ℂ} {y : S} {w : ℂ → ℂ}
    (he : MDifferentiableAt J J e y) (hw : DifferentiableAt ℝ w (e y)) :
    localD (w ∘ e) y = (fderiv ℝ w (e y)).toLinearMap.comp (localD e y) := by
  have ht := mfderiv_comp y hw.mdifferentiableAt he
  unfold localD
  rw [ht, mfderiv_eq_fderiv]
  rfl

variable [IsManifold J ∞ S]

/-- Only the coefficients of this metric, near the chart centres, need to be integrated. -/
def ChartSolutions (q : SmoothMetric S) : Prop :=
  ∀ x : S, ∃ (w : ℂ → ℂ) (V : Set ℂ), IsOpen V ∧ (chartAt ℂ x) x ∈ V ∧
    V ⊆ (chartAt ℂ x).target ∧ ContDiffOn ℝ ∞ w V ∧
    ∀ z ∈ V, Wirtinger.dz (fderiv ℝ w z) ≠ 0 ∧
      Wirtinger.dbar (fderiv ℝ w z) = chartMu q x z * Wirtinger.dz (fderiv ℝ w z)

/-- The scalar Beltrami equation gives actual solutions in the original smooth atlas. -/
theorem ChartSolutions.localSolutions [IsManifold 𝓘(ℂ, ℂ) ∞ S]
    {q : SmoothMetric S} (solve : ChartSolutions q) : LocalSolutions q := by
  intro x
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  obtain ⟨w, V, hopen, hcenter, hsub, hw, heq⟩ := solve x
  refine ⟨w ∘ e, ?_⟩
  have hm : e ⁻¹' V ∈ 𝓝 x := (e.continuousAt hx) (hopen.mem_nhds hcenter)
  filter_upwards [e.open_source.mem_nhds hx, hm] with y hy hyV
  have hv : ContDiffAt ℝ ∞ w (e y) := hw.contDiffAt (hopen.mem_nhds hyV)
  have he : ContMDiffAt J J ∞ e y :=
    (show ContMDiffOn J J ∞ e e.source from contMDiffOn_chart).contMDiffAt
      (e.open_source.mem_nhds hy)
  refine ⟨hv.contMDiffAt.comp y he, ?_⟩
  have hchain := localD_postcomp (he.mdifferentiableAt (by simp)) (hv.differentiableAt (by simp))
  obtain ⟨hn, hb⟩ := heq (e y) hyV
  obtain ⟨hpos, a, ha, hnorm⟩ := (planeMetric_chartMetric q x (hsub hyV)).scales hn hb
  rw [hchain, LinearMap.det_comp]
  refine ⟨mul_pos hpos (chart_positive x hy), a, ha, fun z => ?_⟩
  exact (hnorm (localD e y z)).trans (congrArg (a * ·) (chartMetric_apply_mfderiv q x hy z))

theorem PlaneSolve.localSolutions (solve : PlaneSolve) [IsManifold 𝓘(ℂ, ℂ) ∞ S]
    (q : SmoothMetric S) : LocalSolutions q := by
  apply ChartSolutions.localSolutions
  intro x
  let e := chartAt ℂ x
  exact solve e.open_target (e.map_source (mem_chart_source ℂ x)) (contDiffOn_chartMu q x)
    (fun z hz => norm_chartMu_lt_one q x hz)

end Teichmuller
end
