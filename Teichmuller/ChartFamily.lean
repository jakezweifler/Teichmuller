module

public import Teichmuller.ChartFamilySolver
public import Teichmuller.ChartFamilyTransport

/-!
# Parameter dependence of isothermal coordinates

Fix a parameter and a point. One affine normalization, dilation and cutoff give
coefficients in a common small ball of the supported Hölder space. The solutions
and their first derivatives converge uniformly on the unit disc. Pulling them
back yields isothermal coordinates on one open neighbourhood of the original point.
-/

@[expose] public noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff NNReal Topology

namespace Teichmuller
open ChartFamily Wirtinger

/-- A uniformly convergent family of disk-valued coefficients with a common
Lipschitz constant admits locally convergent charts with convergent derivatives. -/
theorem planeChartConvergence : PlaneChartConvergence := by
  intro c ρ C μ t₀ hρ hb hl hu
  let a := μ t₀ c
  have ha : ‖a‖ < 1 := hb t₀ c (mem_ball_self hρ)
  obtain ⟨r, hr, K, hm, h0, hL, hU⟩ :=
    recenter_family hρ hb hl hu (inverseNormalized a)
  obtain ⟨δ, hδ, hsolve⟩ := solve_small_family t₀
  obtain ⟨ε, hε, hscale, β, hsmall, hlim, heq⟩ := cutoff_family hr hδ h0 hL hU
  obtain ⟨ψ, hreg, hnear, hinv, hbel, hψ, hdψ⟩ := hsolve β hsmall hlim
  obtain ⟨V, ho, hc, hs, es, he, hconv, hdconv⟩ := transport ha hε hb (hm.comp hscale)
    hreg hnear hinv (t₀ := t₀) (by
      filter_upwards [heq] with t ht
      intro w hw
      rw [hbel, ht w hw]) hψ hdψ
  exact ⟨V, ho, hc, hs, es t₀, es, he.self_of_nhds, he, hconv, hdconv⟩

/-- Along every metric segment, on one fixed neighbourhood, the conformal charts
can be chosen to converge uniformly together with their real differentials. -/
theorem metricSegment_charts_converge {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] (p q : SmoothMetric S) (x : S) (t₀ : unitInterval) :
    ∃ V : Set ℂ, IsOpen V ∧ (chartAt ℂ x) x ∈ V ∧ V ⊆ (chartAt ℂ x).target ∧
      ∃ (e : OpenPartialHomeomorph ℂ ℂ) (es : unitInterval → OpenPartialHomeomorph ℂ ℂ),
        ConformalOn (metricSegment p q t₀) x V e ∧
        (∀ᶠ t in 𝓝 t₀, ConformalOn (metricSegment p q t) x V (es t)) ∧
        TendstoUniformlyOn (fun t => ⇑(es t)) e (𝓝 t₀) V ∧
        TendstoUniformlyOn (fun t => fderiv ℝ (es t)) (fderiv ℝ e) (𝓝 t₀) V :=
  segment_charts_converge planeChartConvergence p q x t₀

end Teichmuller
end
