module

public import Teichmuller.SmoothCoefficient
public import Teichmuller.Segments
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Order.Compact

/-!
# Smooth parameter dependence of the local Beltrami coefficients

For a segment of squared norms, the coefficients depend jointly smoothly on
the parameter and the chart coordinate, even at the ends of the interval.
On compact subcharts both the distortion and Lipschitz bounds can be
chosen independently of the point and the parameter.
-/

@[expose] public noncomputable section
open Set
open scoped Manifold ContDiff NNReal Topology
namespace Teichmuller

/-- Smoothness of the coefficient at a point in any real parameter space.
Only positivity at that point is needed to keep the square root and
denominator away from their singularities. -/
theorem contDiffAt_metricMu {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : E → ℂ → ℝ} {a : E} (h : PlaneMetric (Q a))
    (hq : ∀ v, ContDiffAt ℝ ∞ (fun u => Q u v) a) :
    ContDiffAt ℝ ∞ (fun u => metricMu (Q u)) a := by
  have hF : ContDiffAt ℝ ∞ (fun u => metricCross (Q u)) a :=
    (((hq (1 + Complex.I)).sub (hq 1)).sub (hq Complex.I)).div_const 2
  have hD : ContDiffAt ℝ ∞ (fun u => metricDisc (Q u)) a :=
    ((hq 1).mul (hq Complex.I)).sub (hF.pow 2)
  have hs := hD.sqrt h.disc_pos.ne'
  have hden : ContDiffAt ℝ ∞ (fun u => metricDen (Q u)) a :=
    ((hq 1).add (hq Complex.I)).add (contDiffAt_const.mul hs)
  have cast {f : E → ℝ} (hf : ContDiffAt ℝ ∞ f a) :
      ContDiffAt ℝ ∞ (fun u => (f u : ℂ)) a :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp a hf
  have hnum : ContDiffAt ℝ ∞ (fun u =>
      ((Q u 1 - Q u Complex.I : ℝ) : ℂ) +
      ((2 * metricCross (Q u) : ℝ) : ℂ) * Complex.I) a :=
    (cast ((hq 1).sub (hq Complex.I))).add
      ((cast (contDiffAt_const.mul hF)).mul contDiffAt_const)
  have hi := (cast hden).inv (Complex.ofReal_ne_zero.mpr h.den_pos.ne')
  simp only [metricMu, div_eq_mul_inv]
  exact hnum.mul hi

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] (p q : SmoothMetric S) (x : S)

/-- Extend the interpolation formula to all real parameters. Positivity
is asserted only on the unit interval and the target of the chart. -/
def segmentChartMetric (u : ℝ × ℂ) (v : ℂ) : ℝ :=
  (1 - u.1) * chartMetric p x u.2 v + u.1 * chartMetric q x u.2 v

theorem segmentChartMetric_eq (t : unitInterval) (z : ℂ) :
    segmentChartMetric p q x (t, z) = chartMetric (metricSegment p q t) x z := rfl

theorem planeMetric_segmentChartMetric {u : ℝ × ℂ}
    (hu : u ∈ Icc (0 : ℝ) 1 ×ˢ (chartAt ℂ x).target) :
    PlaneMetric (segmentChartMetric p q x u) :=
  planeMetric_chartMetric (metricSegment p q ⟨u.1, hu.1⟩) x hu.2

/-- The real parameter formulation allows derivatives in t at 0 and 1. -/
def segmentMu (u : ℝ × ℂ) : ℂ := metricMu (segmentChartMetric p q x u)

@[simp] theorem segmentMu_eq_chartMu (t : unitInterval) (z : ℂ) :
    segmentMu p q x (t, z) = chartMu (metricSegment p q t) x z := rfl

theorem norm_segmentMu_lt_one {u : ℝ × ℂ}
    (hu : u ∈ Icc (0 : ℝ) 1 ×ˢ (chartAt ℂ x).target) :
    ‖segmentMu p q x u‖ < 1 :=
  (planeMetric_segmentChartMetric p q x hu).norm_mu_lt_one

theorem contDiffAt_segmentMu {u : ℝ × ℂ}
    (hu : u ∈ Icc (0 : ℝ) 1 ×ˢ (chartAt ℂ x).target) :
    ContDiffAt ℝ ∞ (segmentMu p q x) u := by
  apply contDiffAt_metricMu (planeMetric_segmentChartMetric p q x hu)
  intro v
  have he (r : SmoothMetric S) :
      ContDiffAt ℝ ∞ (fun w : ℝ × ℂ => chartMetric r x w.2 v) u :=
    ((contDiffOn_chartMetric r x v).contDiffAt
      ((chartAt ℂ x).open_target.mem_nhds hu.2)).comp u contDiffAt_snd
  have ht : ContDiffAt ℝ ∞ (fun w : ℝ × ℂ => w.1) u := contDiffAt_fst
  exact ((contDiffAt_const.sub ht).mul (he p)).add (ht.mul (he q))

theorem contDiffOn_segmentMu :
    ContDiffOn ℝ ∞ (segmentMu p q x) (Icc (0 : ℝ) 1 ×ˢ (chartAt ℂ x).target) :=
  fun _ hu => (contDiffAt_segmentMu p q x hu).contDiffWithinAt

theorem continuousOn_segmentMu :
    ContinuousOn (segmentMu p q x) (Icc (0 : ℝ) 1 ×ˢ (chartAt ℂ x).target) :=
  (contDiffOn_segmentMu p q x).continuousOn

theorem continuousOn_chartMu_segment :
    ContinuousOn (fun u : unitInterval × ℂ => chartMu (metricSegment p q u.1) x u.2)
      (univ ×ˢ (chartAt ℂ x).target) := by
  let f : unitInterval × ℂ → ℝ × ℂ := fun u => (u.1, u.2)
  have hf : Continuous f :=
    (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd
  have h : ContinuousOn (segmentMu p q x ∘ f) (univ ×ˢ (chartAt ℂ x).target) :=
    (continuousOn_segmentMu p q x).comp hf.continuousOn
      (fun u hu => ⟨u.1.property, hu.2⟩)
  simpa only [Function.comp_def, f, segmentMu_eq_chartMu] using h

/-- A single strict ellipticity bound works on the whole metric segment
and every point of a compact subset of the coordinate domain. -/
theorem uniform_bound_chartMu_segment {K : Set ℂ} (hK : IsCompact K)
    (hsub : K ⊆ (chartAt ℂ x).target) :
    ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ (t : unitInterval) (z : ℂ), z ∈ K →
      ‖chartMu (metricSegment p q t) x z‖ ≤ k := by
  rcases K.eq_empty_or_nonempty with rfl | h
  · exact ⟨0, le_rfl, zero_lt_one, fun _ _ hz => False.elim hz⟩
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK
  have hcont := (continuousOn_segmentMu p q x).norm.mono (prod_mono (Subset.refl _) hsub)
  obtain ⟨u, hu, hmax⟩ := hc.exists_isMaxOn ((nonempty_Icc.mpr zero_le_one).prod h) hcont
  refine ⟨‖segmentMu p q x u‖, norm_nonneg _, norm_segmentMu_lt_one p q x
    (u := u) ⟨hu.1, hsub hu.2⟩, ?_⟩
  intro t z hz
  rw [← segmentMu_eq_chartMu]
  exact hmax (a := ((t : ℝ), z)) ⟨t.property, hz⟩

/-- A joint Lipschitz estimate on compact subcharts. Convexity of the subchart
is unnecessary since the formula is smooth on a neighbourhood of each point. -/
theorem exists_lipschitzOnWith_segmentMu {K : Set ℂ} (hK : IsCompact K)
    (hsub : K ⊆ (chartAt ℂ x).target) :
    ∃ L : ℝ≥0, LipschitzOnWith L (segmentMu p q x) (Icc (0 : ℝ) 1 ×ˢ K) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_Icc.prod hK)
  intro u hu
  have hf : ContDiffAt ℝ 1 (segmentMu p q x) u :=
    (contDiffAt_segmentMu p q x (u := u) ⟨hu.1, hsub hu.2⟩).of_le (by simp)
  obtain ⟨L, V, hV, hL⟩ := hf.exists_lipschitzOnWith
  exact ⟨L, V, mem_nhdsWithin_of_mem_nhds hV, hL⟩

/-- All coefficients along the segment have a common spatial Lipschitz constant. -/
theorem uniform_lipschitz_chartMu_segment {K : Set ℂ} (hK : IsCompact K)
    (hsub : K ⊆ (chartAt ℂ x).target) :
    ∃ L : ℝ≥0, ∀ t : unitInterval, LipschitzOnWith L (chartMu (metricSegment p q t) x) K := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_segmentMu p q x hK hsub
  refine ⟨L, fun t => LipschitzOnWith.of_dist_le_mul ?_⟩
  intro z hz w hw
  simpa only [segmentMu_eq_chartMu, dist_prod_same_left] using
    hL.dist_le_mul ((t : ℝ), z) ⟨t.property, hz⟩ ((t : ℝ), w) ⟨t.property, hw⟩

/-- The Lipschitz constant in the parameter is uniform on the compact subchart. -/
theorem uniform_lipschitz_param_chartMu_segment {K : Set ℂ} (hK : IsCompact K)
    (hsub : K ⊆ (chartAt ℂ x).target) :
    ∃ L : ℝ≥0, ∀ z ∈ K,
      LipschitzWith L (fun t : unitInterval => chartMu (metricSegment p q t) x z) := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_segmentMu p q x hK hsub
  refine ⟨L, fun z hz => LipschitzWith.of_dist_le_mul ?_⟩
  intro t s
  simpa only [segmentMu_eq_chartMu, dist_prod_same_right, Subtype.dist_eq] using
    hL.dist_le_mul ((t : ℝ), z) ⟨t.property, hz⟩ ((s : ℝ), z) ⟨s.property, hz⟩

/-- On compact subcharts the coefficients converge uniformly as the parameter
approaches any point of the interval, including either endpoint. -/
theorem tendstoUniformlyOn_chartMu_segment {K : Set ℂ} (hK : IsCompact K)
    (hsub : K ⊆ (chartAt ℂ x).target) (t₀ : unitInterval) :
    TendstoUniformlyOn (fun t : unitInterval => chartMu (metricSegment p q t) x)
      (chartMu (metricSegment p q t₀) x) (𝓝 t₀) K := by
  obtain ⟨L, hL⟩ := uniform_lipschitz_param_chartMu_segment p q x hK hsub
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  have ht : Continuous (fun t : unitInterval => (L : ℝ) * dist t₀ t) :=
    continuous_const.mul (continuous_const.dist continuous_id)
  have he : (L : ℝ) * dist t₀ t₀ < ε := by simpa using hε
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds he)] with t ht' z hz
  exact ((hL z hz).dist_le_mul t₀ t).trans_lt ht'

end Teichmuller
end
