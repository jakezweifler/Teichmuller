module

public import Teichmuller.LocalSolutions
public import Teichmuller.MetricBeltrami
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The Beltrami coefficient of a smooth metric in a surface chart

Pull the squared norm back by the differential of an inverse chart. The
three entries used to compute the coefficient are evaluations on constant
vector fields. The positive discriminant keeps the square root smooth.
-/

@[expose] public noncomputable section
open scoped Manifold ContDiff
namespace Teichmuller

local notation "J" => 𝓘(ℝ, ℂ)
local notation "K" => 𝓘(ℂ, ℂ)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold J ∞ S]

/-- The squared norm in the coordinates of the chart at x. -/
def chartMetric (q : SmoothMetric S) (x : S) (z v : ℂ) : ℝ :=
  q.val (tangentMap J J (chartAt ℂ x).symm ⟨z, (tangentSpaceCastModel J z).symm v⟩)

theorem chartMetric_quadratic (q : SmoothMetric S) (x : S) (z : ℂ) :
    ∃ b : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ, ∀ v, chartMetric q x z v = b v v := by
  let e := chartAt ℂ x
  obtain ⟨b, hb⟩ := q.property.2.1 (e.symm z)
  let L := (mfderiv J J e.symm z).toLinearMap.comp
    (tangentSpaceCastModel J z).symm.toLinearEquiv.toLinearMap
  exact ⟨b.compl₁₂ L L, fun v => hb (L v)⟩

theorem chartMetric_pos (q : SmoothMetric S) (x : S) {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) (v : ℂ) (hv : v ≠ 0) :
    0 < chartMetric q x z v := by
  have hi := (mdifferentiable_chart (I := J) x).symm.mfderiv_injective hz
  apply q.property.2.2 ((chartAt ℂ x).symm z) _
  intro h
  have hm := hi (h.trans (map_zero (mfderiv J J (chartAt ℂ x).symm z)).symm)
  exact hv ((tangentSpaceCastModel J z).symm.injective
    (hm.trans (map_zero (tangentSpaceCastModel J z).symm).symm))

theorem contDiffOn_chartMetric (q : SmoothMetric S) (x : S) (v : ℂ) :
    ContDiffOn ℝ ∞ (fun z => chartMetric q x z v) (chartAt ℂ x).target := by
  let e := chartAt ℂ x
  let V : ℂ → TangentBundle J ℂ := fun z => ⟨z, (tangentSpaceCastModel J z).symm v⟩
  have hV : ContMDiff J ((J).prod J) ∞ V :=
    contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_const (c := v))
  intro z hz
  have he : ContMDiffOn J J ∞ e.symm e.target := contMDiffOn_chart_symm
  have hT : ContMDiffAt ((J).prod J) ((J).prod J) ∞ (tangentMap J J e.symm) (V z) :=
    (he.contMDiffAt (e.open_target.mem_nhds hz)).contMDiffAt_tangentMap (by simp)
  exact ((q.property.1.contMDiffAt.comp z (hT.comp z hV.contMDiffAt)).contDiffAt).contDiffWithinAt

/-- Moving a vector into the chart and then evaluating the pulled-back
metric recovers its original squared length. -/
theorem chartMetric_apply_mfderiv (q : SmoothMetric S) (x : S) {y : S}
    (hy : y ∈ (chartAt ℂ x).source) (v : ℂ) :
    chartMetric q x ((chartAt ℂ x) y) (localD (chartAt ℂ x) y v) =
      q.val ⟨y, (tangentSpaceCastModel J y).symm v⟩ := by
  let e := chartAt ℂ x
  let L := (mfderiv J J e.symm (e y)).comp (mfderiv J J e y)
  have he : L = ContinuousLinearMap.id ℝ (TangentSpace J y) :=
    (mdifferentiable_chart (I := J) x).symm_comp_deriv hy
  let f : S × ℂ → ℝ := fun p => q.val ⟨p.1, (tangentSpaceCastModel J p.1).symm p.2⟩
  have h : (e.symm (e y), tangentSpaceCastModel J y (L ((tangentSpaceCastModel J y).symm v))) =
      (y, v) := by
    rw [e.left_inv hy, he, ContinuousLinearMap.id_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact congrArg f h

/-- Real coordinate changes in the auxiliary complex atlas preserve orientation. -/
theorem chart_positive [IsManifold K ∞ S] (x : S) {y : S}
    (hy : y ∈ (chartAt ℂ x).source) : 0 < LinearMap.det (localD (chartAt ℂ x) y) := by
  let e := chartAt ℂ x
  let D := localD e y
  let d : ℂ →L[ℂ] ℂ := (tangentSpaceCastModel K (e y)) ∘L
    (mfderiv K K e y) ∘L (tangentSpaceCastModel K y).symm
  have hc : HasFDerivWithinAt (writtenInExtChartAt J J y e) d
      (Set.range J) ((extChartAt J y) y) :=
    ((mdifferentiable_chart (I := K) x).mdifferentiableAt hy).hasMFDerivAt.2
  have hr := ((mdifferentiable_chart (I := J) x).mdifferentiableAt hy).hasMFDerivAt.2
  have hu : UniqueDiffWithinAt ℝ (Set.range J) ((extChartAt J y) y) :=
    (J).uniqueDiffOn _ (Set.mem_range_self ((chartAt ℂ y) y))
  have he : LinearMap.toContinuousLinearMap D = d.restrictScalars ℝ :=
    hu.eq hr (hc.restrictScalars ℝ)
  have hI : D Complex.I = Complex.I * D 1 := by
    change (LinearMap.toContinuousLinearMap D) Complex.I =
      Complex.I * (LinearMap.toContinuousLinearMap D) 1
    rw [he]
    change d Complex.I = Complex.I * d 1
    simpa only [smul_eq_mul, mul_one] using d.map_smul Complex.I (1 : ℂ)
  have hn : D 1 ≠ 0 := by
    have hi : Function.Injective D := (tangentSpaceCastModel J (e y)).injective.comp
      (((mdifferentiable_chart (I := J) x).mfderiv_injective hy).comp
        (tangentSpaceCastModel J y).symm.injective)
    exact fun h => one_ne_zero (hi (h.trans (map_zero D).symm))
  have hd : LinearMap.det D = ‖D 1‖ ^ 2 := by
    rw [det_eq_jacobian, Wirtinger.jacobian, LinearMap.coe_toContinuousLinearMap',
      hI, Complex.I_mul_re, Complex.I_mul_im, mul_neg, sub_neg_eq_add,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  exact hd.symm ▸ pow_pos (norm_pos_iff.mpr hn) 2

theorem planeMetric_chartMetric (q : SmoothMetric S) (x : S) {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) : PlaneMetric (chartMetric q x z) :=
  ⟨chartMetric_quadratic q x z, chartMetric_pos q x hz⟩

/-- Beltrami coefficient determined by the metric in the chart at x. -/
def chartMu (q : SmoothMetric S) (x : S) (z : ℂ) : ℂ := metricMu (chartMetric q x z)

theorem norm_chartMu_lt_one (q : SmoothMetric S) (x : S) {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) : ‖chartMu q x z‖ < 1 :=
  (planeMetric_chartMetric q x hz).norm_mu_lt_one

/-- Smoothness of the coefficient uses only the three functions
z ↦ q_z(1), q_z(i), and q_z(1+i). -/
theorem contDiffOn_chartMu (q : SmoothMetric S) (x : S) :
    ContDiffOn ℝ ∞ (chartMu q x) (chartAt ℂ x).target := by
  let U := (chartAt ℂ x).target
  let Q := chartMetric q x
  have hq : ∀ v, ContDiffOn ℝ ∞ (fun z => Q z v) U := contDiffOn_chartMetric q x
  have hF : ContDiffOn ℝ ∞ (fun z => metricCross (Q z)) U :=
    (((hq (1 + Complex.I)).sub (hq 1)).sub (hq Complex.I)).div_const 2
  have hD : ContDiffOn ℝ ∞ (fun z => metricDisc (Q z)) U :=
    ((hq 1).mul (hq Complex.I)).sub (hF.pow 2)
  have hs := hD.sqrt (fun _ hz => (planeMetric_chartMetric q x hz).disc_pos.ne')
  have hden : ContDiffOn ℝ ∞ (fun z => metricDen (Q z)) U :=
    ((hq 1).add (hq Complex.I)).add (contDiffOn_const.mul hs)
  have cast {f : ℂ → ℝ} (h : ContDiffOn ℝ ∞ f U) :
      ContDiffOn ℝ ∞ (fun z => (f z : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn h
  have hnum : ContDiffOn ℝ ∞ (fun z =>
      ((Q z 1 - Q z Complex.I : ℝ) : ℂ) +
      ((2 * metricCross (Q z) : ℝ) : ℂ) * Complex.I) U :=
    (cast ((hq 1).sub (hq Complex.I))).add
      ((cast (contDiffOn_const.mul hF)).mul contDiffOn_const)
  have hi := (cast hden).inv (fun _ hz =>
    Complex.ofReal_ne_zero.mpr (planeMetric_chartMetric q x hz).den_pos.ne')
  unfold chartMu metricMu
  simp only [div_eq_mul_inv]
  exact hnum.mul hi

end Teichmuller
end
