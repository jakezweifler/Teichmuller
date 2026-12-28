module

public import Teichmuller.MetricEquation
public import Teichmuller.LocalChart
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit isothermal coordinates by two one-variable integrals

If μ = (A(x) - B(y)) / (A(x) + B(y)), the coordinate is the sum of a
primitive of A and i times a primitive of B. This includes every smooth μ
locally depending on the real coordinate alone. No planar integrability
theorem is used here.
-/

@[expose] public noncomputable section
open Complex Filter Set
open scoped ContDiff Topology Manifold
namespace Teichmuller
namespace Separated

def primitive (a : ℝ) (A : ℝ → ℂ) (x : ℝ) : ℂ := ∫ t in a..x, A t

/-- On a small interval about a, one primitive works at all its points. -/
theorem primitive_spec {a : ℝ} {A : ℝ → ℂ} (ha : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ A x) :
    ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ (primitive a A) x ∧
      HasDerivAt (primitive a A) (A x) x := by
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp ha
  let V := Metric.ball a r
  have ho : IsOpen V := Metric.isOpen_ball
  have hm : a ∈ V := Metric.mem_ball_self hr
  have hc : ContDiffOn ℝ ∞ A V := fun x hx => (hsub hx).contDiffWithinAt
  have hd (x : ℝ) (hx : x ∈ V) : HasDerivAt (primitive a A) (A x) x := by
    have hseg : uIcc a x ⊆ V := by
      rw [← segment_eq_uIcc]
      exact (convex_ball a r).segment_subset hm hx
    exact intervalIntegral.integral_hasDerivAt_right
      ((hc.continuousOn.mono hseg).intervalIntegrable)
      (hc.continuousOn.stronglyMeasurableAtFilter ho x hx)
      (hc.continuousOn.continuousAt (ho.mem_nhds hx))
  have hs : ContDiffOn ℝ ∞ (primitive a A) V := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen ho]
    exact ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,
      hc.congr (fun x hx => (hd x hx).deriv)⟩
  filter_upwards [ho.mem_nhds hm] with x hx
  exact ⟨hs.contDiffAt (ho.mem_nhds hx), hd x hx⟩

/-- An explicit, centred complex-valued solution. -/
def coordinate (c : ℂ) (A B : ℝ → ℂ) (z : ℂ) : ℂ :=
  primitive c.re A z.re + I * primitive c.im B z.im

@[simp] theorem coordinate_center (c : ℂ) (A B : ℝ → ℂ) : coordinate c A B c = 0 := by
  simp [coordinate, primitive]

theorem derivatives {c z : ℂ} {A B : ℝ → ℂ}
    (ha : HasDerivAt (primitive c.re A) (A z.re) z.re)
    (hb : HasDerivAt (primitive c.im B) (B z.im) z.im) :
    Wirtinger.dz (fderiv ℝ (coordinate c A B) z) = (A z.re + B z.im) / 2 ∧
    Wirtinger.dbar (fderiv ℝ (coordinate c A B) z) = (A z.re - B z.im) / 2 := by
  have h := (ha.hasFDerivAt.comp z reCLM.hasFDerivAt).add
    ((hb.hasFDerivAt.comp z imCLM.hasFDerivAt).const_mul I)
  change HasFDerivAt (coordinate c A B) _ z at h
  rw [h.fderiv]
  simp [Wirtinger.dz, Wirtinger.dbar, ← mul_assoc, sub_eq_add_neg]

end Separated

/-- A local separation of the Beltrami coefficient. The factors may be complex. -/
def SeparatedAt (μ : ℂ → ℂ) (c : ℂ) : Prop :=
  ∃ A B : ℝ → ℂ, (∀ᶠ x in 𝓝 c.re, ContDiffAt ℝ ∞ A x) ∧
    (∀ᶠ y in 𝓝 c.im, ContDiffAt ℝ ∞ B y) ∧
    ∀ᶠ z in 𝓝 c, A z.re + B z.im ≠ 0 ∧
      A z.re - B z.im = μ z * (A z.re + B z.im)

open Separated in
theorem SeparatedAt.solve {μ : ℂ → ℂ} {c : ℂ} {U : Set ℂ}
    (hs : SeparatedAt μ c) (hu : IsOpen U) (hc : c ∈ U) :
    ∃ (w : ℂ → ℂ) (V : Set ℂ), IsOpen V ∧ c ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ w V ∧
      ∀ z ∈ V, Wirtinger.dz (fderiv ℝ w z) ≠ 0 ∧
        Wirtinger.dbar (fderiv ℝ w z) = μ z * Wirtinger.dz (fderiv ℝ w z) := by
  obtain ⟨A, B, ha, hb, he⟩ := hs
  have h₁ := (continuous_re.continuousAt (x := c)).eventually (primitive_spec ha)
  have h₂ := (continuous_im.continuousAt (x := c)).eventually (primitive_spec hb)
  have hU : ∀ᶠ z in 𝓝 c, z ∈ U := hu.mem_nhds hc
  obtain ⟨V, hV, ho, hmem⟩ := mem_nhds_iff.mp ((hU.and he).and (h₁.and h₂))
  refine ⟨coordinate c A B, V, ho, hmem, fun _ hz => (hV hz).1.1, ?_, ?_⟩
  · intro z hz
    obtain ⟨hA, hB⟩ := (hV hz).2
    exact ((hA.1.comp z reCLM.contDiff.contDiffAt).add
      (contDiffAt_const.mul (hB.1.comp z imCLM.contDiff.contDiffAt))).contDiffWithinAt
  · intro z hz
    obtain ⟨hne, heq⟩ := (hV hz).1.2
    obtain ⟨hA, hB⟩ := (hV hz).2
    obtain ⟨hu', hv'⟩ := derivatives (c := c) (z := z) hA.2 hB.2
    rw [hu', hv', heq, mul_div_assoc]
    exact ⟨div_ne_zero hne two_ne_zero, rfl⟩

/-- If μ depends only on x near c, integrate (1 + μ)/(1 - μ) in x
and use the identity function in y. -/
theorem separatedAt_of_real_coordinate {μ : ℂ → ℂ} {c : ℂ} {U : Set ℂ}
    (ho : IsOpen U) (hc : c ∈ U) (hs : ContDiffOn ℝ ∞ μ U)
    (hb : ∀ z ∈ U, ‖μ z‖ < 1)
    (hr : ∀ᶠ z in 𝓝 c, μ ((z.re : ℂ) + c.im * I) = μ z) : SeparatedAt μ c := by
  let L : ℝ → ℂ := fun x => (x : ℂ) + c.im * I
  have hL : ContDiff ℝ ∞ L := ofRealCLM.contDiff.add contDiff_const
  have h₀ : L c.re = c := re_add_im c
  have hne (z : ℂ) (hz : z ∈ U) : 1 - μ z ≠ 0 := by
    intro h
    have b := hb z hz
    rw [← sub_eq_zero.mp h, norm_one] at b
    exact lt_irrefl _ b
  refine ⟨fun x => (1 + μ (L x)) / (1 - μ (L x)), fun _ => 1, ?_,
    Eventually.of_forall fun _ => contDiffAt_const, ?_⟩
  · have hx : ∀ᶠ x in 𝓝 c.re, L x ∈ U :=
      hL.continuous.continuousAt (ho.mem_nhds (h₀.symm ▸ hc))
    filter_upwards [hx] with x h
    have hd := (hs.contDiffAt (ho.mem_nhds h)).comp x hL.contDiffAt
    simp only [div_eq_mul_inv]
    exact (contDiffAt_const.add hd).mul ((contDiffAt_const.sub hd).inv (hne _ h))
  · filter_upwards [ho.mem_nhds hc, hr] with z hz h
    change μ (L z.re) = μ z at h
    rw [h]
    have hn := hne z hz
    constructor
    · have e : (1 + μ z) / (1 - μ z) + 1 = 2 / (1 - μ z) := by
        field_simp
        ring
      rw [e]
      exact div_ne_zero two_ne_zero hn
    · field_simp
      ring

/-- A metric with locally separated coefficients has isothermal coordinates. -/
theorem local_isothermal_of_separated {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] [IsManifold 𝓘(ℂ, ℂ) ∞ S] (q : SmoothMetric S)
    (h : ∀ x, SeparatedAt (chartMu q x) ((chartAt ℂ x) x)) : LocalIsothermal q := by
  apply LocalSolutions.localIsothermal
  apply ChartSolutions.localSolutions
  intro x
  exact (h x).solve (chartAt ℂ x).open_target ((chartAt ℂ x).map_source (mem_chart_source ℂ x))

/-- In particular this applies if, in each chosen chart near its centre,
the coefficient varies only with the real coordinate. -/
theorem local_isothermal_of_real_coordinate {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] [IsManifold 𝓘(ℂ, ℂ) ∞ S] (q : SmoothMetric S)
    (h : ∀ x, ∀ᶠ z in 𝓝 ((chartAt ℂ x) x),
      chartMu q x ((z.re : ℂ) + ((chartAt ℂ x) x).im * I) = chartMu q x z) :
    LocalIsothermal q := by
  apply local_isothermal_of_separated q
  intro x
  exact separatedAt_of_real_coordinate (chartAt ℂ x).open_target
    ((chartAt ℂ x).map_source (mem_chart_source ℂ x)) (contDiffOn_chartMu q x)
    (fun z hz => norm_chartMu_lt_one q x hz) (h x)

end Teichmuller
end
