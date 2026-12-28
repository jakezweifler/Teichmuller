module

public import Teichmuller.LocalSolutions
public import Teichmuller.IsothermalOverlap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Producing local isothermal coordinates by the inverse function theorem

An orientation-preserving solution of the metric equation has invertible
real derivative. Apply the inverse function theorem in a source chart.
Smoothness of the local inverse is checked at each point separately.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace Teichmuller
local notation "J" => 𝓘(ℝ, ℂ)
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Express the derivative as a real linear equivalence in the plane. -/
theorem hasFDerivAt_equiv_of_positive {w : S → ℂ} {x : S}
    (hw : ContMDiffAt J J ∞ w x) (h : 0 < LinearMap.det (localD w x)) :
    ∃ L : ℂ ≃L[ℝ] ℂ, HasFDerivAt (w ∘ (chartAt ℂ x).symm)
      (L : ℂ →L[ℝ] ℂ) (chartAt ℂ x x) := by
  let L := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr h.ne')).toContinuousLinearEquiv
  refine ⟨L, ?_⟩
  have he : (L : ℂ →L[ℝ] ℂ) = (localD w x).toContinuousLinearMap := by
    ext z : 1
    exact LinearMap.equivOfIsUnitDet_apply _ _
  rw [he]
  have he' := (hw.mdifferentiableAt (by simp)).hasMFDerivAt.2
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at he'
  exact he'

theorem contDiffAt_in_chart {w : S → ℂ} {x : S} (hw : ContMDiffAt J J ∞ w x) :
    ContDiffAt ℝ ∞ (w ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  have hh := contMDiffAt_iff_source.mp hw
  rw [ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ] at hh
  exact hh.contDiffAt

/-- Smoothness of an inverse at a point only uses the differential of
the forward map and the inverse identities in a neighbourhood. -/
theorem smooth_symm_of_positive (e : OpenPartialHomeomorph S ℂ) {y : ℂ}
    (hy : y ∈ e.target) (hw : ContMDiffAt J J ∞ e (e.symm y))
    (h : 0 < LinearMap.det (localD e (e.symm y))) :
    ContMDiffAt J J ∞ e.symm y := by
  let c := chartAt ℂ (e.symm y)
  let u := c.symm.trans e
  have hu : y ∈ u.target := ⟨hy, mem_chart_source ℂ (e.symm y)⟩
  obtain ⟨L, hL⟩ := hasFDerivAt_equiv_of_positive hw h
  have hh : ContDiffAt ℝ ∞ u.symm y :=
    u.contDiffAt_symm (f₀' := L) hu hL (contDiffAt_in_chart hw)
  exact contMDiffAt_iff_target.mpr ⟨e.symm.continuousAt hy, hh.contMDiffAt⟩

theorem localD_congr {w u : S → ℂ} {x : S} (h : w =ᶠ[𝓝 x] u) :
    localD w x = localD u x := by
  unfold localD
  rw [h.mfderiv_eq (I := J) (I' := J)]
  rfl

/-- A local inverse in an arbitrarily prescribed open neighbourhood. -/
theorem exists_coordinate_of_positive {w : S → ℂ} {x : S}
    (hw : ContMDiffAt J J ∞ w x) (h : 0 < LinearMap.det (localD w x))
    {U : Set S} (ho : IsOpen U) (hx : x ∈ U) :
    ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source ∧ e.source ⊆ U ∧ EqOn e w e.source := by
  obtain ⟨L, hL⟩ := hasFDerivAt_equiv_of_positive hw h
  have h' := contDiffAt_in_chart hw
  let c := chartAt ℂ x
  let ψ := h'.toOpenPartialHomeomorph _ hL (by simp)
  have hp : c x ∈ ψ.source := h'.mem_toOpenPartialHomeomorph_source hL (by simp)
  refine ⟨(c.trans ψ).restrOpen U ho, ⟨⟨mem_chart_source ℂ x, hp⟩, hx⟩,
    fun _ hy => hy.2, ?_⟩
  intro y hy
  exact congrArg w (c.left_inv hy.1.1)

variable [IsManifold J ∞ S]

/-- Pass from local functions satisfying the equation to oriented smooth
isothermal charts on an open cover. -/
theorem LocalSolutions.localIsothermal {q : SmoothMetric S} (sol : LocalSolutions q) :
    LocalIsothermal q := by
  intro x
  obtain ⟨w, hw⟩ := sol x
  obtain ⟨U, hs, ho, hx⟩ := mem_nhds_iff.mp hw
  obtain ⟨e, he, hsub, heq⟩ := exists_coordinate_of_positive
    hw.self_of_nhds.1 hw.self_of_nhds.2.1 ho hx
  have hcoord : ∀ y ∈ e.source, ContMDiffAt J J ∞ e y ∧
      0 < LinearMap.det (localD e y) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ z : ℂ, ‖localD e y z‖ ^ 2 =
        a * q.val ⟨y, (tangentSpaceCastModel J y).symm z⟩ := by
    intro y hy
    have hw' := hs (hsub hy)
    have hloc : (e : S → ℂ) =ᶠ[𝓝 y] w :=
      Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hy) heq
    rw [localD_congr hloc]
    exact ⟨hloc.contMDiffAt_iff.mpr hw'.1, hw'.2⟩
  refine ⟨e, he, fun y hy => (hcoord y hy).1.contMDiffWithinAt, ?_,
    fun y hy => (hcoord y hy).2.1, fun y hy => (hcoord y hy).2.2⟩
  intro y hy
  have hh := hcoord (e.symm y) (e.map_target hy)
  exact (smooth_symm_of_positive e hy hh.1 hh.2.1).contMDiffWithinAt

/-- Conversely, every isothermal chart already solves the local equation on
its source. Thus passing from functions to charts adds no analytic assumption. -/
theorem LocalIsothermal.localSolutions {q : SmoothMetric S} (h : LocalIsothermal q) :
    LocalSolutions q := by
  intro x
  obtain ⟨e, hx, he⟩ := h x
  refine ⟨e, ?_⟩
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact ⟨he.smooth.contMDiffAt (e.open_source.mem_nhds hy), he.positive y hy, he.norm_sq y hy⟩

theorem localSolutions_iff_localIsothermal (q : SmoothMetric S) :
    LocalSolutions q ↔ LocalIsothermal q :=
  ⟨LocalSolutions.localIsothermal, LocalIsothermal.localSolutions⟩

end Teichmuller
end
