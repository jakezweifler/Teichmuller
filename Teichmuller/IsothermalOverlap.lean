module

public import Teichmuller.Riemann
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Oriented isothermal charts and holomorphic coordinate changes

Only a pointwise scale factor is needed. On the intersection of two charts
the ratio of their scale factors gives the similarity ratio squared of the
coordinate change, whose orientation selects the holomorphic case.
-/

@[expose] public noncomputable section

open scoped Manifold ContDiff Topology
namespace Teichmuller
local notation "J" => 𝓘(ℝ, ℂ)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The real differential of a coordinate, expressed in the original atlas. -/
def chartD (e : OpenPartialHomeomorph S ℂ) (x : S) : ℂ →ₗ[ℝ] ℂ :=
  ((tangentSpaceCastModel J (e x)).toLinearEquiv.toLinearMap).comp
    ((mfderiv J J e x).toLinearMap.comp
      (tangentSpaceCastModel J x).symm.toLinearEquiv.toLinearMap)

variable [IsManifold J ∞ S]

/-- A real smooth coordinate that is positively oriented and isothermal for q. -/
structure IsothermalChart (q : SmoothMetric S) (e : OpenPartialHomeomorph S ℂ) : Prop where
  smooth : ContMDiffOn J J ∞ e e.source
  smooth_symm : ContMDiffOn J J ∞ e.symm e.target
  positive : ∀ x ∈ e.source, 0 < LinearMap.det (chartD e x)
  norm_sq : ∀ x ∈ e.source, ∃ a : ℝ, 0 < a ∧ ∀ z : ℂ,
    ‖chartD e x z‖ ^ 2 = a * q.val ⟨x, (tangentSpaceCastModel J x).symm z⟩

/-- Local existence, without a choice of atlas or any overlap condition. -/
def LocalIsothermal (q : SmoothMetric S) : Prop :=
  ∀ x : S, ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source ∧ IsothermalChart q e

namespace IsothermalChart
variable {q : SmoothMetric S} {e f : OpenPartialHomeomorph S ℂ}

theorem scales (he : IsothermalChart q e) (x : S) (hx : x ∈ e.source) :
    ∃ a : ℝ, 0 < a ∧ ∀ z : ℂ, q.val ⟨x, (tangentSpaceCastModel J x).symm z⟩ =
      a * ‖chartD e x z‖ ^ 2 := by
  obtain ⟨a, ha, h⟩ := he.norm_sq x hx
  refine ⟨a⁻¹, inv_pos.mpr ha, fun z => ?_⟩
  rw [h, inv_mul_cancel_left₀ ha.ne']

/-- The coordinate matrix of the derivative of the inverse chart. -/
private def backD (e : OpenPartialHomeomorph S ℂ) (z : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  ((tangentSpaceCastModel J (e.symm z)).toLinearEquiv.toLinearMap).comp
    ((mfderiv J J e.symm z).toLinearMap.comp
      (tangentSpaceCastModel J z).symm.toLinearEquiv.toLinearMap)

private theorem composite (he : IsothermalChart q e) (hf : IsothermalChart q f)
    {z : ℂ} (hz : z ∈ e.target) (hx : e.symm z ∈ f.source) :
    (fderiv ℝ (f ∘ e.symm) z).toLinearMap =
      (chartD f (e.symm z)).comp (backD e z) := by
  have hi := (he.smooth_symm.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hj := (hf.smooth.contMDiffAt (f.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have h := mfderiv_comp z hj hi
  rw [mfderiv_eq_fderiv] at h
  exact congrArg (fun d => (((tangentSpaceCastModel J (f (e.symm z))).toLinearEquiv.toLinearMap).comp
    (d.toLinearMap.comp (tangentSpaceCastModel J z).symm.toLinearEquiv.toLinearMap))) h

private theorem right_inv (he : IsothermalChart q e) {z : ℂ} (hz : z ∈ e.target) :
    (chartD e (e.symm z)).comp (backD e z) = LinearMap.id := by
  have h : e ∘ e.symm =ᶠ[𝓝 z] id :=
    Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hz) (fun _ hw => e.right_inv hw)
  rw [← he.composite he hz (e.map_target hz), h.fderiv_eq, fderiv_id]
  rfl

/-- The overlap map is complex differentiable at every point of its domain. -/
theorem transition_differentiableAt (he : IsothermalChart q e) (hf : IsothermalChart q f)
    {z : ℂ} (hz : z ∈ e.target) (hx : e.symm z ∈ f.source) :
    DifferentiableAt ℂ (f ∘ e.symm) z := by
  have hi := (he.smooth_symm.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hj := (hf.smooth.contMDiffAt (f.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hr := mdifferentiableAt_iff_differentiableAt.mp (hj.comp z hi)
  refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hr, ?_⟩
  have hcomp := he.composite hf hz hx
  have hinv := he.right_inv hz
  have hpos : 0 < LinearMap.det (backD e z) := by
    have hp : 0 < LinearMap.det ((chartD e (e.symm z)).comp (backD e z)) := by
      rw [hinv, LinearMap.det_id]
      exact zero_lt_one
    rw [LinearMap.det_comp] at hp
    exact pos_of_mul_pos_right hp (he.positive _ (e.map_target hz)).le
  have hd : 0 < LinearMap.det (fderiv ℝ (f ∘ e.symm) z).toLinearMap := by
    rw [hcomp, LinearMap.det_comp]
    exact mul_pos (hf.positive _ hx) hpos
  obtain ⟨a, ha, ea⟩ := he.scales _ (e.map_target hz)
  obtain ⟨b, hb, eb⟩ := hf.norm_sq _ hx
  have sim : ∀ t : ℂ, ‖(fderiv ℝ (f ∘ e.symm) z).toLinearMap t‖ ^ 2 =
      (b * a) * ‖t‖ ^ 2 := by
    intro t
    rw [hcomp, LinearMap.comp_apply, eb, ea, ← LinearMap.comp_apply, hinv, LinearMap.id_apply,
      mul_assoc]
  have hl := complex_linear_of_similarity _ hd ⟨_, mul_pos hb ha, sim⟩ 1
  rw [mul_one] at hl
  exact hl

/-- Transition maps are holomorphic on the entire overlap. -/
theorem transition (he : IsothermalChart q e) (hf : IsothermalChart q f) :
    ContDiffOn ℂ ∞ (e.symm.trans f) (e.symm.trans f).source := by
  refine DifferentiableOn.contDiffOn ?_ (e.symm.trans f).open_source
  intro z hz
  exact (he.transition_differentiableAt hf hz.1 hz.2).differentiableWithinAt

end IsothermalChart
end Teichmuller
end
