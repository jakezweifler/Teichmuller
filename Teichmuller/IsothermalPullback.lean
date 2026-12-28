module

public import Teichmuller.IsothermalAtlas

/-!
# Isothermal charts for existing conformal structures

The preferred charts of a Riemann surface are isothermal for any Hermitian
metric. They pull back along any orientation-preserving conformal map of
smooth surfaces. Thus the local and global existence problems are equivalent.
-/

@[expose] public noncomputable section
open scoped Manifold ContDiff
namespace Teichmuller
local notation "J" => 𝓘(ℝ, ℂ)
local notation "K" => 𝓘(ℂ, ℂ)

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold J ∞ S]
    [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold J ∞ T]
    {p : SmoothMetric S} {q : SmoothMetric T}

namespace IsothermalChart

section Complex
variable [IsManifold K ∞ S]

/-- In the original complex atlas, the derivative of a chart is multiplication
by one nonzero complex number. -/
theorem chartD_mul (y : S) {x : S} (hx : x ∈ (chartAt ℂ y).source) (z : ℂ) :
    chartD (chartAt ℂ y) x z = z * chartD (chartAt ℂ y) x 1 := by
  let e := chartAt ℂ y
  let d : ℂ →L[ℂ] ℂ := (tangentSpaceCastModel K (e x)) ∘L
    (mfderiv K K e x) ∘L (tangentSpaceCastModel K x).symm
  have hK : e.MDifferentiable K K := mdifferentiable_chart y
  have hJ : e.MDifferentiable J J := mdifferentiable_chart y
  have hc : HasFDerivWithinAt (writtenInExtChartAt J J x e) d
      (Set.range J) ((extChartAt J x) x) := (hK.mdifferentiableAt hx).hasMFDerivAt.2
  have hr := (hJ.mdifferentiableAt hx).hasMFDerivAt.2
  have hu : UniqueDiffWithinAt ℝ (Set.range J) ((extChartAt J x) x) :=
    (J).uniqueDiffOn _ (Set.mem_range_self ((chartAt ℂ x) x))
  have he : LinearMap.toContinuousLinearMap (chartD e x) = d.restrictScalars ℝ :=
    hu.eq hr (hc.restrictScalars ℝ)
  change (LinearMap.toContinuousLinearMap (chartD e x)) z =
    z * (LinearMap.toContinuousLinearMap (chartD e x)) 1
  rw [he]
  change d z = z * d 1
  simpa only [smul_eq_mul, mul_one] using d.map_smul z (1 : ℂ)

omit [IsManifold K ∞ S] in
theorem chartD_one_nonzero (y : S) {x : S} (hx : x ∈ (chartAt ℂ y).source) :
    chartD (chartAt ℂ y) x 1 ≠ 0 := by
  have hd : (chartAt ℂ y).MDifferentiable J J := mdifferentiable_chart y
  have hi : Function.Injective (chartD (chartAt ℂ y) x) :=
    (tangentSpaceCastModel J ((chartAt ℂ y) x)).injective.comp
      ((hd.mfderiv_injective hx).comp (tangentSpaceCastModel J x).symm.injective)
  exact fun h => one_ne_zero (hi (h.trans (map_zero _).symm))

theorem chartD_positive (y : S) {x : S} (hx : x ∈ (chartAt ℂ y).source) :
    0 < LinearMap.det (chartD (chartAt ℂ y) x) := by
  rw [det_eq_jacobian, Wirtinger.jacobian, LinearMap.coe_toContinuousLinearMap',
    chartD_mul y hx Complex.I, Complex.I_mul_re, Complex.I_mul_im,
    mul_neg, sub_neg_eq_add, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr (chartD_one_nonzero y hx)) _

/-- A preferred chart is isothermal on its entire domain. -/
theorem of_hermitian (hp : Hermitian p) (y : S) : IsothermalChart p (chartAt ℂ y) where
  smooth := contMDiffOn_chart
  smooth_symm := contMDiffOn_chart_symm
  positive _ hx := chartD_positive y hx
  norm_sq x hx := by
    obtain ⟨a, ha, ea⟩ := hp x
    refine ⟨‖chartD (chartAt ℂ y) x 1‖ ^ 2 / a, div_pos
      (pow_pos (norm_pos_iff.mpr (chartD_one_nonzero y hx)) _) ha, fun z => ?_⟩
    rw [chartD_mul y hx z, norm_mul, mul_pow, ea, ← mul_assoc (_ / a) a,
      div_mul_cancel₀ _ ha.ne', mul_comm]

end Complex

variable {f : SurfaceEquiv S T} {e : OpenPartialHomeomorph T ℂ}

omit [IsManifold J ∞ S] in
/-- Change of variable formula in the chart coordinates. -/
theorem chartD_comp (he : IsothermalChart q e) (x : S) (hx : f x ∈ e.source) :
    chartD (f.toHomeomorph.toOpenPartialHomeomorph.trans e) x =
      (chartD e (f x)).comp (surfaceDifferential f x) := by
  have hf := f.mdifferentiable (by simp) x
  have he' := (he.smooth.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  change ((tangentSpaceCastModel J (e (f x))).toLinearEquiv.toLinearMap).comp
    ((mfderiv J J (e ∘ f) x).toLinearMap.comp
      (tangentSpaceCastModel J x).symm.toLinearEquiv.toLinearMap) = _
  rw [mfderiv_comp x he' hf]
  rfl

/-- Pull an isothermal chart back by an oriented conformal change of variable. -/
theorem pullback (he : IsothermalChart q e) (hf : Positive f) (hs : Scales f p q) :
    IsothermalChart p (f.toHomeomorph.toOpenPartialHomeomorph.trans e) where
  smooth := he.smooth.comp f.contMDiff.contMDiffOn (fun _ hx => hx.2)
  smooth_symm := f.symm.contMDiff.comp_contMDiffOn (he.smooth_symm.mono fun _ hx => hx.1)
  positive x hx := by
    rw [he.chartD_comp x hx.2, LinearMap.det_comp]
    exact mul_pos (he.positive _ hx.2) (hf x)
  norm_sq x hx := by
    obtain ⟨a, ha, ea⟩ := he.norm_sq (f x) hx.2
    obtain ⟨b, hb, eb⟩ := hs
    refine ⟨a * b x, mul_pos ha (hb x), fun z => ?_⟩
    rw [he.chartD_comp x hx.2, LinearMap.comp_apply, ea, mul_assoc]
    exact congrArg (a * ·) (eb ⟨x, (tangentSpaceCastModel J x).symm z⟩)

end IsothermalChart

/-- The given holomorphic atlas supplies local isothermal coordinates. -/
theorem LocalIsothermal.of_hermitian [IsManifold K ∞ S] (hp : Hermitian p) : LocalIsothermal p :=
  fun x => ⟨chartAt ℂ x, mem_chart_source _ _, IsothermalChart.of_hermitian hp x⟩

theorem LocalIsothermal.pullback {f : SurfaceEquiv S T} (h : LocalIsothermal q)
    (hf : Positive f) (hs : Scales f p q) : LocalIsothermal p := by
  intro x
  obtain ⟨e, hx, he⟩ := h (f x)
  exact ⟨f.toHomeomorph.toOpenPartialHomeomorph.trans e, ⟨Set.mem_univ _, hx⟩, he.pullback hf hs⟩

/-- Precisely the remaining local analytic problem, with no global conditions. -/
theorem isothermal_iff_local {g : ℕ} (R : Reference g) :
    Isothermal R ↔ ∀ q : SmoothMetric R.carrier, LocalIsothermal q := by
  refine ⟨fun h q => ?_, isothermal_of_local R⟩
  obtain ⟨X, f, hf, hs⟩ := h q
  exact (LocalIsothermal.of_hermitian X.hermitian).pullback hf hs

end Teichmuller
end
