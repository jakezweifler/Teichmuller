module

public import Teichmuller.Conformal
public import Teichmuller.Pullback

/-!
# Pulling a pointed conformal surface back to the reference surface

The same change of marking that pulls back a metric also moves each marked
point by the inverse map. This handles all ordered markings simultaneously.
-/

@[expose] public noncomputable section

open scoped Manifold ContDiff

namespace Teichmuller

local notation "J" => 𝓘(ℝ, ℂ)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold J ∞ S]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold J ∞ T]
    {n : ℕ}

/-- Express a pointed conformal structure in the coordinates of the marking. -/
def pullPresentation (f : SurfaceEquiv S T) (y : Presentation T n) : Presentation S n :=
  (pullMetric f y.1, ⟨f.symm ∘ y.2.val, f.symm.toEquiv.injective.comp y.2.property⟩)

/-- The marking is an isometry for the pulled-back metric and respects all labels. -/
theorem matches_pullPresentation {f : SurfaceEquiv S T} (hf : Positive f)
    (y : Presentation T n) : Matches f (pullPresentation f y) y where
  positive := hf
  scales := ⟨fun _ => 1, fun _ => zero_lt_one, fun _ => (one_mul _).symm⟩
  labels i := f.apply_symm_apply (y.2.val i)

theorem continuous_pullPresentation (f : SurfaceEquiv S T) :
    Continuous (pullPresentation (n := n) f) := by
  refine ((continuous_pullMetric f).comp continuous_fst).prodMk ?_
  apply Continuous.subtype_mk
  exact continuous_pi fun i =>
    f.symm.continuous.comp ((continuous_apply i).comp
      (continuous_subtypeVal.comp continuous_snd))

@[simp] theorem pullPresentation_symm (f : SurfaceEquiv S T) (y : Presentation T n) :
    pullPresentation f.symm (pullPresentation f y) = y := by
  refine Prod.ext ?_ (Subtype.ext (funext fun i => f.apply_symm_apply (y.2.val i)))
  change pullMetric f.symm (pullMetric f y.1) = y.1
  rw [← pullMetric_trans, Diffeomorph.symm_trans_self, pullMetric_refl]

/-- A different smooth reference surface gives a homeomorphic parameter space. -/
def pullPresentationHomeomorph (f : SurfaceEquiv S T) (n : ℕ) :
    Presentation T n ≃ₜ Presentation S n where
  toFun := pullPresentation f
  invFun := pullPresentation f.symm
  left_inv := pullPresentation_symm f
  right_inv := pullPresentation_symm f.symm
  continuous_toFun := continuous_pullPresentation f
  continuous_invFun := continuous_pullPresentation f.symm

end Teichmuller

end
