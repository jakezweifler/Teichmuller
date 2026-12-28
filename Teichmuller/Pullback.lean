module

public import Teichmuller.Metrics
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Pulling back smooth metrics by markings

The metric on the reference surface induced by a smooth marking `f : S → T`
has squared norm `v ↦ q (df v)`. This construction respects composition and is
continuous in the metric for the compact-open topology on tangent bundles.
-/

@[expose] public noncomputable section

open scoped Manifold ContDiff

namespace Teichmuller

local notation "J" => 𝓘(ℝ, ℂ)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold J ∞ S]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold J ∞ T]
    {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsManifold J ∞ U]

/-- Pull back a squared norm by a diffeomorphism. The differential is injective
on each tangent space, so the new form remains positive definite. -/
def pullMetric (f : S ≃ₘ^∞⟮J, J⟯ T) (q : SmoothMetric T) : SmoothMetric S := by
  have hd : ContMDiff ((J).prod J) ((J).prod J) ∞ (tangentMap J J f) :=
    f.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)
  refine ⟨q.val.comp ⟨tangentMap J J f, hd.continuous⟩, q.property.1.comp hd, ?_, ?_⟩
  · intro x
    obtain ⟨b, hb⟩ := q.property.2.1 (f x)
    let L := (mfderiv J J f x).toLinearMap
    exact ⟨b.compl₁₂ L L, fun v => hb (L v)⟩
  · intro x v hv
    have hi : Function.Injective (mfderiv J J f x) := by
      rw [← f.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (f.mfderivToContinuousLinearEquiv (by simp) x).injective
    exact q.property.2.2 (f x) (mfderiv J J f x v)
      (fun h => hv (hi (h.trans (map_zero (mfderiv J J f x)).symm)))

@[simp] theorem pullMetric_apply (f : S ≃ₘ^∞⟮J, J⟯ T) (q : SmoothMetric T)
    (v : TangentBundle J S) :
    (pullMetric f q).val v = q.val (tangentMap J J f v) := rfl

@[simp] theorem pullMetric_refl (q : SmoothMetric S) :
    pullMetric (Diffeomorph.refl J S ∞) q = q := by
  refine Subtype.ext (ContinuousMap.ext fun v => ?_)
  rw [pullMetric_apply, Diffeomorph.coe_refl, tangentMap_id]
  rfl

theorem pullMetric_trans (f : S ≃ₘ^∞⟮J, J⟯ T) (g : T ≃ₘ^∞⟮J, J⟯ U) (q : SmoothMetric U) :
    pullMetric (f.trans g) q = pullMetric f (pullMetric g q) := by
  refine Subtype.ext (ContinuousMap.ext fun v => ?_)
  rw [pullMetric_apply, Diffeomorph.coe_trans,
    tangentMap_comp (g.mdifferentiable (by simp)) (f.mdifferentiable (by simp))]
  rfl

/-- Precomposition by the derivative is continuous in the compact-open topology. -/
theorem continuous_pullMetric (f : S ≃ₘ^∞⟮J, J⟯ T) : Continuous (pullMetric f) := by
  let d : C(TangentBundle J S, TangentBundle J T) :=
    ⟨tangentMap J J f, f.contMDiff.continuous_tangentMap (by simp)⟩
  exact ((d.continuous_precomp (Z := ℝ)).comp
    (continuous_subtypeVal (p := fun q => q ∈ metrics T))).subtype_mk
    (fun q => (pullMetric f q).property)

/-- Changing the smooth reference surface induces a homeomorphism of metric spaces. -/
def pullMetricHomeomorph (f : S ≃ₘ^∞⟮J, J⟯ T) : SmoothMetric T ≃ₜ SmoothMetric S where
  toFun := pullMetric f
  invFun := pullMetric f.symm
  left_inv q := by rw [← pullMetric_trans, Diffeomorph.symm_trans_self, pullMetric_refl]
  right_inv q := by rw [← pullMetric_trans, Diffeomorph.self_trans_symm, pullMetric_refl]
  continuous_toFun := continuous_pullMetric f
  continuous_invFun := continuous_pullMetric f.symm

end Teichmuller

end
