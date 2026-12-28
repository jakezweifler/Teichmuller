module

public import Teichmuller.Existence
public import Teichmuller.Pointed

/-!
# Testing connectedness by one-parameter families

Fix a reference metric. First move all the labels on that one surface.
For each resulting configuration, vary the metric along one straight segment
while keeping the labels fixed. The images of these segments meet the same
connected set. This tests continuity only on finite-dimensional families.
-/

@[expose] public noncomputable section

open Set
open scoped Manifold ContDiff

namespace Teichmuller

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- Interpolate the squared norms in each tangent plane. -/
def metricSegment (p q : SmoothMetric S) (t : unitInterval) : SmoothMetric S :=
  ⟨(1 - (t : ℝ)) • p.val + (t : ℝ) • q.val,
    convex_metrics S p.property q.property
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)⟩

@[simp] theorem metricSegment_zero (p q : SmoothMetric S) : metricSegment p q 0 = p := by
  apply Subtype.ext
  simp [metricSegment]

@[simp] theorem metricSegment_one (p q : SmoothMetric S) : metricSegment p q 1 = q := by
  apply Subtype.ext
  simp [metricSegment]

theorem continuous_metricSegment (p q : SmoothMetric S) : Continuous (metricSegment p q) :=
  (((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
    (continuous_subtypeVal.smul continuous_const)).subtype_mk _

variable [T2Space S] [ConnectedSpace S] {n : ℕ} {Y : Type*} [TopologicalSpace Y]

/-- The value at each presentation lies on a connected arc starting in the image
of the configurations for the base metric. -/
theorem isConnected_range_of_metric_segments
    (a : SmoothMetric S × Configuration S n → Y) (p : SmoothMetric S)
    (hc : Continuous (fun x => a (p, x)))
    (hs : ∀ q x, Continuous (fun t => a (metricSegment p q t, x))) :
    IsConnected (range a) := by
  let := configuration_connected S n
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (Configuration S n))
  refine ⟨⟨_, ⟨(p, x₀), rfl⟩⟩, isPreconnected_of_forall (a (p, x₀)) ?_⟩
  rintro _ ⟨⟨q, x⟩, rfl⟩
  let base : Configuration S n → Y := fun z => a (p, z)
  let arc : unitInterval → Y := fun t => a (metricSegment p q t, x)
  have h₀ : a (p, x) ∈ range arc := ⟨0, by simp [arc]⟩
  have h₁ : a (q, x) ∈ range arc := ⟨1, by simp [arc]⟩
  refine ⟨range base ∪ range arc, union_subset ?_ ?_, Or.inl ⟨x₀, rfl⟩, Or.inr h₁,
    IsPreconnected.union (a (p, x)) ⟨x, rfl⟩ h₀ (isPreconnected_range hc)
      (isPreconnected_range (hs q x))⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨(p, z), rfl⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨(metricSegment p q t, x), rfl⟩

/-- Only the images of the complex classes need to be hit if they are dense. -/
theorem connectedSpace_of_metric_segments
    (a : SmoothMetric S × Configuration S n → Y) (hd : DenseRange a) (p : SmoothMetric S)
    (hc : Continuous (fun x => a (p, x)))
    (hs : ∀ q x, Continuous (fun t => a (metricSegment p q t, x))) :
    ConnectedSpace Y := by
  rw [connectedSpace_iff_univ, ← hd.closure_eq]
  exact (isConnected_range_of_metric_segments a p hc hs).closure

/-- Without marked points there is no separate condition at the base metric. -/
theorem connectedSpace_of_unmarked_segments
    (a : SmoothMetric S × Configuration S 0 → Y) (hd : DenseRange a) (p : SmoothMetric S)
    (hs : ∀ q x, Continuous (fun t => a (metricSegment p q t, x))) :
    ConnectedSpace Y :=
  connectedSpace_of_metric_segments a hd p continuous_of_discreteTopology hs

end Teichmuller
end
