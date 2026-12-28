module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Teichmuller.Algebraization
public import Teichmuller.Comparison

/-!
# Connectedness for a dense space of complex points

To reach generic points one can use density. For the analytic dependence
it is enough to have local affine lifts along straight metric segments,
and separately as the labels move on one fixed curve.
-/

@[expose] public noncomputable section
namespace Teichmuller
universe u v w

/-- Each parameter has a neighbourhood with a lift to an affine chart whose
regular functions have continuous values. -/
def HasLocalLifts {T : Type w} [TopologicalSpace T] {Y : Type v} [TopologicalSpace Y]
    (a : T → Y) : Prop :=
  ∀ t, ∃ U : Set T, IsOpen U ∧ t ∈ U ∧ Nonempty (AffineLift a U)

namespace Algebraization
variable {g n : ℕ} {C : Type u} {R : Reference g}
    {Y : Type v} [TopologicalSpace Y] (A : Algebraization g n C)

/-- Dense complex classes remain dense after parametrizing them by metrics. -/
theorem dense_classify (hi : Isothermal R) (hm : HasMarkings R)
    {j : C → Y} (hd : DenseRange j) : DenseRange (j ∘ A.classify hi) := by
  change Dense (Set.range (j ∘ A.classify hi))
  rw [Set.range_comp, (A.classify_surjective hi hm).range_eq, Set.image_univ]
  exact hd

/-- Full continuity suffices. The domain is the marked quotient, including
the unpointed Teichmüller space when n = 0. -/
theorem connected_of_dense (hi : Isothermal R) (hm : HasMarkings R)
    {j : C → Y} (hd : DenseRange j) (hc : Continuous (j ∘ A.classify hi)) :
    ConnectedSpace Y := by
  let := R.marked_connected n
  have hd' : DenseRange (j ∘ A.forget hi) := by
    change Dense (Set.range (j ∘ A.forget hi))
    rw [Set.range_comp, (A.forget_surjective hi hm).range_eq, Set.image_univ]
    exact hd
  exact { toPreconnectedSpace := hd'.preconnectedSpace (A.continuous_forget hi j hc)
          toNonempty := Nonempty.map (j ∘ A.forget hi) inferInstance }

/-- The analytic dependence required along a single metric direction, with
the marked points held fixed on the smooth reference surface. -/
def SegmentLifts (hi : Isothermal R) (j : C → Y) (p : SmoothMetric R.carrier) : Prop :=
  ∀ (q : SmoothMetric R.carrier) (x : Configuration R.carrier n),
    HasLocalLifts (fun t => j (A.classify hi (metricSegment p q t, x)))

/-- There is no joint continuity assumption in the metric and the labels. -/
theorem connected_of_segments (hi : Isothermal R) (hm : HasMarkings R)
    {j : C → Y} (hd : DenseRange j) (p : SmoothMetric R.carrier)
    (hconfig : Continuous (fun x => j (A.classify hi (p, x))))
    (hseg : A.SegmentLifts hi j p) : ConnectedSpace Y :=
  connectedSpace_of_metric_segments (j ∘ A.classify hi) (A.dense_classify hi hm hd)
    p hconfig (fun q x => continuous_of_affineLifts _ (hseg q x))

theorem connected_of_segments_zero (A₀ : Algebraization g 0 C)
    (hi : Isothermal R) (hm : HasMarkings R)
    {j : C → Y} (hd : DenseRange j) (p : SmoothMetric R.carrier)
    (hseg : A₀.SegmentLifts hi j p) : ConnectedSpace Y :=
  A₀.connected_of_segments hi hm hd p continuous_of_discreteTopology hseg

open AlgebraicGeometry CategoryTheory in
/-- A completely scheme-level alternative to using the stack topology API.
The presentation need only be surjective on points, and the image of every
complex point of its domain must be represented by a complex curve. -/
theorem connected_of_atlas {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
    [LocallyOfFiniteType f] (a : X → Y) (ha : Continuous a) (hs : Function.Surjective a)
    (j : C → Y)
    (hr : ∀ x : Spec (CommRingCat.of ℂ) ⟶ X, x ≫ f = 𝟙 _ →
      a (x (IsLocalRing.closedPoint ℂ)) ∈ Set.range j)
    (hi : Isothermal R) (hm : HasMarkings R) (p : SmoothMetric R.carrier)
    (hconfig : Continuous (fun x => j (A.classify hi (p, x))))
    (hseg : A.SegmentLifts hi j p) : ConnectedSpace Y :=
  A.connected_of_segments hi hm (denseRange_of_covers_points f a j ha hs hr) p hconfig hseg

end Algebraization
end Teichmuller
end
