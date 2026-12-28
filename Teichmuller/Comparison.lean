module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.Topology.Connected.Basic

/-!
# Detecting connectedness on geometric points

For schemes locally of finite type over an algebraically closed field, every
nonempty locally closed subset has a rational point. This also detects
connectedness of a space presented by such an atlas. The atlas itself can be
disconnected. Only its image in the presented space matters.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace Teichmuller

universe u v w

variable {X : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K]
    (f : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]

/-- A locally closed nonempty locus contains a point with residue field `K`. -/
theorem exists_point_mem_of_isLocallyClosed {U : Set X} (hU : IsLocallyClosed U)
    (h : U.Nonempty) :
    ∃ p : Spec (CommRingCat.of K) ⟶ X,
      p ≫ f = 𝟙 _ ∧ p (IsLocalRing.closedPoint K) ∈ U := by
  have : JacobsonSpace ↥X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints h hU
  have hc : IsClosed ({x} : Set X) := hxc
  refine ⟨pointOfClosedPoint f x hc, pointOfClosedPoint_comp f x hc, ?_⟩
  exact (pointOfClosedPoint_apply f x hc (IsLocalRing.closedPoint K)).symm ▸ hx

/-- Every nonempty Zariski open contains a point defined over the base field. -/
theorem exists_point_mem {U : Set X} (hU : IsOpen U) (h : U.Nonempty) :
    ∃ p : Spec (CommRingCat.of K) ⟶ X,
      p ≫ f = 𝟙 _ ∧ p (IsLocalRing.closedPoint K) ∈ U :=
  exists_point_mem_of_isLocallyClosed f hU.isLocallyClosed h

variable {S : Type v} [TopologicalSpace S] {T : Type w}
    (q : X → S) (a : T → S)

/-- If the image of a parametrization contains the images of all rational
points of a continuous surjective atlas, the parametrization is dense. -/
theorem denseRange_of_covers_points (hq : Continuous q) (hs : Function.Surjective q)
    (covers : ∀ p : Spec (CommRingCat.of K) ⟶ X, p ≫ f = 𝟙 _ →
      q (p (IsLocalRing.closedPoint K)) ∈ Set.range a) :
    DenseRange a := by
  refine dense_iff_inter_open.mpr ?_
  rintro U hU ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨p, hp, hmem⟩ := exists_point_mem f (hU.preimage hq) ⟨x, hy⟩
  exact ⟨_, hmem, covers p hp⟩

/-- An analytic parametrization need only cover the images of the atlas's
rational points. Generic points need no analytic representatives. -/
theorem connectedSpace_of_covers_points [TopologicalSpace T] [ConnectedSpace T]
    (hq : Continuous q) (hs : Function.Surjective q) (ha : Continuous a)
    (covers : ∀ p : Spec (CommRingCat.of K) ⟶ X, p ≫ f = 𝟙 _ →
      q (p (IsLocalRing.closedPoint K)) ∈ Set.range a) :
    ConnectedSpace S where
  toPreconnectedSpace := (denseRange_of_covers_points f q a hq hs covers).preconnectedSpace ha
  toNonempty := Nonempty.map a inferInstance

end Teichmuller

end
