module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Charts from compact parametrizations

Continuous parametrizations on a common compact domain induce mutually
inverse continuous maps on their images if they have the same fibers.
An open partial homeomorphism results by restricting to open subimages.
-/

@[expose] public noncomputable section
open Topology Set Function
namespace Teichmuller

variable {D X Y : Type*} [TopologicalSpace D] [CompactSpace D] [Nonempty D]
  [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]

omit [T2Space Y] in
private theorem compact_factor {f : D → X} {g : D → Y} (hf : Continuous f) (hg : Continuous g)
    (hs : ∀ a b, f a = f b → g a = g b) :
    ∃ u : X → Y, (∀ a, u (f a) = g a) ∧ ContinuousOn u (range f) := by
  let u := g ∘ invFun f
  have he (a) : u (f a) = g a := hs _ _ (invFun_eq ⟨a, rfl⟩)
  have hq : IsQuotientMap (rangeFactorization f) :=
    IsQuotientMap.of_surjective_continuous rangeFactorization_surjective hf.rangeFactorization
  refine ⟨u, he, ?_⟩
  rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
  exact hg.congr fun a ↦ (he a).symm

theorem exists_chart_of_compact {f : D → X} {g : D → Y} (hf : Continuous f) (hg : Continuous g)
    (hs : ∀ a b, f a = f b ↔ g a = g b) {U : Set D} (ho : IsOpen (f '' U))
    (hp : IsOpen (g '' U)) :
    ∃ e : OpenPartialHomeomorph X Y, e.source = f '' U ∧ e.target = g '' U ∧
      ∀ a, e (f a) = g a := by
  obtain ⟨u, hu, cu⟩ := compact_factor hf hg fun a b ↦ (hs a b).mp
  obtain ⟨v, hv, cv⟩ := compact_factor hg hf fun a b ↦ (hs a b).mpr
  exact ⟨{
    toFun := u
    invFun := v
    source := f '' U
    target := g '' U
    map_source' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha, (hu a).symm⟩
    map_target' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha, (hv a).symm⟩
    left_inv' := by rintro _ ⟨a, _, rfl⟩; rw [hu, hv]
    right_inv' := by rintro _ ⟨a, _, rfl⟩; rw [hv, hu]
    open_source := ho
    open_target := hp
    continuousOn_toFun := cu.mono (image_subset_range _ _)
    continuousOn_invFun := cv.mono (image_subset_range _ _)
  }, rfl, rfl, hu⟩

end Teichmuller
end
