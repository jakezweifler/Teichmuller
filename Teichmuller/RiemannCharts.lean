module

public import Teichmuller.ChartMarkings
public import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Holomorphic uniqueness for marked solutions

When the chosen target charts belong to the complex atlas, two markings
with equal Beltrami tensors differ by a biholomorphism in mathlib's manifold
sense. This supplies the conformality field of a differential model.
-/

@[expose] public noncomputable section

open scoped Manifold
open IsManifold

namespace Teichmuller

local notation "J" => 𝓘(ℂ, ℂ)

variable {B : BeltramiBundle} [TopologicalSpace B.Surface] [CompactSpace B.Frame]

namespace ReferenceCharts.Marking

variable {A : ReferenceCharts B}
    {T U : Type*} [TopologicalSpace T] [TopologicalSpace U]
    [ChartedSpace ℂ T] [ChartedSpace ℂ U] {m : B.Surface ≃ₜ T} {n : B.Surface ≃ₜ U}
    (M : A.Marking m) (N : A.Marking n)

/-- The comparison of solutions is holomorphic at every point. -/
theorem comparison_holomorphic
    (hm : ∀ i, M.target i ∈ maximalAtlas J 1 T)
    (hn : ∀ i, N.target i ∈ maximalAtlas J 1 U)
    (h : M.differential.toBeltrami = N.differential.toBeltrami) :
    MDifferentiable J J (m.symm.trans n) := by
  intro x
  obtain ⟨i, hi⟩ := B.cover (m.symm x)
  have hx : m (B.point i) = x := by rw [hi, m.apply_symm_apply]
  rw [← hx, ← mdifferentiableWithinAt_univ]
  have hy : (m.symm.trans n) (m (B.point i)) ∈ (N.target i).source := by
    change n (m.symm (m (B.point i))) ∈ _
    rw [m.symm_apply_apply]
    exact N.mem i
  obtain ⟨_, _, hd⟩ := M.comparison_hasDerivAt N h i
  exact (mdifferentiableWithinAt_iff_of_mem_maximalAtlas (hm i) (hn i) (M.mem i) hy).mpr
    ⟨(m.symm.trans n).continuous.continuousWithinAt, hd.differentiableAt.differentiableWithinAt⟩

/-- The same argument with the markings interchanged treats the inverse. -/
theorem comparison_biholomorphic
    (hm : ∀ i, M.target i ∈ maximalAtlas J 1 T)
    (hn : ∀ i, N.target i ∈ maximalAtlas J 1 U)
    (h : M.differential.toBeltrami = N.differential.toBeltrami) :
    MDifferentiable J J (m.symm.trans n) ∧ MDifferentiable J J (m.symm.trans n).symm :=
  ⟨M.comparison_holomorphic N hm hn h, N.comparison_holomorphic M hn hm h.symm⟩

end ReferenceCharts.Marking

namespace DifferentialModel

universe v w

variable {C : Type v} {F : SurfaceFamily.{0,v,w} B.Surface C} {W : Submodule ℝ B.sections}
    [∀ c, ChartedSpace ℂ (F.surface c)]

/-- Assemble the model when biholomorphic maps intertwining admissible
markings are allowed isomorphisms. Ordered labels are automatically preserved
by the comparison homeomorphism if both markings carry the same labels. -/
def ofRiemannSurfaces (A : ReferenceCharts B)
    (charts : ∀ x : F.Marked, A.Marking x.2.val)
    (regular : ∀ x, (charts x).differential.toBeltrami.val ∈ W)
    (atlas : ∀ x i, (charts x).target i ∈ maximalAtlas J 1 (F.surface x.1))
    (iso : ∀ x y : F.Marked,
      MDifferentiable J J (x.2.val.symm.trans y.2.val) →
      MDifferentiable J J (x.2.val.symm.trans y.2.val).symm →
      F.bihol (x.2.val.symm.trans y.2.val)) : DifferentialModel B F W where
  derivative x := (charts x).differential
  regular := regular
  conformal x y h := by
    have he := ((charts x).differential.toBeltrami_eq_iff (charts y).differential).mpr h
    obtain ⟨h₁, h₂⟩ := (charts x).comparison_biholomorphic (charts y) (atlas x) (atlas y) he
    exact iso x y h₁ h₂

end DifferentialModel
end Teichmuller

end
