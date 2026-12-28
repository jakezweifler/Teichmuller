module

public import DifferentialGeometry.Topology.PiecewiseLinear.Mesh
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Locus

/-!
# Refining a triangulation for relative smoothing

Use one subdivision for two open covers of a finite complex. The image of each closed face
must fit in a target chart. Also, every closed face which meets the protected set must be
contained in the smooth locus.
-/

public section

open Set
open scoped ContDiff Manifold

namespace Homeomorph

open DifferentialGeometry.Topology.PiecewiseLinear

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  [IsManifold (𝓡 2) ∞ N]

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Subdivide inside a smooth chart so that each face can be smoothed relative to `B`. -/
theorem exists_subdivision_for_smoothing
    (h : M ≃ₜ N) (a : PartialDiffeomorph (𝓡 2) (𝓡 2) M Plane ∞)
    (K : Geometry.SimplicialComplex ℝ Plane) [Finite K.faces] (hKa : K.space ⊆ a.target)
    {B : Set M} (hB : IsClosed B) (hlocal : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ h B) :
    ∃ R : Geometry.SimplicialComplex ℝ Plane, IsSubdivision R K ∧ R.faces.Finite ∧
      ∃ b : R.faces → PartialDiffeomorph (𝓡 2) (𝓡 2) N Plane ∞,
        (∀ s : R.faces, h '' (a.symm '' convexHull ℝ (s.val : Set Plane)) ⊆ (b s).source) ∧
        ∀ s : R.faces,
          IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ h (a.symm '' convexHull ℝ (s.val : Set Plane)) ∨
            Disjoint (a.symm '' convexHull ℝ (s.val : Set Plane)) B := by
  classical
  let G := {x | IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ h x}
  have hG : IsOpen G := isOpen_setOf_isLocalDiffeomorphAt _ _ _ _
  let V : Bool → Set M := fun b => if b then G else Bᶜ
  have hV (b : Bool) : IsOpen (V b) := by
    cases b
    · exact hB.isOpen_compl
    · exact hG
  have hVcover (x : M) : ∃ b, x ∈ V b := by
    by_cases hx : x ∈ B
    · exact ⟨true, hlocal ⟨x, hx⟩⟩
    · exact ⟨false, hx⟩
  let e (y : N) := extChartAtPartialDiffeomorph (𝓡 2) ∞ y
  let W (i : N × Bool) := h ⁻¹' (e i.1).source ∩ V i.2
  let U (i : N × Bool) := a.target ∩ a.symm ⁻¹' W i
  have hU (i : N × Bool) : IsOpen (((↑) : K.space → Plane) ⁻¹' U i) :=
    (a.toOpenPartialHomeomorph.isOpen_inter_preimage_symm
      (((e i.1).open_source.preimage h.continuous).inter (hV i.2))).preimage continuous_subtypeVal
  have hcover : K.space ⊆ ⋃ i, U i := by
    intro z hz
    obtain ⟨b, hb⟩ := hVcover (a.symm z)
    exact mem_iUnion.mpr ⟨(h (a.symm z), b), hKa hz, mem_extChartAt_source (I := 𝓡 2) _, hb⟩
  obtain ⟨R, hR, hfinite, hstars⟩ :=
    exists_isSubdivision_closedStars_subset_cover K U hU hcover
  choose i hi using fun s : R.faces => hstars s.val s.property
  have hface (s : R.faces) : a.symm '' convexHull ℝ (s.val : Set Plane) ⊆ W (i s) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨v, hv⟩ := R.nonempty_of_mem_faces s.property
    have hz' : z ∈ ⋃ w ∈ s.val, closedStar R w := mem_iUnion₂.mpr
      ⟨v, hv, mem_iUnion₂.mpr ⟨s.val, ⟨s.property, subset_convexHull ℝ _ hv⟩, hz⟩⟩
    exact (hi s hz').2
  refine ⟨R, hR, hfinite, fun s => e (i s).1, ?_, ?_⟩
  · intro s
    exact image_subset_iff.mpr fun _ hx => (hface s hx).1
  · intro s
    have hsub : a.symm '' convexHull ℝ (s.val : Set Plane) ⊆ V (i s).2 :=
      fun _ hx => (hface s hx).2
    cases hb : (i s).2 <;> rw [hb] at hsub
    · exact Or.inr (disjoint_left.mpr fun _ hx => hsub hx)
    · exact Or.inl fun x => hsub x.property

end Homeomorph
