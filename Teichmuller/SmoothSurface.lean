module

public import Teichmuller.SmoothSurfaceCover
import Teichmuller.SmoothSurfaceSubdivision
import Teichmuller.SmoothSurfaceTriangles
import DifferentialGeometry.Topology.PiecewiseLinear.Triangulation

/-!
# Smoothing homeomorphisms of compact surfaces

A closed neighborhood in one chart is triangulated finely enough that each face has a
target chart and any face meeting the previously smoothed set lies in the smooth locus.
Smoothing over the vertices, edges, then triangles enlarges the set where the map is a
local diffeomorphism. Repeating on finitely many such neighborhoods gives a global
diffeomorphism.
-/

public section

open Set Topology
open scoped ContDiff Manifold
open DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [ChartedSpace Plane M] [ChartedSpace Plane N]
  [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) ∞ N]

/-- Extend smoothness over a polyhedron in one chart, while retaining smoothness on
a previously treated closed set. -/
private theorem Homeomorph.exists_smooth_on_chart_polyhedron
    (h : M ≃ₜ N) (a : PartialDiffeomorph (𝓡 2) (𝓡 2) M Plane ∞)
    {P : Set Plane} (hP : IsPolyhedron P) (hPa : P ⊆ a.target)
    {B : Set M} (hB : IsClosed B) (hlocal : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ h B) :
    ∃ g : M ≃ₜ N, IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ g (B ∪ a.symm '' P) := by
  obtain ⟨K, hfinite, hspace⟩ := hP.exists_simplicialComplex
  let _ : Finite K.faces := hfinite.to_subtype
  obtain ⟨R, hR, hfin, b, hb, hfine⟩ :=
    h.exists_subdivision_for_smoothing a K (hspace.symm ▸ hPa) hB hlocal
  let _ : Finite R.faces := hfin.to_subtype
  have hRP := hR.space_eq.trans hspace
  rw [← hRP]
  exact h.exists_smooth_on_triangulation a R (hRP.symm ▸ hPa) b hb hB hlocal hfine

namespace Teichmuller

/-- Homeomorphic compact smooth surfaces are diffeomorphic. -/
theorem exists_diffeomorph_of_homeomorph [CompactSpace M] (h : M ≃ₜ N) :
    Nonempty (M ≃ₘ⟮𝓡 2, 𝓡 2⟯ N) := by
  apply exists_diffeomorph_of_local_smoothing (𝓡 2) (𝓡 2) h
  intro x
  let a := extChartAtPartialDiffeomorph (𝓡 2) ∞ x
  have hx : x ∈ a.source := mem_extChartAt_source (I := 𝓡 2) x
  obtain ⟨P, hP, hPa, hPx⟩ :=
    exists_isHPolytope_subset_mem_nhds (a.open_target.mem_nhds (a.map_source hx))
  refine ⟨a.symm '' P, ?_, ?_, fun g _ hB hlocal =>
    g.exists_smooth_on_chart_polyhedron a hP.isPolyhedron hPa hB hlocal⟩
  · exact (hP.isCompact.image_of_continuousOn
      (a.symm.toOpenPartialHomeomorph.continuousOn.mono hPa)).isClosed
  · have hopen : IsOpen (a.symm '' interior P) :=
      a.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_interior
        (interior_subset.trans hPa)
    have hmem : x ∈ a.symm '' interior P :=
      ⟨a x, mem_interior_iff_mem_nhds.mpr hPx, a.left_inv hx⟩
    exact Filter.mem_of_superset (hopen.mem_nhds hmem) (image_mono interior_subset)

end Teichmuller
