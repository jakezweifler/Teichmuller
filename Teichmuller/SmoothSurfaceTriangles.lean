/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in Vendor/DifferentialGeometry/LICENSE.
Authors: DifferentialGeometry contributors

Adapted for Teichmuller from DifferentialGeometry.Topology.Manifold.SurfaceTriangleReplacement
and SurfaceTriangulationSmoothing. Changes allow arbitrary finite triangulations and preserve
smoothness on a prescribed closed set. See Vendor/DifferentialGeometry/README.md for provenance.
-/
module

public import Teichmuller.SmoothSurfaceSkeleton
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplexBoundary
public import DifferentialGeometry.Topology.Planar.TriangleSmoothCore
public import DifferentialGeometry.Topology.PlanarJordan.FiniteDiskReplacement

/-!
# Smoothing over a finite triangulation

Once a homeomorphism is smooth near the edges, the remaining nonsmooth
locus in each closed triangle lies in a compact subset of its interior.
Enclose these subsets by smooth Jordan disks, then replace the map on the
disks while preserving its smooth locus.
-/

public section

open Set
open scoped ContDiff Manifold

namespace Homeomorph

open Schoenflies (Plane)
open DifferentialGeometry.Topology.PlanarJordan

variable {E F H G M N ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [ChartedSpace H M] [ChartedSpace G N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}

/-- Smooth the interiors of triangles whose boundaries are already smooth.
The homeomorphism may still be nonsmooth outside the triangles. -/
theorem exists_smooth_triangle_interiors [Finite ι]
    (h : M ≃ₜ N) (a : PartialDiffeomorph I 𝓘(ℝ, Plane) M Plane ∞)
    (b : ι → PartialDiffeomorph J 𝓘(ℝ, Plane) N Plane ∞)
    (t : ι → AffineBasis (Fin 3) ℝ Plane)
    (hta : ∀ i, convexHull ℝ (range (t i)) ⊆ a.target)
    (htb : ∀ i, h '' (a.symm '' convexHull ℝ (range (t i))) ⊆ (b i).source)
    (hdisjoint : Pairwise fun i j => Disjoint
      (interior (convexHull ℝ (range (t i)))) (interior (convexHull ℝ (range (t j)))))
    {U : Set M} (hU : IsOpen U) (hlocal : IsLocalDiffeomorphOn I J ∞ h U)
    (hboundary : ∀ i, a.symm '' frontier (convexHull ℝ (range (t i))) ⊆ U) :
    ∃ g : M ≃ₜ N,
      (∀ x, IsLocalDiffeomorphAt I J ∞ h x → IsLocalDiffeomorphAt I J ∞ g x) ∧
      ∀ i, IsLocalDiffeomorphOn I J ∞ g (a.symm '' convexHull ℝ (range (t i))) := by
  classical
  let C (i : ι) := convexHull ℝ (range (t i))
  have hC (i : ι) : IsCompact (C i) := (finite_range (t i)).isCompact_convexHull ℝ
  let W := a.target ∩ a.symm ⁻¹' U
  have hW : IsOpen W := a.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hU
  have hCW (i : ι) : frontier (C i) ⊆ W := fun x hx =>
    ⟨hta i ((hC i).isClosed.frontier_subset hx), hboundary i ⟨x, hx, rfl⟩⟩
  have hcores (i : ι) :=
    DifferentialGeometry.Topology.Planar.exists_smooth_jordan_core_triangle (t i) hW (hCW i)
  choose γ hγ hQsub hrest using hcores
  let Q (i : ι) := closure (Schoenflies.inside (range (γ i)))
  let K (i : ι) := a.symm '' Q i
  have hQt (i : ι) : Q i ⊆ a.target := (hQsub i).trans (interior_subset.trans (hta i))
  have hQ (i : ι) : IsCompact (Q i) :=
    (hC i).of_isClosed_subset isClosed_closure ((hQsub i).trans interior_subset)
  have hK (i : ι) : IsCompact (K i) := (hQ i).image_of_continuousOn
    (a.symm.toOpenPartialHomeomorph.continuousOn.mono (hQt i))
  have hKa (i : ι) : K i ⊆ a.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact a.map_target (hQt i hx)
  have hKC (i : ι) : K i ⊆ a.symm '' C i := image_mono ((hQsub i).trans interior_subset)
  have hKb (i : ι) : h '' K i ⊆ (b i).source := (image_mono (hKC i)).trans (htb i)
  have haright (v : Plane) (hv : v ∈ a.target) : a (a.symm v) = v := a.right_inv hv
  have hcoord (i : ι) : a '' K i = Q i := by
    ext z
    constructor
    · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩
      rw [haright v (hQt i hv)]
      exact hv
    · intro hz
      exact ⟨a.symm z, ⟨z, hz, rfl⟩, haright z (hQt i hz)⟩
  have hdis : Pairwise fun i j => Disjoint (K i) (K j) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨v, hv, hvx⟩ ⟨w, hw, hwx⟩
    have hvw : v = w := a.symm.toOpenPartialHomeomorph.injOn
      (hQt i hv) (hQt j hw) (hvx.trans hwx.symm)
    exact disjoint_left.mp (hdisjoint hij) (hQsub i hv) (hvw.symm ▸ hQsub j hw)
  have hKU (i : ι) : frontier (K i) ⊆ U := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := (hK i).isClosed.frontier_subset hx
    have hopen : IsOpen (a.symm '' Schoenflies.inside (range (γ i))) :=
      a.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (Schoenflies.isOpen_inside (isCompact_range (hγ i).isEmbedding.continuous).isClosed)
        (subset_closure.trans (hQt i))
    have hvout : v ∉ Schoenflies.inside (range (γ i)) := fun hin =>
      hx.2 (interior_maximal (image_mono subset_closure) hopen ⟨v, hin, rfl⟩)
    exact (hrest i ⟨interior_subset (hQsub i hv), hvout⟩).2
  obtain ⟨g, -, -, hpreserve, hdisks⟩ :=
    exists_homeomorph_smoothing_finite_disjoint_disks h
      (fun _ => a) b K hK hdis hKa hKb γ hγ hcoord (fun _ => U)
      (fun _ => hU) hKU (fun _ => hlocal)
  refine ⟨g, hpreserve, fun i x => ?_⟩
  obtain ⟨v, hv, hvx⟩ := x.property
  by_cases hin : v ∈ Schoenflies.inside (range (γ i))
  · exact hdisks i ⟨x, v, subset_closure hin, hvx⟩
  · exact hpreserve x (hlocal ⟨x, hvx ▸ (hrest i ⟨hv, hin⟩).2⟩)

end Homeomorph

namespace Homeomorph

open Schoenflies (Plane)
open DifferentialGeometry.Topology.PiecewiseLinear

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [ChartedSpace Plane M] [ChartedSpace Plane N]
  [IsManifold 𝓘(ℝ, Plane) ∞ M] [IsManifold 𝓘(ℝ, Plane) ∞ N]

/-- Smooth over a finite simplicial complex and retain smoothness on a closed
set. Each face lies in a target chart and every face meeting the closed set
is already smooth. -/
theorem exists_smooth_on_triangulation
    (h : M ≃ₜ N) (a : PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) M Plane ∞)
    (K : Geometry.SimplicialComplex ℝ Plane) [Finite K.faces]
    (hKa : K.space ⊆ a.target)
    (b : K.faces → PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) N Plane ∞)
    (hb : ∀ s : K.faces, h '' (a.symm '' convexHull ℝ (s.val : Set Plane)) ⊆ (b s).source)
    {B : Set M} (hB : IsClosed B) (hlocal : IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ h B)
    (hfine : ∀ s : K.faces,
      IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ h (a.symm '' convexHull ℝ (s.val : Set Plane)) ∨
        Disjoint (a.symm '' convexHull ℝ (s.val : Set Plane)) B) :
    ∃ D : M ≃ₜ N,
      IsLocalDiffeomorphOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ D (B ∪ a.symm '' K.space) := by
  classical
  obtain ⟨g, hgB, hgb, hgskel⟩ :=
    h.exists_smooth_relative_skeleton a K hKa b hb hB hlocal hfine
  let F := {s : K.faces // s.val.card = 3}
  have hcard (i : F) : i.val.val.card = Module.finrank ℝ Plane + 1 := by
    rw [i.property, finrank_euclideanSpace_fin]
  have hbases (i : F) : ∃ t : AffineBasis (Fin 3) ℝ Plane, range t = (i.val.val : Set Plane) := by
    have htop : affineSpan ℝ (range ((↑) : i.val.val → Plane)) = ⊤ :=
      (K.indep i.val.property).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by simpa only [Fintype.card_coe] using hcard i)
    let t : AffineBasis i.val.val ℝ Plane := ⟨Subtype.val, K.indep i.val.property, htop⟩
    let e : i.val.val ≃ Fin 3 := Fintype.equivFinOfCardEq (by simpa using i.property)
    refine ⟨t.reindex e, ?_⟩
    change range (fun j => ((e.symm j : i.val.val) : Plane)) = (i.val.val : Set Plane)
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact (e.symm j).property
    · intro hx
      exact ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
  choose t ht using hbases
  have hta (i : F) : convexHull ℝ (range (t i)) ⊆ a.target := by
    rw [ht]
    exact (K.convexHull_subset_space i.val.property).trans hKa
  have htb (i : F) : g '' (a.symm '' convexHull ℝ (range (t i))) ⊆ (b i.val).source := by
    rw [ht]
    exact hgb i.val
  have hdis : Pairwise fun i j : F => Disjoint
      (interior (convexHull ℝ (range (t i)))) (interior (convexHull ℝ (range (t j)))) := by
    intro i j hij
    rw [ht, ht, interior_convexHull_eq_openSimplex (K.indep i.val.property) (hcard i),
      interior_convexHull_eq_openSimplex (K.indep j.val.property) (hcard j)]
    exact disjoint_left.mpr fun x hxi hxj => hij (Subtype.ext (Subtype.ext
      (face_eq_of_mem_openSimplex K i.val.property j.val.property hxi hxj)))
  let U := {x | IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g x}
  have hU : IsOpen U := isOpen_setOf_isLocalDiffeomorphAt _ _ _ _
  have hbd (i : F) : a.symm '' frontier (convexHull ℝ (range (t i))) ⊆ U := by
    rw [ht, frontier_convexHull_eq_simplexBoundary (K.indep i.val.property) (hcard i)]
    rintro x ⟨v, hv, rfl⟩
    obtain ⟨s, hs, hvs⟩ := (simplexBoundary i.val.val (K.indep i.val.property)).mem_space_iff.mp hv
    have hsK : s ∈ K.faces := K.down_closed i.val.property hs.1 hs.2.1
    have hlt : s.card < i.val.val.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs.1, hs.2.2⟩)
    have hs2 : s.card ≤ 2 := by rw [i.property] at hlt; omega
    exact hgskel s hsK hs2 ⟨_, v, hvs, rfl⟩
  obtain ⟨D, hpreserve, htriangles⟩ := g.exists_smooth_triangle_interiors a
    (fun i : F => b i.val) t hta htb hdis hU (fun x => x.property) hbd
  refine ⟨D, fun x => ?_⟩
  rcases x.property with hx | ⟨v, hv, hvx⟩
  · exact hpreserve x (hgB ⟨x, hx⟩)
  obtain ⟨s, hs, hvs⟩ := K.mem_space_iff.mp hv
  by_cases hs3 : s.card = 3
  · let i : F := ⟨⟨s, hs⟩, hs3⟩
    refine htriangles i ⟨x, v, ?_, hvx⟩
    rw [ht]
    exact hvs
  · have hle : s.card ≤ 3 := by
      have h := (K.indep hs).card_le_finrank_succ
      rw [Fintype.card_coe] at h
      simpa only [finrank_euclideanSpace_fin] using
        h.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    exact hpreserve x (hgskel s hs (by omega) ⟨x, v, hvs, hvx⟩)

end Homeomorph
