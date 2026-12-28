module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Finite induction for smoothing a homeomorphism

For a compact source, it suffices to enlarge the set of local diffeomorphism points by
one closed neighborhood at a time. Its choice must be independent of the homeomorphism,
since the homeomorphism changes during the induction.
-/

public section

open Set Filter Topology
open scoped ContDiff Manifold

namespace Teichmuller

/-- A homeomorphism between compact smooth manifolds can be replaced by a diffeomorphism
if one can extend smoothness over fixed closed neighborhoods. -/
theorem exists_diffeomorph_of_local_smoothing
    {E F H G M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace G N] [CompactSpace M]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
    (h : M ≃ₜ N)
    (hstep : ∀ x : M, ∃ W : Set M, IsClosed W ∧ W ∈ 𝓝 x ∧
      ∀ (g : M ≃ₜ N) (B : Set M), IsClosed B → IsLocalDiffeomorphOn I J ∞ g B →
        ∃ f : M ≃ₜ N, IsLocalDiffeomorphOn I J ∞ f (B ∪ W)) :
    Nonempty (M ≃ₘ⟮I, J⟯ N) := by
  classical
  choose W hW hWmem hnext using hstep
  have smooth (s : Finset M) : ∃ g : M ≃ₜ N, IsLocalDiffeomorphOn I J ∞ g (⋃ x ∈ s, W x) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨h, fun x => ?_⟩
      have hx := x.property
      simp at hx
    | @insert y s _ ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨f, hf⟩ := hnext y g _ (isClosed_biUnion_finset fun z _ => hW z) hg
      refine ⟨f, fun x => hf ⟨x, ?_⟩⟩
      obtain ⟨z, hz, hx⟩ := mem_iUnion₂.mp x.property
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Or.inr hx
      · exact Or.inl (mem_iUnion₂.mpr ⟨z, hz, hx⟩)
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover W (fun x _ => hWmem x)
  obtain ⟨g, hg⟩ := smooth s
  have hdiff : IsLocalDiffeomorph I J ∞ g := fun x => hg ⟨x, hs (mem_univ x)⟩
  exact ⟨hdiff.diffeomorphOfBijective g.bijective⟩

end Teichmuller
