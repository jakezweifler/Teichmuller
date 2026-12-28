module

public import Teichmuller.Metrics
public import Mathlib.Geometry.Manifold.WhitneyEmbedding
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A smooth metric from a Euclidean immersion

For a smooth immersion `e`, send a tangent vector `v` to `‖de v‖²`.
The total tangent map gives smoothness, and injectivity of each differential
gives strict positivity. The compact Whitney embedding theorem supplies `e`.
-/

@[expose] public noncomputable section

open scoped Manifold ContDiff

namespace Teichmuller

local notation "J" => 𝓘(ℝ, ℂ)

variable (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold J ∞ S]

/-- Pull back the Euclidean metric along a smooth immersion. -/
theorem metrics_nonempty_of_immersion {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : S → E) (he : ContMDiff J 𝓘(ℝ, E) ∞ e)
    (hi : ∀ x : S, Function.Injective (mfderiv J 𝓘(ℝ, E) e x)) :
    (metrics S).Nonempty := by
  let d : TangentBundle J S → E := fun p ↦ mfderiv J 𝓘(ℝ, E) e p.1 p.2
  have hd : ContMDiff ((J).prod J) 𝓘(ℝ, E) ∞ d :=
    (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp
      (he.contMDiff_tangentMap (by simp))
  have hq : ContMDiff ((J).prod J) 𝓘(ℝ, ℝ) ∞ (fun p ↦ ‖d p‖ ^ 2) :=
    (contDiff_norm_sq ℝ (E := E)).contMDiff.comp hd
  refine ⟨⟨_, hq.continuous⟩, hq, ?_, ?_⟩
  · intro x
    let L : TangentSpace J x →ₗ[ℝ] E := (mfderiv J 𝓘(ℝ, E) e x).toLinearMap
    refine ⟨(innerₗ E).compl₁₂ L L, fun v ↦ ?_⟩
    exact (real_inner_self_eq_norm_sq (L v)).symm
  · intro x v hv
    have hne : d ⟨x, v⟩ ≠ 0 := fun h ↦
      hv (hi x (h.trans (map_zero (mfderiv J 𝓘(ℝ, E) e x)).symm))
    exact pow_pos (norm_pos_iff.mpr hne) 2

/-- Every compact Hausdorff smooth surface admits a smooth metric. -/
theorem metrics_nonempty [T2Space S] [CompactSpace S] : (metrics S).Nonempty := by
  obtain ⟨_, e, he, _, hi⟩ := exists_embedding_euclidean_of_compact (I := J) (M := S)
  exact metrics_nonempty_of_immersion S e he hi

/-- The space of smooth metrics on a compact smooth surface is contractible. -/
theorem compact_metrics_contractible [T2Space S] [CompactSpace S] :
    ContractibleSpace (SmoothMetric S) :=
  metrics_contractible S (metrics_nonempty S)

/-- In particular, any two smooth metrics can be joined by a path. -/
theorem compact_metrics_pathConnected [T2Space S] [CompactSpace S] :
    PathConnectedSpace (SmoothMetric S) :=
  metrics_pathConnected S (metrics_nonempty S)

end Teichmuller
end
