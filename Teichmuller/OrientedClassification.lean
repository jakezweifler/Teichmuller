module

public import Teichmuller.Reference
public import Teichmuller.Classification
public import Teichmuller.SmoothModel

/-!
# Classification with oriented smooth coordinates

Here ℂ serves as the real model plane. The topological comparison needs
only a closed connected surface with plane charts and the integral genus
criterion. The smooth classification uses real smoothness and the sign of
the chart transitions. The two surfaces need no given holomorphic charts.
-/

public section
open scoped Manifold ContDiff
namespace Teichmuller
open SurfaceModels

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
  [T2Space S] [T2Space T] [CompactSpace S] [CompactSpace T]
  [ConnectedSpace S] [ConnectedSpace T] [ChartedSpace ℂ S] [ChartedSpace ℂ T]
  {g k : ℕ}

variable [IsManifold 𝓘(ℝ, ℂ) ∞ S] [IsManifold 𝓘(ℝ, ℂ) ∞ T]

/-- Correct the sign using the explicit reflection of the model of genus `g`. -/
theorem OrientedCharts.equiv_from_standard (h : OrientedCharts S) (hS : HasGenus S g) :
    ∃ f : SurfaceEquiv (standardReference g).carrier S, Positive f := by
  let R := standardReference g
  have hR := SurfaceSign.oriented_of_complex R.carrier
  obtain ⟨e⟩ := (R.hasGenus.homeomorphic_iff hS).mpr rfl
  obtain ⟨f⟩ := surfaceEquiv_of_homeomorph e
  rcases hR.dichotomy h f with hp | hn
  · exact ⟨f, hp⟩
  obtain ⟨r, x, hr⟩ := standardReference_reflection g
  have hneg := (hR.dichotomy hR r).resolve_left
    (fun hp => (hp x).not_gt (hr.trans_lt neg_one_lt_zero))
  refine ⟨r.trans f, fun y => ?_⟩
  rw [surfaceDifferential_trans, LinearMap.det_comp]
  exact mul_pos_of_neg_of_neg (hn _) (hneg _)

/-- Two compact connected oriented smooth surfaces of genera `g` and `k`
are orientation-preservingly diffeomorphic exactly when `g = k`. -/
theorem oriented_classification (oS : OrientedCharts S) (oT : OrientedCharts T)
    (hS : HasGenus S g) (hT : HasGenus T k) :
    (∃ f : SurfaceEquiv S T, Positive f) ↔ g = k := by
  constructor
  · rintro ⟨f, _⟩
    exact hT.genus_eq_of_rank f.toHomeomorph hS
  · rintro rfl
    obtain ⟨e, he⟩ := oS.equiv_from_standard hS
    obtain ⟨f, hf⟩ := oT.equiv_from_standard hT
    exact ⟨e.symm.trans f, he.symm.trans hf⟩

end Teichmuller
