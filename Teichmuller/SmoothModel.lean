module

public import Teichmuller.SurfaceComparison
public import Teichmuller.SmoothSurface
import DifferentialGeometry.Topology.Manifold.ModelChange.StandardModel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Change of model in the smooth classification theorem

The local replacement argument uses the Euclidean plane. Change coordinates
linearly on both surfaces and transport the resulting diffeomorphism back
to the charts with values in ℂ.
-/

public section
open scoped ContDiff Manifold
open DifferentialGeometry.Topology.Manifold.ModelChange
namespace Teichmuller
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Homeomorphic closed smooth surfaces with complex-valued charts are diffeomorphic. -/
theorem surfaceEquiv_of_homeomorph {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    [ChartedSpace ℂ S] [ChartedSpace ℂ T] [T2Space S] [T2Space T] [CompactSpace S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] [IsManifold 𝓘(ℝ, ℂ) ∞ T] (f : S ≃ₜ T) :
    Nonempty (SurfaceEquiv S T) := by
  let : CompactSpace T := f.compactSpace
  let e : ℂ ≃L[ℝ] Plane := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let a := standardModelCopy (I := 𝓘(ℝ, ℂ)) (M := S) e
  let b := standardModelCopy (I := 𝓘(ℝ, ℂ)) (M := T) e
  let : CompactSpace a.Q := a.compactSpace
  let h := a.equiv.toHomeomorph.symm.trans (f.trans b.equiv.toHomeomorph)
  obtain ⟨D⟩ := exists_diffeomorph_of_homeomorph h
  exact ⟨a.equiv.trans (D.trans b.equiv.symm)⟩

end Teichmuller
end
