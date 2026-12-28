module

public import Teichmuller.ClassificationModels
import ClassificationOfSurfaces.EvalStatement

/-!
# Topological classification by genus

Every compact connected Riemann surface is homeomorphic to the standard
closed orientable surface determined by its abelianized fundamental group.
-/

public section

namespace Teichmuller

open SurfaceModels LeanEval.Topology.ClassificationOfSurfaces

theorem SurfaceModels.polygonClassification : Classification OrientableRel NonOrientableRel :=
  classification_of_surfaces

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
  [T2Space S] [T2Space T] [CompactSpace S] [CompactSpace T]
  [ConnectedSpace S] [ConnectedSpace T] [ChartedSpace ℂ S] [ChartedSpace ℂ T]
  {g k : ℕ}

/-- The integral genus criterion completely determines the homeomorphism type. -/
theorem HasGenus.homeomorphic_iff (hS : HasGenus S g) (hT : HasGenus T k) :
    Nonempty (S ≃ₜ T) ↔ g = k := by
  constructor
  · rintro ⟨e⟩
    exact hT.genus_eq_of_rank e hS
  · rintro rfl
    obtain ⟨e⟩ := polygonClassification.orientable_of_genus hS
    obtain ⟨f⟩ := polygonClassification.orientable_of_genus hT
    exact ⟨e.symm.trans f⟩

/-- The canonical polygon topology for a reference of genus `g`. -/
theorem Reference.homeomorphic_polygon {g : ℕ} (R : Reference g) :
    Nonempty (orient OrientableRel g ≃ₜ R.carrier) :=
  polygonClassification.orientable R

/-- The underlying surfaces of any two references of a common genus are homeomorphic. -/
theorem Reference.homeomorphic {g : ℕ} (R Q : Reference g) :
    Nonempty (R.carrier ≃ₜ Q.carrier) :=
  polygonClassification.homeomorphic R Q

/-- Genus completely classifies the underlying closed surfaces. -/
theorem Reference.homeomorphic_iff_genus_eq {g k : ℕ} (R : Reference g) (Q : Reference k) :
    Nonempty (R.carrier ≃ₜ Q.carrier) ↔ g = k :=
  R.hasGenus.homeomorphic_iff Q.hasGenus

end Teichmuller
