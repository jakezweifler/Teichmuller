module

public import Teichmuller.OrientedClassification
public import Teichmuller.Integrated

/-!
# Smooth classification and the analytic quotient in each genus

First construct an oriented marking from the reflected model of each genus.
Composing two such markings then gives oriented markings from any reference.
No points are specified in this step. Given a labelled curve, pull its
ordered configuration back along the resulting diffeomorphism.
-/

@[expose] public noncomputable section
namespace Teichmuller
variable {g k : ℕ}

/-- Compact Riemann surfaces of equal genus are diffeomorphic. -/
theorem smooth_classification (R : Reference g) (X : RiemannSurface g) :
    Nonempty (SurfaceEquiv R.carrier X.ref.carrier) := by
  obtain ⟨e⟩ := R.homeomorphic X.ref
  exact surfaceEquiv_of_homeomorph e

/-- There is a reference in each genus admitting both oriented markings and
integration of every smooth metric. -/
theorem analytic_inputs (g : ℕ) : ∃ R : Reference g, HasMarkings R ∧ Isothermal R := by
  obtain ⟨R, reflection⟩ := reference_exists g
  exact ⟨R, hasMarkings_of_unoriented R (smooth_classification R) reflection, R.isothermal⟩

namespace Reference
variable (R : Reference g)

/-- Oriented markings exist from any reference of the right genus. -/
theorem hasMarkings : HasMarkings R := by
  obtain ⟨P, hP, _⟩ := analytic_inputs g
  exact hP.transfer R

/-- The genus completely classifies the closed surfaces up to orientation-preserving
diffeomorphism. -/
theorem oriented_diffeomorphic_iff_genus_eq (Q : Reference k) :
    (∃ f : SurfaceEquiv R.carrier Q.carrier, Positive f) ↔ g = k := by
  constructor
  · rintro ⟨f, _⟩
    exact R.genus_eq_of_homeomorph Q f.toHomeomorph
  · rintro rfl
    exact (hasMarkings_iff_reference R).mp R.hasMarkings Q

/-- The two unmarked quotients agree as sets for any number of ordered points. -/
def analyticEquiv (n : ℕ) : R.ConformalModuli n ≃ AnalyticClasses g n :=
  (analyticComparison g n).equiv R.isothermal R.hasMarkings

theorem analyticEquiv_forget {n : ℕ} (p : R.Marked n) :
    R.analyticEquiv n (R.forget n p) = R.analyticMap n p := rfl

/-- Every labelled biholomorphism class is represented by a metric and labels on `R`. -/
theorem analyticMap_surjective (n : ℕ) : Function.Surjective (R.analyticMap n) :=
  toAnalytic_surjective R.isothermal R.hasMarkings n

theorem marked_pathConnected_and_surjective (n : ℕ) :
    PathConnectedSpace (R.Marked n) ∧ Function.Surjective (R.analyticMap n) :=
  ⟨R.marked_pathConnected n, R.analyticMap_surjective n⟩

end Reference

/-- A single closed reference works for every number of labels, including zero. -/
theorem marked_pathConnected_and_surjective (g : ℕ) :
    ∃ R : Reference g, ∀ n : ℕ,
      PathConnectedSpace (R.Marked n) ∧ Function.Surjective (R.analyticMap n) :=
  ⟨standardReference g, (standardReference g).marked_pathConnected_and_surjective⟩

end Teichmuller
end
