module

public import Teichmuller.Planar
public import Teichmuller.Analytic
public import Teichmuller.Paths
public import Teichmuller.HermitianMetric

/-!
# The analytic map of the marked metric quotient

The value is characterized using the actual target curve, independently
of the representative chosen for its biholomorphism class. A preimage can
be constructed by pulling back both the metric and the ordered labels.
-/

@[expose] public noncomputable section
namespace Teichmuller
variable {g n : ℕ}

/-- Transport the marking property between arbitrary references of the same genus. -/
theorem HasMarkings.transfer {P : Reference g} (hP : HasMarkings P) (R : Reference g) :
    HasMarkings R := by
  obtain ⟨e, he⟩ := (hasMarkings_iff_reference P).mp hP R
  intro X
  obtain ⟨f, hf⟩ := hP X
  exact ⟨e.symm.trans f, he.symm.trans hf⟩

namespace Reference
variable (R : Reference g)

/-- Integrate the metric, retain the ordered points and forget the marking. -/
def analyticMap (n : ℕ) : R.Marked n → AnalyticClasses g n :=
  toAnalytic R.isothermal n

theorem analyticMap_mark_eq_iff (p : R.Data n) (X : LabelledCurve g n) :
    R.analyticMap n (R.mark n p) = analyticClass X ↔
      ∃ f : SurfaceEquiv R.carrier X.space, Matches f p X.data := by
  let A := analyticComparison g n
  let c := analyticClass X
  have he : (A.analytify c).Bihol X :=
    (analyticClass_eq_iff _ _).mp (Quotient.out_eq c)
  obtain ⟨e, he⟩ := LabelledCurve.matches_of_bihol he
  change A.classify R.isothermal p = c ↔ _
  rw [A.classify_eq_iff]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.trans e, hf.trans he⟩
  · rintro ⟨f, hf⟩
    exact ⟨f.trans e.symm, hf.trans he.symm⟩

theorem analyticMap_pullPresentation (X : LabelledCurve g n)
    {f : SurfaceEquiv R.carrier X.space} (hf : Positive f) :
    R.analyticMap n (R.mark n (pullPresentation f X.data)) = analyticClass X :=
  (R.analyticMap_mark_eq_iff _ X).mpr ⟨f, matches_pullPresentation hf X.data⟩

/-- Two marked points have the same analytic class exactly when their
underlying conformal classes agree. -/
theorem analyticMap_eq_iff (p q : R.Marked n) :
    R.analyticMap n p = R.analyticMap n q ↔ R.forget n p = R.forget n q :=
  (analyticComparison g n).toClasses_injective R.isothermal |>.eq_iff

end Reference
end Teichmuller
end
