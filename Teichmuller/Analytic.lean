module

public import Teichmuller.Algebraization
public import Teichmuller.Converse

/-!
# Compact Riemann surfaces up to biholomorphism

This model does not use algebraic geometry. A chosen metric is immaterial
in the quotient. The only geometric inputs for the forgetful surjection
are isothermal coordinates and smooth oriented surface classification.
-/

@[expose] public noncomputable section
namespace Teichmuller
universe u
variable {g n : ℕ} {C : Type u}

/-- The comparison can be supplied entirely in the language of biholomorphisms. -/
def Algebraization.ofGAGA (an : C → LabelledCurve g n)
    (essential : ∀ X : LabelledCurve g n, ∃ c, X.Bihol (an c))
    (reflect : ∀ c d, (an c).Bihol (an d) → c = d) : Algebraization g n C where
  analytify := an
  algebraize X := by
    obtain ⟨c, hc⟩ := essential X
    exact ⟨c, LabelledCurve.matches_of_bihol hc⟩
  reflect := reflect

def analyticSetoid (g n : ℕ) : Setoid (LabelledCurve g n) where
  r := LabelledCurve.Bihol
  iseqv := by
    refine ⟨fun X => LabelledCurve.bihol_of_matches (X := X) (Y := X) (Matches.refl _), ?_, ?_⟩
    · intro X Y h
      obtain ⟨f, hf⟩ := LabelledCurve.matches_of_bihol h
      exact LabelledCurve.bihol_of_matches hf.symm
    · intro X Y Z h k
      obtain ⟨f, hf⟩ := LabelledCurve.matches_of_bihol h
      obtain ⟨e, he⟩ := LabelledCurve.matches_of_bihol k
      exact LabelledCurve.bihol_of_matches (hf.trans he)

abbrev AnalyticClasses (g n : ℕ) := Quotient (analyticSetoid g n)

def analyticClass (X : LabelledCurve g n) : AnalyticClasses g n :=
  Quotient.mk (analyticSetoid g n) X

theorem analyticClass_eq_iff (X Y : LabelledCurve g n) :
    analyticClass X = analyticClass Y ↔ X.Bihol Y := Quotient.eq

/-- Use chosen representatives of the genuine biholomorphism classes. -/
def analyticComparison (g n : ℕ) : Algebraization g n (AnalyticClasses g n) :=
  Algebraization.ofGAGA (fun c => c.out) (by
    intro X
    exact ⟨analyticClass X, (analyticClass_eq_iff X _).mp (Quotient.out_eq _).symm⟩) (by
    intro c d h
    exact (Quotient.out_eq c).symm.trans
      (((analyticClass_eq_iff _ _).mpr h).trans (Quotient.out_eq d)))

namespace Reference
variable {R : Reference g}

def toAnalytic (hi : Isothermal R) (n : ℕ) : R.Marked n → AnalyticClasses g n :=
  (analyticComparison g n).forget hi

theorem toAnalytic_surjective (hi : Isothermal R) (hm : HasMarkings R) (n : ℕ) :
    Function.Surjective (toAnalytic hi n) :=
  (analyticComparison g n).forget_surjective hi hm

theorem Tg_to_analytic_surjective (hi : Isothermal R) (hm : HasMarkings R) :
    Function.Surjective (toAnalytic hi 0 : R.Tg → AnalyticClasses g 0) :=
  toAnalytic_surjective hi hm 0

/-- An independently supplied analytic topology can be used as soon as
the map sending metrics and labels to curves is known to be continuous. -/
theorem analytic_connected (hi : Isothermal R) (hm : HasMarkings R) (n : ℕ)
    [TopologicalSpace (AnalyticClasses g n)]
    (hc : Continuous ((analyticComparison g n).classify hi)) :
    ConnectedSpace (AnalyticClasses g n) :=
  (analyticComparison g n).connected_of_continuous hi hm hc

end Reference
end Teichmuller
end
