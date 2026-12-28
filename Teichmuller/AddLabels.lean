module

public import Teichmuller.Analytic

/-!
# Reduction of algebraization with labels to the unpointed case

The analytic data of an unpointed curve and a configuration on it suffice.
The equivalence relation here includes automorphisms of the curve. In
particular one cannot replace a fibre of the coarse forgetful map by the
configuration space itself without accounting for stabilizers.
-/

@[expose] public noncomputable section
namespace Teichmuller
universe u v
variable {C : Type u} {D : Type v} {g n : ℕ}

def LabelledCurve.relabel (X : LabelledCurve g 0) (x : Configuration X.space n) :
    LabelledCurve g n := ⟨X.surface, x⟩

def LabelledCurve.erase (X : LabelledCurve g n) : LabelledCurve g 0 :=
  ⟨X.surface, ⟨Fin.elim0, Function.injective_of_subsingleton _⟩⟩

namespace Algebraization

variable (A : Algebraization g 0 C)

/-- Labels can be pushed through the unpointed algebraization. -/
theorem algebraize_with_labels (X : LabelledCurve g n) :
    ∃ (c : C) (x : Configuration (A.analytify c).space n),
      X.Bihol ((A.analytify c).relabel x) := by
  obtain ⟨c, f, hf⟩ := A.algebraize X.erase
  refine ⟨c, ⟨f ∘ X.labels.val, f.toEquiv.injective.comp X.labels.property⟩, ?_⟩
  exact LabelledCurve.bihol_of_matches (f := f) ⟨hf.positive, hf.scales, fun _ => rfl⟩

/-- Only the algebraization of the underlying curve is used. The new input
says that a configuration on each chosen algebraic representative can be
regarded as a pointed algebraic curve. -/
def ofUnpointed (an : D → LabelledCurve g n)
    (labels : ∀ c (x : Configuration (A.analytify c).space n),
      ∃ d, ((A.analytify c).relabel x).Bihol (an d))
    (reflect : ∀ d e, (an d).Bihol (an e) → d = e) : Algebraization g n D :=
  Algebraization.ofGAGA an (by
    intro X
    obtain ⟨c, x, hx⟩ := A.algebraize_with_labels X
    obtain ⟨d, hd⟩ := labels c x
    exact ⟨d, (analyticSetoid g n).iseqv.trans hx hd⟩) reflect

abbrev Tuples (n : ℕ) := Σ c, Configuration (A.analytify c).space n

def tupleCurve (p : A.Tuples n) : LabelledCurve g n := (A.analytify p.1).relabel p.2

/-- Quotient out the automorphisms without choosing a free action. -/
abbrev tupleSetoid (n : ℕ) := Setoid.comap A.tupleCurve (analyticSetoid g n)

abbrev PointedClasses (n : ℕ) := Quotient (A.tupleSetoid n)

def pointedAnalytify (d : A.PointedClasses n) : LabelledCurve g n := A.tupleCurve d.out

/-- The pointed comparison for tuples up to isomorphism has no additional
geometric hypotheses. -/
def withLabels (n : ℕ) : Algebraization g n (A.PointedClasses n) :=
  A.ofUnpointed A.pointedAnalytify (by
    intro c x
    let p : A.Tuples n := ⟨c, x⟩
    let d : A.PointedClasses n := Quotient.mk _ p
    exact ⟨d, Quotient.exact (s := A.tupleSetoid n) (Quotient.out_eq d).symm⟩) (by
    intro d e h
    exact (Quotient.out_eq d).symm.trans
      ((Quotient.sound (s := A.tupleSetoid n) h).trans (Quotient.out_eq e)))

/-- Transport the result to any equivalent model of pointed isomorphism classes. -/
def reindex (P : Algebraization g n C) (e : C ≃ D) : Algebraization g n D where
  analytify d := P.analytify (e.symm d)
  algebraize X := by
    obtain ⟨c, h⟩ := P.algebraize X
    refine ⟨e c, ?_⟩
    let F (c : C) := ∃ f : SurfaceEquiv X.space (P.analytify c).space,
      Matches f X.data (P.analytify c).data
    exact (congrArg F (e.symm_apply_apply c)).mpr h
  reflect d d' h := e.symm.injective (P.reflect _ _ h)

end Algebraization
end Teichmuller
end
