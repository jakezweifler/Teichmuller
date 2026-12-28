module

public import Teichmuller.Riemann
public import Teichmuller.Segments
public import Teichmuller.AffineCharts

/-!
# Classifying maps to complex isomorphism classes

Here C denotes the set of isomorphism classes of algebraic curves, not the
space of Zariski points. The assumptions are separated so that classifying a
metric, proving independence of choices, and hitting every class use different
geometric results. No connectedness or surjectivity of the classifying map
is an input.
-/

@[expose] public noncomputable section
namespace Teichmuller
universe u v
variable {g n : ℕ} {C : Type u}

/-- Analytification on complex isomorphism classes, together with the two
directions of the comparison for compact curves. -/
structure Algebraization (g n : ℕ) (C : Type u) where
  analytify : C → LabelledCurve g n
  algebraize : ∀ X : LabelledCurve g n, ∃ (c : C) (f : SurfaceEquiv X.space (analytify c).space),
    Matches f X.data (analytify c).data
  reflect : ∀ c d, (analytify c).Bihol (analytify d) → c = d

namespace Algebraization
variable (A : Algebraization g n C) {R : Reference g}

/-- Geometric specification of a complex class represented by a metric. -/
def Represents (p : R.Data n) (c : C) : Prop :=
  ∃ f : SurfaceEquiv R.carrier (A.analytify c).space, Matches f p (A.analytify c).data

theorem exists_class (hi : Isothermal R) (p : R.Data n) :
    ∃ c, A.Represents p c := by
  obtain ⟨X, f, hf⟩ := hi.labelled p
  obtain ⟨c, k, hk⟩ := A.algebraize X
  exact ⟨c, f.trans k, hf.trans hk⟩

theorem unique_class {p : R.Data n} {c d : C} (hc : A.Represents p c)
    (hd : A.Represents p d) : c = d := by
  obtain ⟨f, hf⟩ := hc
  obtain ⟨k, hk⟩ := hd
  exact A.reflect c d (LabelledCurve.bihol_of_matches (hf.symm.trans hk))

/-- Isothermal coordinates and algebraization define the value at each metric. -/
def classify (hi : Isothermal R) (p : R.Data n) : C :=
  (A.exists_class hi p).choose

theorem classify_spec (hi : Isothermal R) (p : R.Data n) :
    A.Represents p (A.classify hi p) := (A.exists_class hi p).choose_spec

theorem classify_eq_iff (hi : Isothermal R) (p : R.Data n) (c : C) :
    A.classify hi p = c ↔ A.Represents p c :=
  ⟨fun h => h ▸ A.classify_spec hi p, A.unique_class (A.classify_spec hi p)⟩

/-- Given a complex curve, pull its Hermitian metric and its ordered labels
back along a single smooth oriented marking. This constructs the preimage. -/
theorem classify_surjective (hi : Isothermal R) (hm : HasMarkings R) :
    Function.Surjective (A.classify hi) := by
  intro c
  obtain ⟨f, hf⟩ := hm (A.analytify c).surface
  refine ⟨pullPresentation f (A.analytify c).data, (A.classify_eq_iff hi _ c).mpr ?_⟩
  exact ⟨f, matches_pullPresentation hf _⟩

theorem classify_eq_classify_iff (hi : Isothermal R) (p q : R.Data n) :
    A.classify hi p = A.classify hi q ↔ ∃ f : SurfaceDiff R.carrier, Matches f p q := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := (A.classify_eq_iff hi p _).mp h
    obtain ⟨k, hk⟩ := A.classify_spec hi q
    exact ⟨f.trans k.symm, hf.trans hk.symm⟩
  · rintro ⟨f, hf⟩
    obtain ⟨k, hk⟩ := A.classify_spec hi q
    exact (A.classify_eq_iff hi p _).mpr ⟨f.trans k, hf.trans hk⟩

/-- Descend to the quotient by all direct conformal maps. -/
def toClasses (hi : Isothermal R) : R.ConformalModuli n → C :=
  Quotient.lift (A.classify hi) (by
    rintro p q ⟨f, hf, _⟩
    exact (A.classify_eq_classify_iff hi p q).mpr ⟨f, hf⟩)

theorem toClasses_injective (hi : Isothermal R) : Function.Injective (A.toClasses hi) := by
  intro x y
  obtain ⟨p, rfl⟩ := R.unmark_surjective n x
  obtain ⟨q, rfl⟩ := R.unmark_surjective n y
  intro h
  obtain ⟨f, hf⟩ := (A.classify_eq_classify_iff hi p q).mp h
  exact Quotient.sound (s := R.relation n false) ⟨f, hf, by simp⟩

theorem toClasses_surjective (hi : Isothermal R) (hm : HasMarkings R) :
    Function.Surjective (A.toClasses hi) := by
  intro c
  obtain ⟨p, hp⟩ := A.classify_surjective hi hm c
  exact ⟨R.unmark n p, hp⟩

/-- An equivalence of sets. It makes no topology comparison. -/
def equiv (hi : Isothermal R) (hm : HasMarkings R) : R.ConformalModuli n ≃ C :=
  Equiv.ofBijective (A.toClasses hi) ⟨A.toClasses_injective hi, A.toClasses_surjective hi hm⟩

def forget (hi : Isothermal R) : R.Marked n → C :=
  A.toClasses hi ∘ R.forget n

@[simp] theorem forget_mark (hi : Isothermal R) (p : R.Data n) :
    A.forget hi (R.mark n p) = A.classify hi p := rfl

theorem forget_surjective (hi : Isothermal R) (hm : HasMarkings R) :
    Function.Surjective (A.forget hi) :=
  (A.toClasses_surjective hi hm).comp (R.forget_surjective n)

/-- In particular this is a surjection from Teichmüller space in the unpointed case. -/
theorem Tg_surjects (A₀ : Algebraization g 0 C) (hi : Isothermal R) (hm : HasMarkings R) :
    Function.Surjective (A₀.forget hi : R.Tg → C) := A₀.forget_surjective hi hm

variable {Y : Type v} [TopologicalSpace Y]

theorem continuous_forget (hi : Isothermal R) (j : C → Y)
    (hc : Continuous (j ∘ A.classify hi)) : Continuous (j ∘ A.forget hi) := by
  have h : Continuous (j ∘ A.toClasses hi) :=
    continuous_coinduced_dom.mpr hc
  exact h.comp (R.forget_continuous n)

/-- The actual target can carry any existing topology for which the family is continuous. -/
theorem connected_of_continuous [TopologicalSpace C] (hi : Isothermal R)
    (hm : HasMarkings R) (hc : Continuous (A.classify hi)) : ConnectedSpace C := by
  let := R.marked_connected n
  exact (A.forget_surjective hi hm).connectedSpace (A.continuous_forget hi id hc)

end Algebraization
end Teichmuller
end
