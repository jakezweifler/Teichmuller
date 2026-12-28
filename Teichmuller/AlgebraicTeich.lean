module

public import Teichmuller.Continuation

/-!
# Marked algebraic curves

Take C to be the set of algebraic isomorphism classes over the complex numbers
and an to give an analytic representative for each class. Keep the algebraic
class together with the homotopy class of a marking, recorded by its pulled
back conformal structure. This makes forgetting the marking a projection.
The topology, when C has one, is the subspace topology from the product.

Neither direction of GAGA is needed for the forgetful surjection.
-/

@[expose] public noncomputable section
open scoped Manifold
namespace Teichmuller
universe u
variable {g n : ℕ} {C : Type u} (R : Reference g) (an : C → LabelledCurve g n)

/-- A marked analytic representative of an algebraic class, with ordered labels. -/
abbrev AlgebraicTeich := {p : R.Marked n × C // Carries R an p.1 p.2}

namespace AlgebraicTeich

variable {R an}

/-- Forget the marking while retaining the algebraic class. -/
def forget (x : AlgebraicTeich R an) : C := x.val.2

/-- Remember only the marked conformal structure. -/
def toMetric (x : AlgebraicTeich R an) : R.Marked n := x.val.1

/-- Pull back the chosen metric and all the marked points in one step. -/
def ofMarking (R : Reference g) (an : C → LabelledCurve g n) (c : C)
    {f : SurfaceEquiv R.carrier (an c).space} (hf : Positive f) : AlgebraicTeich R an :=
  ⟨(R.mark n (pullPresentation f (an c).data), c), _, f, rfl, matches_pullPresentation hf _⟩

@[simp] theorem forget_ofMarking (c : C) {f : SurfaceEquiv R.carrier (an c).space}
    (hf : Positive f) : forget (ofMarking R an c hf) = c := rfl

/-- This statement uses only markings of the curves in C. -/
theorem forget_surjective (hm : ∀ c, ∃ f : SurfaceEquiv R.carrier (an c).space, Positive f) :
    Function.Surjective (forget : AlgebraicTeich R an → C) := by
  intro c
  obtain ⟨_, hf⟩ := hm c
  exact ⟨ofMarking R an c hf, rfl⟩

/-- Every point of the graph comes from a genuine smooth marking. -/
theorem exists_marking (x : AlgebraicTeich R an) :
    ∃ (f : SurfaceEquiv R.carrier (an (forget x)).space) (hf : Positive f),
      ofMarking R an (forget x) hf = x := by
  rcases x with ⟨⟨t, c⟩, p, f, ht, h⟩
  change R.mark n p = t at ht
  subst t
  refine ⟨f, h.positive, Subtype.ext (Prod.ext ?_ rfl)⟩
  have hm := (matches_pullPresentation h.positive (an c).data).trans h.symm
  rw [Diffeomorph.self_trans_symm] at hm
  exact Quotient.sound (s := R.relation n true) ⟨_, hm, fun _ => TrivialMarking.refl _⟩

/-- Equality of the pulled-back marked points means that a label-preserving
biholomorphism identifies the two markings up to homotopy. -/
theorem toMetric_eq_iff {c d : C}
    {f : SurfaceEquiv R.carrier (an c).space} {k : SurfaceEquiv R.carrier (an d).space}
    (hf : Positive f) (hk : Positive k) :
    toMetric (ofMarking R an c hf) = toMetric (ofMarking R an d hk) ↔
      ∃ e : SurfaceEquiv (an c).space (an d).space,
        MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e ∧ MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm ∧
        (∀ i, e ((an c).labels.val i) = (an d).labels.val i) ∧
        TrivialMarking ((f.trans e).trans k.symm) := by
  have a := matches_pullPresentation hf (an c).data
  have b := matches_pullPresentation hk (an d).data
  constructor
  · intro he
    obtain ⟨l, hl, ht⟩ := Quotient.exact (s := R.relation n true) he
    have m := (a.symm.trans hl).trans b
    have hhol := m.scales.biholomorphic m.positive (an c).surface.hermitian (an d).surface.hermitian
    refine ⟨_, hhol.1, hhol.2, m.labels, ?_⟩
    have eq : (f.trans ((f.symm.trans l).trans k)).trans k.symm = l := by
      ext x
      simp
    rw [eq]
    exact ht rfl
  · rintro ⟨e, he, _, labels, ht⟩
    have m : Matches e (an c).data (an d).data :=
      ⟨positive_of_holomorphic he,
        scales_of_holomorphic he (an c).surface.hermitian (an d).surface.hermitian, labels⟩
    exact Quotient.sound (s := R.relation n true) ⟨_, (a.trans m).trans b.symm, fun _ => ht⟩

theorem toMetric_injective (reflect : ∀ c d, (an c).Bihol (an d) → c = d) :
    Function.Injective (toMetric : AlgebraicTeich R an → R.Marked n) := by
  intro x y he
  have hx : Carries R an (toMetric y) (forget x) := he ▸
    (show Carries R an (toMetric x) (forget x) from x.property)
  exact Subtype.ext (Prod.ext he (reflect _ _ (hx.bihol y.property)))

/-- Essential surjectivity and isothermal coordinates are sufficient to
identify the graph with the entire marked metric quotient as a set. -/
def equivMetric (A : Algebraization g n C) (hi : Isothermal R) :
    AlgebraicTeich R A.analytify ≃ R.Marked n :=
  Equiv.ofBijective toMetric ⟨toMetric_injective A.reflect, by
    intro t
    obtain ⟨⟨s, c, hc⟩, h⟩ := Realized.covers A hi t
    exact ⟨⟨(s,c), hc⟩, h⟩⟩

variable [TopologicalSpace C]

theorem continuous_forget : Continuous (forget : AlgebraicTeich R an → C) :=
  continuous_snd.comp continuous_subtypeVal

theorem continuous_toMetric : Continuous (toMetric : AlgebraicTeich R an → R.Marked n) :=
  continuous_fst.comp continuous_subtypeVal

/-- A path of presentations that admits continuation lifts to a path of
marked algebraic curves, including its given endpoints. -/
theorem joined_of_continuation (reflect : ∀ c d, (an c).Bihol (an d) → c = d)
    {p q : R.Data n} {γ : Path p q} (h : Continuation R an id γ)
    {x y : AlgebraicTeich R an} (hx : R.mark n p = toMetric x) (hy : R.mark n q = toMetric y) :
    Joined x y := by
  have h₀ : Carries R an (R.mark n (γ 0)) (forget x) := by
    rw [γ.source, hx]
    exact x.property
  obtain ⟨f, hc, hf⟩ := h.lift reflect ⟨_, h₀⟩
  let F : unitInterval → AlgebraicTeich R an := fun t => ⟨(R.mark n (γ t), f t), hf t⟩
  have hF : Continuous F :=
    (((R.mark_continuous n).comp γ.continuous).prodMk (show Continuous f from hc)).subtype_mk _
  refine ⟨⟨⟨F, hF⟩, toMetric_injective reflect ?_, toMetric_injective reflect ?_⟩⟩
  · change R.mark n (γ 0) = toMetric x
    rw [γ.source, hx]
  · change R.mark n (γ 1) = toMetric y
    rw [γ.target, hy]

/-- It suffices to control one path of presentations between each pair
of marked algebraic endpoints. This works with any topology on C. -/
theorem pathConnected [Nonempty C]
    (hm : ∀ c, ∃ f : SurfaceEquiv R.carrier (an c).space, Positive f)
    (reflect : ∀ c d, (an c).Bihol (an d) → c = d)
    (lift : ∀ p q : R.Data n, (∃ c, Carries R an (R.mark n p) c) →
      (∃ d, Carries R an (R.mark n q) d) → ∃ γ : Path p q, Continuation R an id γ) :
    PathConnectedSpace (AlgebraicTeich R an) := by
  obtain ⟨c⟩ := ‹Nonempty C›
  obtain ⟨x, _⟩ := forget_surjective hm c
  refine ⟨⟨x⟩, fun a b => ?_⟩
  obtain ⟨p, f, hp, hf⟩ := a.property
  obtain ⟨q, k, hq, hk⟩ := b.property
  obtain ⟨γ, h⟩ := lift p q ⟨a.val.2, p, f, rfl, hf⟩ ⟨b.val.2, q, k, rfl, hk⟩
  exact joined_of_continuation reflect h hp hq

end AlgebraicTeich
end Teichmuller
end
