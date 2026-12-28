module

public import Teichmuller.Analytic

/-!
# Forgetting a marking before solving the isothermal coordinate problem

There is a second useful order of proof. Start with the part of the marked
metric quotient that is realized by curves. Forgetting the marking on this
subspace only needs reflection of isomorphisms. Its surjectivity uses oriented
markings. The isothermal coordinate theorem and essential surjectivity of
analytification enter only in identifying the subspace with the whole space.
-/

@[expose] public noncomputable section
namespace Teichmuller
universe u
variable {g n : ℕ} {C : Type u} (R : Reference g) (an : C → LabelledCurve g n)

/-- A class t carries c when some metric representative of t is conformal
to the analytic surface of c, with the required labels. -/
def Carries (t : R.Marked n) (c : C) : Prop :=
  ∃ (p : R.Data n) (f : SurfaceEquiv R.carrier (an c).space),
    R.mark n p = t ∧ Matches f p (an c).data

/-- The subspace represented by actual marked curves. -/
abbrev Realized := {t : R.Marked n // ∃ c, Carries R an t c}

/-- Pulling back the metric gives a canonical marked point for any chosen marking. -/
def markCurve (c : C) {f : SurfaceEquiv R.carrier (an c).space} (hf : Positive f) :
    Realized R an :=
  ⟨R.mark n (pullPresentation f (an c).data), c, _, f, rfl, matches_pullPresentation hf _⟩

variable {R an}

theorem Carries.bihol {t : R.Marked n} {c d : C}
    (hc : Carries R an t c) (hd : Carries R an t d) : (an c).Bihol (an d) := by
  obtain ⟨p, f, rfl, hf⟩ := hc
  obtain ⟨q, k, he, hk⟩ := hd
  obtain ⟨e, heq, _⟩ := (Quotient.exact (s := R.relation n true) he)
  exact LabelledCurve.bihol_of_matches ((hf.symm.trans heq.symm).trans hk)

namespace Realized

/-- Only reflection of isomorphisms is needed to make this choice unique. -/
def forget (t : Realized R an) : C := t.property.choose

theorem forget_spec (t : Realized R an) : Carries R an t.val t.forget := t.property.choose_spec

theorem forget_eq (reflect : ∀ c d, (an c).Bihol (an d) → c = d)
    (t : Realized R an) (c : C) (h : Carries R an t.val c) : t.forget = c :=
  reflect _ _ (t.forget_spec.bihol h)

/-- This surjectivity theorem does not assume existence of isothermal coordinates
or algebraization of arbitrary compact Riemann surfaces. -/
theorem forget_surjective (reflect : ∀ c d, (an c).Bihol (an d) → c = d)
    (hm : ∀ c, ∃ f : SurfaceEquiv R.carrier (an c).space, Positive f) :
    Function.Surjective (forget : Realized R an → C) := by
  intro c
  obtain ⟨f, hf⟩ := hm c
  exact ⟨markCurve R an c hf, forget_eq reflect _ c ⟨_, f, rfl, matches_pullPresentation hf _⟩⟩

theorem covers (A : Algebraization g n C) (hi : Isothermal R) :
    Function.Surjective (Subtype.val : Realized R A.analytify → R.Marked n) := by
  intro t
  obtain ⟨p, rfl⟩ := R.mark_surjective n t
  obtain ⟨c, f, hf⟩ := A.exists_class hi p
  exact ⟨⟨R.mark n p, c, p, f, rfl, hf⟩, rfl⟩

/-- The identification uses the subspace topology on the realized classes. -/
def homeomorph (A : Algebraization g n C) (hi : Isothermal R) :
    Realized R A.analytify ≃ₜ R.Marked n :=
  Topology.IsEmbedding.subtypeVal.toHomeomorphOfSurjective (covers A hi)

theorem pathConnected (A : Algebraization g 0 C) (hi : Isothermal R) :
    PathConnectedSpace (Realized R A.analytify) := by
  let := R.Tg_pathConnected
  exact (homeomorph A hi).symm.surjective.pathConnectedSpace (homeomorph A hi).symm.continuous

end Realized
end Teichmuller
end
