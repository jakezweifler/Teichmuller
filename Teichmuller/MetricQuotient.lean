module

public import Teichmuller.Conformal
public import Teichmuller.Existence
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The metric model of Teichmüller space

Fix an oriented closed smooth surface with an auxiliary complex atlas. Its
genus is recorded by the abelianization of its fundamental group. All metrics
vary, the reference complex atlas merely specifies a smooth structure and
orientation. For zero labels, quotienting by conformal reparametrizations
homotopic to the identity gives the usual marked conformal structures.
With labels we take ordered configurations modulo automorphisms preserving the marking.
The homotopy does not fix punctures.
-/

@[expose] public noncomputable section
open scoped Manifold ContDiff
namespace Teichmuller
local notation "J" => 𝓘(ℝ, ℂ)

/-- A choice of genus-g reference surface. -/
structure Reference (g : ℕ) where
  carrier : Type
  [topology : TopologicalSpace carrier]
  [hausdorff : T2Space carrier]
  [compact : CompactSpace carrier]
  [connected : ConnectedSpace carrier]
  [charts : ChartedSpace ℂ carrier]
  [complex : IsManifold 𝓘(ℂ, ℂ) ∞ carrier]
  [smooth : IsManifold J ∞ carrier]
  genus : ∃ s : carrier, Nonempty
    (Additive (Group.Abelianization (FundamentalGroup carrier s)) ≃+ (Fin (2 * g) → ℤ))

attribute [instance] Reference.topology Reference.hausdorff Reference.compact
  Reference.connected Reference.charts Reference.complex Reference.smooth

namespace Reference
variable {g : ℕ} (R : Reference g) (n : ℕ)

/-- Metrics and an ordered configuration on the fixed surface. -/
abbrev Data := Presentation R.carrier n

/-- In the marked quotient, the conformal change of parameter has trivial
homotopy class. In the unmarked quotient, all direct conformal maps act. -/
def relation (marked : Bool) : Setoid (R.Data n) where
  r x y := ∃ f : SurfaceDiff R.carrier, Matches f x y ∧ (marked = true → TrivialMarking f)
  iseqv := by
    refine ⟨fun x => ⟨_, Matches.refl x, fun _ => TrivialMarking.refl _⟩, ?_, ?_⟩
    · rintro x y ⟨f, hf, h⟩
      exact ⟨f.symm, hf.symm, fun t => (h t).symm⟩
    · rintro x y z ⟨f, hf, h⟩ ⟨k, hk, u⟩
      exact ⟨f.trans k, hf.trans hk, fun t => (h t).trans (u t)⟩

/-- Configurations modulo automorphisms preserving the unpointed marking. -/
abbrev Marked := Quotient (R.relation n true)

/-- The analytic model by oriented conformal structures. -/
abbrev ConformalModuli := Quotient (R.relation n false)

def mark : R.Data n → R.Marked n := Quotient.mk _
def unmark : R.Data n → R.ConformalModuli n := Quotient.mk _

theorem mark_surjective : Function.Surjective (R.mark n) := Quotient.mk_surjective
theorem unmark_surjective : Function.Surjective (R.unmark n) := Quotient.mk_surjective
theorem mark_continuous : Continuous (R.mark n) := continuous_quotient_mk'
theorem unmark_continuous : Continuous (R.unmark n) := continuous_quotient_mk'

/-- Forget the marking but keep the labels. -/
def forget : R.Marked n → R.ConformalModuli n :=
  Quotient.lift (R.unmark n) (by
    rintro x y ⟨f, hf, _⟩
    exact Quotient.sound (s := R.relation n false) ⟨f, hf, by simp⟩)

@[simp] theorem forget_mark (x : R.Data n) : R.forget n (R.mark n x) = R.unmark n x := rfl

theorem forget_surjective : Function.Surjective (R.forget n) := by
  intro y
  obtain ⟨x, rfl⟩ := R.unmark_surjective n y
  exact ⟨R.mark n x, rfl⟩

theorem forget_continuous : Continuous (R.forget n) :=
  continuous_quot_lift _ (R.unmark_continuous n)

theorem data_connected : ConnectedSpace (R.Data n) := by
  let := compact_metrics_pathConnected R.carrier
  let := configuration_connected R.carrier n
  infer_instance

theorem marked_connected : ConnectedSpace (R.Marked n) := by
  let := R.data_connected n
  exact (R.mark_surjective n).connectedSpace (R.mark_continuous n)

theorem moduli_connected : ConnectedSpace (R.ConformalModuli n) := by
  let := R.marked_connected n
  exact (R.forget_surjective n).connectedSpace (R.forget_continuous n)

/-- The empty configuration does not change the metric space. -/
def withNoLabels (q : SmoothMetric R.carrier) : R.Data 0 :=
  (q, ⟨Fin.elim0, Function.injective_of_subsingleton _⟩)

theorem noLabels_surjective : Function.Surjective R.withNoLabels :=
  fun p => ⟨p.1, Prod.ext rfl (Subsingleton.elim _ _)⟩

/-- Teichmüller space of a given oriented genus-g surface. -/
abbrev Tg := R.Marked 0

theorem Tg_pathConnected : PathConnectedSpace R.Tg := by
  let := compact_metrics_pathConnected R.carrier
  have hc : Continuous R.withNoLabels := continuous_id.prodMk continuous_const
  exact ((R.mark_surjective 0).comp R.noLabels_surjective).pathConnectedSpace
    ((R.mark_continuous 0).comp hc)

theorem Tg_connected : ConnectedSpace R.Tg := R.marked_connected 0

theorem Mg_pathConnected : PathConnectedSpace (R.ConformalModuli 0) := by
  let := R.Tg_pathConnected
  exact (R.forget_surjective 0).pathConnectedSpace (R.forget_continuous 0)

end Reference
end Teichmuller
end
