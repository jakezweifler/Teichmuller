module

public import Teichmuller.MetricQuotient
public import Teichmuller.PullPresentation
public import Teichmuller.Holomorphic
public import Teichmuller.Similarity

/-!
# From the metric quotient to compact Riemann surfaces

We compare using a Hermitian metric in the conformal class of each Riemann
surface. Orientation and conformality imply the Cauchy–Riemann equations.
This implication is proved here, independently of isothermal coordinates.
-/

@[expose] public noncomputable section
open scoped Manifold ContDiff
namespace Teichmuller
local notation "J" => 𝓘(ℝ, ℂ)
local notation "K" => 𝓘(ℂ, ℂ)
variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold J ∞ S]
    [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold J ∞ T]

/-- In complex coordinates a Hermitian metric is a positive multiple of |dz|². -/
def Hermitian (p : SmoothMetric S) : Prop :=
  ∀ x : S, ∃ a : ℝ, 0 < a ∧ ∀ z : ℂ,
    p.val ⟨x, (tangentSpaceCastModel J x).symm z⟩ = a * ‖z‖ ^ 2

theorem Scales.similarity {f : SurfaceEquiv S T} {p : SmoothMetric S} {q : SmoothMetric T}
    (h : Scales f p q) (hp : Hermitian p) (hq : Hermitian q) (x : S) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖surfaceDifferential f x z‖ ^ 2 = r * ‖z‖ ^ 2 := by
  obtain ⟨c, hc, e⟩ := h
  obtain ⟨a, ha, ea⟩ := hp x
  obtain ⟨b, hb, eb⟩ := hq (f x)
  refine ⟨c x * a / b, div_pos (mul_pos (hc x) ha) hb, fun z => ?_⟩
  have he : q.val ⟨f x, (tangentSpaceCastModel J (f x)).symm (surfaceDifferential f x z)⟩ =
      c x * p.val ⟨x, (tangentSpaceCastModel J x).symm z⟩ :=
    e ⟨x, (tangentSpaceCastModel J x).symm z⟩
  rw [ea, eb] at he
  rw [div_mul_eq_mul_div, eq_div_iff hb.ne', mul_comm _ b, he, mul_assoc]

theorem Scales.biholomorphic {f : SurfaceEquiv S T} {p : SmoothMetric S} {q : SmoothMetric T}
    (h : Scales f p q) (hf : Positive f) (hp : Hermitian p) (hq : Hermitian q) :
    MDifferentiable K K f ∧ MDifferentiable K K f.symm :=
  biholomorphic_of_CR f fun x =>
    complex_linear_of_similarity _ (hf x) (h.similarity hp hq x)

/-- A compact Riemann surface with a choice of compatible metric. -/
structure RiemannSurface (g : ℕ) where
  ref : Reference g
  metric : SmoothMetric ref.carrier
  hermitian : Hermitian metric

variable {g n : ℕ}

/-- Distinct ordered points on a compact Riemann surface. -/
structure LabelledCurve (g n : ℕ) where
  surface : RiemannSurface g
  labels : Configuration surface.ref.carrier n

abbrev LabelledCurve.space (X : LabelledCurve g n) := X.surface.ref.carrier

def LabelledCurve.data (X : LabelledCurve g n) : Presentation X.space n :=
  (X.surface.metric, X.labels)

/-- The geometric isomorphism relation to which GAGA will be applied. -/
def LabelledCurve.Bihol (X Y : LabelledCurve g n) : Prop :=
  ∃ f : SurfaceEquiv X.space Y.space, MDifferentiable K K f ∧
    MDifferentiable K K f.symm ∧ ∀ i, f (X.labels.val i) = Y.labels.val i

theorem LabelledCurve.bihol_of_matches {X Y : LabelledCurve g n}
    {f : SurfaceEquiv X.space Y.space} (h : Matches f X.data Y.data) :
    X.Bihol Y := by
  have hhol := h.scales.biholomorphic h.positive X.surface.hermitian Y.surface.hermitian
  exact ⟨f, hhol.1, hhol.2, h.labels⟩

/-- The analytic existence input, phrased only for *unpointed* metrics. -/
def Isothermal (R : Reference g) : Prop :=
  ∀ q : SmoothMetric R.carrier, ∃ (X : RiemannSurface g) (f : SurfaceEquiv R.carrier X.ref.carrier),
    Positive f ∧ Scales f q X.metric

/-- Classification in the oriented smooth category, with no point constraints. -/
def HasMarkings (R : Reference g) : Prop :=
  ∀ X : RiemannSurface g, ∃ f : SurfaceEquiv R.carrier X.ref.carrier, Positive f

/-- Transport any number of labels along the same isothermal parametrization. -/
theorem Isothermal.labelled {R : Reference g} (h : Isothermal R) (p : R.Data n) :
    ∃ (X : LabelledCurve g n) (f : SurfaceEquiv R.carrier X.space), Matches f p X.data := by
  obtain ⟨Y, f, hf, hs⟩ := h p.1
  exact ⟨⟨Y, ⟨f ∘ p.2.val, f.toEquiv.injective.comp p.2.property⟩⟩,
    f, hf, hs, fun _ => rfl⟩

end Teichmuller
end
