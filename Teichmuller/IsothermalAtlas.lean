module

public import Teichmuller.IsothermalOverlap

/-!
# Assembling isothermal coordinates

Use the local coordinates as a new atlas on the same underlying topological
surface. Its real smooth structure is equivalent to the original one. Its
complex chart changes are holomorphic by the similarity criterion. The identity
marking to the new atlas carries the given metric to a Hermitian metric.
-/

@[expose] public noncomputable section
open scoped Manifold ContDiff
namespace Teichmuller
local notation "J" => 𝓘(ℝ, ℂ)
local notation "K" => 𝓘(ℂ, ℂ)

namespace LocalIsothermal

variable {g : ℕ} {R : Reference g} {q : SmoothMetric R.carrier} (h : LocalIsothermal q)

/-- Choose one chart around each point. -/
def coordinate (x : R.carrier) : OpenPartialHomeomorph R.carrier ℂ := (h x).choose

theorem mem (x : R.carrier) : x ∈ (h.coordinate x).source := (h x).choose_spec.1

theorem valid (x : R.carrier) : IsothermalChart q (h.coordinate x) := (h x).choose_spec.2

abbrev charts : ChartedSpace ℂ R.carrier where
  atlas := Set.range h.coordinate
  chartAt := h.coordinate
  mem_chart_source := h.mem
  chart_mem_atlas := fun x => Set.mem_range_self x

theorem complexAtlas :
    let := h.charts
    IsManifold K ∞ R.carrier := by
  have ht := fun x y => (h.valid x).transition (h.valid y)
  let := h.charts
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  exact (ht x y).mono (fun _ hp => hp.1)

theorem realAtlas :
    let := h.charts
    IsManifold J ∞ R.carrier := by
  have ht := fun x y => (h.valid x).transition (h.valid y)
  let := h.charts
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  exact ((ht x y).restrict_scalars ℝ).mono (fun _ hp => hp.1)

/-- The new complex structure has the same topological genus. -/
def rechart : Reference g :=
  @Reference.mk g R.carrier R.topology R.hausdorff R.compact R.connected h.charts
    h.complexAtlas h.realAtlas R.genus

/-- The two atlases give diffeomorphic real manifolds, via the identity. -/
def marking : SurfaceEquiv R.carrier h.rechart.carrier where
  toEquiv := Equiv.refl R.carrier
  contMDiff_toFun := by
    intro x
    apply contMDiffAt_iff_target.mpr
    refine ⟨continuousAt_id, ?_⟩
    exact (h.valid x).smooth.contMDiffAt ((h.coordinate x).open_source.mem_nhds (h.mem x))
  contMDiff_invFun := by
    intro x
    apply contMDiffAt_iff_source.mpr
    have hx := (h.coordinate x).map_source (h.mem x)
    exact ((h.valid x).smooth_symm.contMDiffAt
      ((h.coordinate x).open_target.mem_nhds hx)).contMDiffWithinAt

theorem marking_derivative (x : R.carrier) :
    surfaceDifferential h.marking x = chartD (h.coordinate x) x := by
  have hf := h.marking.mdifferentiable (by simp) x
  have hc := ((h.valid x).smooth.contMDiffAt
    ((h.coordinate x).open_source.mem_nhds (h.mem x))).mdifferentiableAt (by simp)
  unfold surfaceDifferential chartD
  rw [hf.mfderiv, hc.mfderiv]
  rfl

theorem positive : Positive h.marking := by
  intro x
  rw [h.marking_derivative]
  exact (h.valid x).positive x (h.mem x)

/-- The same metric, expressed on the manifold with the new atlas. -/
def pushMetric : SmoothMetric h.rechart.carrier :=
  pullMetric h.marking.symm q

theorem hermitian : Hermitian h.pushMetric := by
  intro y
  let f := h.marking
  let x := f.symm y
  obtain ⟨a, ha, ea⟩ := (h.valid x).norm_sq x (h.mem x)
  refine ⟨a⁻¹, inv_pos.mpr ha, fun z => ?_⟩
  have e := ea (surfaceDifferential f.symm y z)
  rw [← h.marking_derivative] at e
  have einv : surfaceDifferential f x (surfaceDifferential f.symm y z) = z :=
    surfaceDifferential_symm_apply f.symm y z
  rw [einv] at e
  rw [e]
  exact (inv_mul_cancel_left₀ ha.ne' _).symm

theorem isometry : Scales h.marking q h.pushMetric := by
  have hsymm : Scales h.marking.symm h.pushMetric q :=
    ⟨fun _ => 1, fun _ => zero_lt_one, fun _ => (one_mul _).symm⟩
  exact hsymm.symm

end LocalIsothermal

variable {g : ℕ} (R : Reference g)

/-- The metric becomes Hermitian after the identity marking into the new atlas. -/
theorem isothermal_metric (q : SmoothMetric R.carrier) (h : LocalIsothermal q) :
    ∃ (X : RiemannSurface g) (f : SurfaceEquiv R.carrier X.ref.carrier),
      Positive f ∧ Scales f q X.metric :=
  ⟨⟨h.rechart, h.pushMetric, h.hermitian⟩, h.marking, h.positive, h.isometry⟩

/-- It suffices to solve the local chart problem independently at each point. -/
theorem isothermal_of_local (h : ∀ q : SmoothMetric R.carrier, LocalIsothermal q) :
    Isothermal R :=
  fun q => isothermal_metric R q (h q)

end Teichmuller
end
