module

public import Teichmuller.PlaneProblem
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local integration of the Beltrami equation

Given a complex integrating factor `a`, set `b = a μ`. The one-form
`a dz + b d̄z` is closed when `∂̄a = ∂b`. We prove this in real coordinates
and use the Poincaré lemma on a small ball. It suffices that `a` be
nonzero at the centre.
-/

@[expose] public noncomputable section
namespace Teichmuller
open Complex Wirtinger
open scoped ComplexConjugate ContDiff Topology

/-- The real-linear one-form with complex coefficients `a` and `b`. -/
def wirtingerForm (a b : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  a z • ContinuousLinearMap.id ℝ ℂ + b z • conjCLE.toContinuousLinearMap

@[simp] theorem wirtingerForm_apply (a b : ℂ → ℂ) (z v : ℂ) :
    wirtingerForm a b z v = a z * v + b z * conj v := rfl

theorem wirtingerForm_parts (a b : ℂ → ℂ) (z : ℂ) :
    dz (wirtingerForm a b z) = a z ∧ dbar (wirtingerForm a b z) = b z :=
  unique_parts fun v => by rw [← decompose, wirtingerForm_apply]

variable {U : Set ℂ} {a b μ : ℂ → ℂ} {c : ℂ}

theorem contDiffOn_wirtingerForm (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (wirtingerForm a b) U :=
  (ha.smul_const (ContinuousLinearMap.id ℝ ℂ)).add
    (hb.smul_const conjCLE.toContinuousLinearMap)

theorem fderiv_wirtingerForm (ha : DifferentiableAt ℝ a c) (hb : DifferentiableAt ℝ b c)
    (x y : ℂ) :
    fderiv ℝ (wirtingerForm a b) c x y =
      fderiv ℝ a c x * y + fderiv ℝ b c x * conj y := by
  have h := (ha.hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℂ)).add
    (hb.hasFDerivAt.smul_const conjCLE.toContinuousLinearMap)
  exact congrArg (fun D : ℂ →L[ℝ] ℂ →L[ℝ] ℂ => D x y) h.fderiv

/-- Closedness of `a dz + b d̄z` in the form used by the real Poincaré lemma. -/
theorem wirtingerForm_symmetric (ha : DifferentiableAt ℝ a c)
    (hb : DifferentiableAt ℝ b c) (h : dbar (fderiv ℝ a c) = dz (fderiv ℝ b c)) (x y : ℂ) :
    fderiv ℝ (wirtingerForm a b) c x y = fderiv ℝ (wirtingerForm a b) c y x := by
  rw [fderiv_wirtingerForm ha hb, fderiv_wirtingerForm ha hb]
  rw [decompose (fderiv ℝ a c) x, decompose (fderiv ℝ a c) y,
    decompose (fderiv ℝ b c) x, decompose (fderiv ℝ b c) y, h]
  ring

/-- A smooth primitive on any convex open part of the plane. -/
theorem exists_wirtinger_primitive (hu : IsOpen U) (hconv : Convex ℝ U)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (h : ∀ z ∈ U, dbar (fderiv ℝ a z) = dz (fderiv ℝ b z)) :
    ∃ w : ℂ → ℂ, ContDiffOn ℝ ∞ w U ∧
      ∀ z ∈ U, HasFDerivAt w (wirtingerForm a b z) z := by
  have hω := contDiffOn_wirtingerForm ha hb
  obtain ⟨w, hw⟩ := hconv.exists_forall_hasFDerivAt_of_fderiv_symmetric hu
    (hω.differentiableOn (by simp)) (fun z hz => wirtingerForm_symmetric
      ((ha.differentiableOn (by simp)).differentiableAt (hu.mem_nhds hz))
      ((hb.differentiableOn (by simp)).differentiableAt (hu.mem_nhds hz)) (h z hz))
  refine ⟨w, (contDiffOn_infty_iff_fderiv_of_isOpen hu).mpr ⟨?_, ?_⟩, hw⟩
  · exact fun z hz => (hw z hz).differentiableAt.differentiableWithinAt
  · exact hω.congr (fun z hz => (hw z hz).fderiv)

/-- Integrate the equation on a ball where the integrating factor has no zeros.
The pointwise derivative formula also specifies the complex-linear part. -/
theorem integrate_factor (hu : IsOpen U) (hc : c ∈ U) (hμ : ContDiffOn ℝ ∞ μ U)
    (ha : ContDiffOn ℝ ∞ a U) (hne : a c ≠ 0)
    (h : ∀ z ∈ U, dbar (fderiv ℝ a z) = dz (fderiv ℝ (a * μ) z)) :
    ∃ (w : ℂ → ℂ) (V : Set ℂ), IsOpen V ∧ c ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ w V ∧
      ∀ z ∈ V, a z ≠ 0 ∧ ∀ v, fderiv ℝ w z v = a z * (v + μ z * conj v) := by
  have hn := (ha.continuousOn.continuousAt (hu.mem_nhds hc)).eventually_ne hne
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hu.mem_nhds hc) hn)
  have sub : Metric.ball c r ⊆ U := fun _ hx => (hs hx).1
  obtain ⟨w, hw, hd⟩ := exists_wirtinger_primitive Metric.isOpen_ball (convex_ball c r)
    (ha.mono sub) ((ha.mul hμ).mono sub) (fun z hz => h z (sub hz))
  refine ⟨w, Metric.ball c r, Metric.isOpen_ball, Metric.mem_ball_self hr, sub, hw, ?_⟩
  intro z hz
  refine ⟨(hs hz).2, fun v => ?_⟩
  rw [(hd z hz).fderiv, wirtingerForm_apply, mul_add, mul_assoc]

theorem plane_solution_of_integrating_factor (hu : IsOpen U) (hc : c ∈ U)
    (hμ : ContDiffOn ℝ ∞ μ U) (ha : ContDiffOn ℝ ∞ a U) (hne : a c ≠ 0)
    (h : ∀ z ∈ U, dbar (fderiv ℝ a z) = dz (fderiv ℝ (a * μ) z)) :
    ∃ (w : ℂ → ℂ) (V : Set ℂ), IsOpen V ∧ c ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ w V ∧
      ∀ z ∈ V, dz (fderiv ℝ w z) ≠ 0 ∧ dbar (fderiv ℝ w z) = μ z * dz (fderiv ℝ w z) := by
  obtain ⟨w, V, ho, hv, hs, hw, hd⟩ := integrate_factor hu hc hμ ha hne h
  refine ⟨w, V, ho, hv, hs, hw, fun z hz => ?_⟩
  obtain ⟨hn, hh⟩ := hd z hz
  have he : fderiv ℝ w z = wirtingerForm a (a * μ) z := by
    ext v : 1
    rw [hh, wirtingerForm_apply, Pi.mul_apply, mul_add, mul_assoc]
  rw [he, (wirtingerForm_parts a (a * μ) z).1, (wirtingerForm_parts a (a * μ) z).2,
    Pi.mul_apply, mul_comm (a z)]
  exact ⟨hn, rfl⟩

/-- Only a local integrating factor is required. The differential inequality
on μ enters only through existence of the factor. -/
theorem planeSolve_of_integrating_factors
    (factors : ∀ {U : Set ℂ} {c : ℂ} {μ : ℂ → ℂ}, IsOpen U → c ∈ U →
      ContDiffOn ℝ ∞ μ U → (∀ z ∈ U, ‖μ z‖ < 1) →
      ∃ (a : ℂ → ℂ) (W : Set ℂ), IsOpen W ∧ c ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ ∞ a W ∧
        a c ≠ 0 ∧ ∀ z ∈ W, dbar (fderiv ℝ a z) = dz (fderiv ℝ (a * μ) z)) :
    PlaneSolve := by
  intro U c μ hu hc hμ hb
  obtain ⟨a, W, hw, hc', hs, ha, hn, h⟩ := factors hu hc hμ hb
  obtain ⟨w, V, hv, hz, hs', hsm, hd⟩ :=
    plane_solution_of_integrating_factor hw hc' (hμ.mono hs) ha hn h
  exact ⟨w, V, hv, hz, hs'.trans hs, hsm, hd⟩

/-- Exponentiating the solution of an inhomogeneous scalar equation gives
an integrating factor with no zeros. -/
theorem integrating_factor_of_log {g : ℂ → ℂ} (hg : DifferentiableAt ℝ g c)
    (hμ : DifferentiableAt ℝ μ c)
    (h : dbar (fderiv ℝ g c) - μ c * dz (fderiv ℝ g c) = dz (fderiv ℝ μ c)) :
    dbar (fderiv ℝ (fun z => exp (g z)) c) =
      dz (fderiv ℝ ((fun z => exp (g z)) * μ) c) := by
  rw [hg.hasFDerivAt.cexp.fderiv, (hg.hasFDerivAt.cexp.mul hμ.hasFDerivAt).fderiv]
  simp only [dbar, dz, add_apply, smul_apply,
    smul_eq_mul] at h ⊢
  linear_combination exp (g c) * h

/-- A local right inverse for `∂̄ - μ ∂` applied just to `∂μ` suffices for
isothermal coordinates. No nonvanishing condition on the unknown is needed. -/
theorem planeSolve_of_logarithmic_factors
    (solve : ∀ {U : Set ℂ} {c : ℂ} {μ : ℂ → ℂ}, IsOpen U → c ∈ U →
      ContDiffOn ℝ ∞ μ U → (∀ z ∈ U, ‖μ z‖ < 1) →
      ∃ (g : ℂ → ℂ) (W : Set ℂ), IsOpen W ∧ c ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ ∞ g W ∧
        ∀ z ∈ W, dbar (fderiv ℝ g z) - μ z * dz (fderiv ℝ g z) = dz (fderiv ℝ μ z)) :
    PlaneSolve := by
  apply planeSolve_of_integrating_factors
  intro U c μ hu hc hμ hb
  obtain ⟨g, W, hw, hc', hs, hg, h⟩ := solve hu hc hμ hb
  refine ⟨fun z => exp (g z), W, hw, hc', hs, hg.cexp, exp_ne_zero _, fun z hz => ?_⟩
  exact integrating_factor_of_log
    ((hg.differentiableOn (by simp)).differentiableAt (hw.mem_nhds hz))
    ((hμ.differentiableOn (by simp)).differentiableAt (hu.mem_nhds (hs hz))) (h z hz)

end Teichmuller
end
