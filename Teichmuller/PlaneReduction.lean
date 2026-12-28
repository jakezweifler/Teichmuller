module

public import Teichmuller.PlaneProblem
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Scalar Beltrami solutions from smooth planar integrability

The input is the statement of
`TauCeti.Beltrami.exists_centered_smooth_isothermal_chart`.
This file uses mathlib alone. Given a disk-valued Beltrami coefficient,
we construct its almost complex structure and identify the Wirtinger
derivatives of an integrating chart. A smooth local inverse forces the
complex-linear part of the differential to be nonzero.
-/

@[expose] public noncomputable section

open Complex
open scoped ContDiff ComplexConjugate Topology
namespace Teichmuller

/-- Local integrability of a smooth almost complex structure in real dimension two. -/
def PlaneIntegrability : Prop :=
  ∀ {J : ℂ → ℂ →L[ℝ] ℂ} {U : Set ℂ} {c : ℂ},
    ContDiffOn ℝ ∞ J U → IsOpen U → c ∈ U →
    (∀ z ∈ U, ∀ v, J z (J z v) = -v) →
    ∃ e : OpenPartialHomeomorph ℂ ℂ, c ∈ e.source ∧ e c = 0 ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ z ∈ e.source, ∀ v, fderiv ℝ e z (J z v) = I * fderiv ℝ e z v

namespace Wirtinger

/-- The inverse of the real-linear normalizing map when `‖μ‖ < 1`. -/
def inverseNormalized (μ : ℂ) : ℂ →L[ℝ] ℂ :=
  (1 - μ * conj μ)⁻¹ • (ContinuousLinearMap.id ℝ ℂ - μ • conjCLE.toContinuousLinearMap)

theorem inverseNormalized_apply (μ z : ℂ) :
    inverseNormalized μ z = (1 - μ * conj μ)⁻¹ * (z - μ * conj z) := rfl

theorem normalizing_denom_ne_zero {μ : ℂ} (hμ : ‖μ‖ < 1) :
    1 - μ * conj μ ≠ 0 := by
  have h : ‖μ * conj μ‖ < 1 := by
    rw [norm_mul, norm_conj]
    exact (mul_le_mul_of_nonneg_left hμ.le (norm_nonneg μ)).trans_lt (by rwa [mul_one])
  intro e
  rw [← sub_eq_zero.mp e, norm_one] at h
  exact lt_irrefl _ h

theorem inverseNormalized_left {μ : ℂ} (hμ : ‖μ‖ < 1) (z : ℂ) :
    inverseNormalized μ (normalized μ z) = z := by
  rw [inverseNormalized_apply, normalized_apply, map_add, map_mul, starRingEnd_self_apply]
  have hne := normalizing_denom_ne_zero hμ
  field_simp
  ring

theorem inverseNormalized_right {μ : ℂ} (hμ : ‖μ‖ < 1) (z : ℂ) :
    normalized μ (inverseNormalized μ z) = z := by
  have h : conj (1 - μ * conj μ) = 1 - μ * conj μ := by
    rw [map_sub, map_one, map_mul, starRingEnd_self_apply, mul_comm (conj μ)]
  rw [normalized_apply, inverseNormalized_apply, map_mul, map_inv₀, h, map_sub,
    map_mul, starRingEnd_self_apply]
  have hne := normalizing_denom_ne_zero hμ
  field_simp
  ring

/-- Pull multiplication by `i` back through `z ↦ z + μ conj z`. -/
def planeStructure (μ : ℂ) : ℂ →L[ℝ] ℂ :=
  (inverseNormalized μ).comp (I • normalized μ)

theorem planeStructure_apply (μ z : ℂ) :
    planeStructure μ z = inverseNormalized μ (I * normalized μ z) := rfl

theorem planeStructure_sq {μ : ℂ} (hμ : ‖μ‖ < 1) (v : ℂ) :
    planeStructure μ (planeStructure μ v) = -v := by
  rw [planeStructure_apply, planeStructure_apply, inverseNormalized_right hμ, ← mul_assoc,
    I_mul_I, neg_one_mul, map_neg, inverseNormalized_left hμ]

theorem contDiffOn_planeStructure {μ : ℂ → ℂ} {U : Set ℂ}
    (hc : ContDiffOn ℝ ∞ μ U) (hμ : ∀ z ∈ U, ‖μ z‖ < 1) :
    ContDiffOn ℝ ∞ (fun z => planeStructure (μ z)) U := by
  have hconj : ContDiffOn ℝ ∞ (fun z => conj (μ z)) U :=
    conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hc
  have hden : ContDiffOn ℝ ∞ (fun z => (1 - μ z * conj (μ z))⁻¹) U :=
    (contDiffOn_const.sub (hc.mul hconj)).inv
      (fun z hz => normalizing_denom_ne_zero (hμ z hz))
  have hlin : ContDiffOn ℝ ∞ (fun z => normalized (μ z)) U :=
    contDiffOn_const.add (hc.smul contDiffOn_const)
  have hinv : ContDiffOn ℝ ∞ (fun z => inverseNormalized (μ z)) U :=
    hden.smul (contDiffOn_const.sub (hc.smul contDiffOn_const))
  exact hinv.clm_comp ((contDiffOn_const (c := I)).smul hlin)

/-- Complex linearity with respect to the pulled-back structure gives
the scalar Beltrami equation in the original coordinate. -/
theorem dbar_of_planeStructure {μ : ℂ} (hμ : ‖μ‖ < 1) {D : ℂ →L[ℝ] ℂ}
    (h : ∀ v, D (planeStructure μ v) = I * D v) : dbar D = μ * dz D := by
  let E := D.comp (inverseNormalized μ)
  have hE : E I = I * E 1 := by
    have ht := h (inverseNormalized μ 1)
    rw [planeStructure_apply, inverseNormalized_right hμ, mul_one] at ht
    exact ht
  have hzero : dbar E = 0 := by
    rw [dbar, hE, ← mul_assoc, I_mul_I, neg_one_mul, add_neg_cancel, zero_div]
  have hf (v : ℂ) : D v = dz E * (v + μ * conj v) := by
    calc
      D v = E (normalized μ v) := by
        change _ = D (inverseNormalized μ (normalized μ v))
        rw [inverseNormalized_left hμ]
      _ = _ := by rw [decompose E, hzero, zero_mul, add_zero, normalized_apply]
  have hp : dz D = dz E ∧ dbar D = μ * dz E := by
    apply unique_parts
    intro v
    rw [← decompose, hf]
    ring
  rw [hp.1, hp.2]

/-- A chart with differentiable inverse cannot have zero differential. -/
theorem chart_fderiv_one_ne_zero {e : OpenPartialHomeomorph ℂ ℂ}
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    {z : ℂ} (hz : z ∈ e.source) : fderiv ℝ e z 1 ≠ 0 := by
  have hf := (he.contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hg := (hi.contDiffAt (e.open_target.mem_nhds (e.map_source hz))).differentiableAt (by simp)
  have hc : e.symm ∘ e =ᶠ[𝓝 z] id :=
    Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hz) (fun _ hx => e.left_inv hx)
  have hd := hc.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hg hf, fderiv_id] at hd
  have h := DFunLike.congr_fun hd 1
  change fderiv ℝ e.symm (e z) (fderiv ℝ e z 1) = 1 at h
  intro hzero
  rw [hzero, map_zero] at h
  exact zero_ne_one h

end Wirtinger

open Wirtinger

theorem plane_solve_of_integrability (H : PlaneIntegrability) : PlaneSolve := by
  intro U c μ hU hc hμ hb
  obtain ⟨e, hec, _, heU, he, hi, hJ⟩ := H (contDiffOn_planeStructure hμ hb) hU hc
    (fun z hz => planeStructure_sq (hb z hz))
  refine ⟨e, e.source, e.open_source, hec, heU, he, ?_⟩
  intro z hz
  have hd := dbar_of_planeStructure (hb z (heU hz)) (hJ z hz)
  refine ⟨?_, hd⟩
  intro hzero
  apply chart_fderiv_one_ne_zero he hi hz
  rw [decompose, hd, hzero, mul_zero, zero_mul, zero_mul, add_zero]

end Teichmuller
end
