module

public import Teichmuller.Similarity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity

/-!
# The Beltrami coefficient of a metric in a real tangent coordinate

Write the squared norm as `E x² + 2 F x y + G y²`. For
`T = E + G + 2 √(E G - F²)` and `μ = (E - G + 2 i F) / T`, we prove
`q z = (T / 4) ‖z + μ conj z‖²`. Consequently any solution of the
Beltrami equation with nonzero complex-linear derivative is an oriented
isothermal coordinate to first order.
-/

@[expose] public noncomputable section
namespace Teichmuller
open Complex
open scoped ComplexConjugate

/-- A positive quadratic form in one complex coordinate. -/
structure PlaneMetric (q : ℂ → ℝ) : Prop where
  quadratic : ∃ b : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ, ∀ z, q z = b z z
  positive : ∀ z : ℂ, z ≠ 0 → 0 < q z

def metricCross (q : ℂ → ℝ) : ℝ := (q (1 + I) - q 1 - q I) / 2

def metricDisc (q : ℂ → ℝ) : ℝ := q 1 * q I - metricCross q ^ 2

def metricDen (q : ℂ → ℝ) : ℝ := q 1 + q I + 2 * Real.sqrt (metricDisc q)

/-- The complex dilatation determined by the metric. -/
def metricMu (q : ℂ → ℝ) : ℂ :=
  (((q 1 - q I : ℝ) : ℂ) + ((2 * metricCross q : ℝ) : ℂ) * I) / (metricDen q : ℂ)

namespace PlaneMetric

variable {q : ℂ → ℝ}

theorem expand (hq : PlaneMetric q) (z : ℂ) :
    q z = q 1 * z.re ^ 2 + 2 * metricCross q * z.re * z.im + q I * z.im ^ 2 := by
  obtain ⟨b, hb⟩ := hq.quadratic
  have hz : z.re • (1 : ℂ) + z.im • I = z := by
    simp only [real_smul, mul_one, re_add_im]
  simp only [metricCross, hb]
  conv_lhs => rw [← hz]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem disc_pos (hq : PlaneMetric q) : 0 < metricDisc q := by
  have h₁ : 0 < q 1 := hq.positive 1 one_ne_zero
  let v : ℂ := ((-metricCross q : ℝ) : ℂ) + (q 1 : ℂ) * I
  have hv : v.im = q 1 := by simp [v]
  have hr : v.re = -metricCross q := by simp [v]
  have hn : v ≠ 0 := by
    intro h
    rw [h, zero_im] at hv
    exact h₁.ne hv
  apply pos_of_mul_pos_right _ h₁.le
  have he : q v = q 1 * metricDisc q := by
    rw [hq.expand v, hv, hr, metricDisc]
    ring
  rw [← he]
  exact hq.positive v hn

theorem den_pos (hq : PlaneMetric q) : 0 < metricDen q :=
  add_pos (add_pos (hq.positive _ one_ne_zero) (hq.positive _ I_ne_zero))
    (mul_pos zero_lt_two (Real.sqrt_pos.2 hq.disc_pos))

private theorem den_sq_sub_normSq (hq : PlaneMetric q) :
    metricDen q ^ 2 - normSq (((q 1 - q I : ℝ) : ℂ) + ((2 * metricCross q : ℝ) : ℂ) * I) =
      4 * Real.sqrt (metricDisc q) * metricDen q := by
  have hs := Real.sq_sqrt hq.disc_pos.le
  change Real.sqrt (metricDisc q) ^ 2 = q 1 * q I - metricCross q ^ 2 at hs
  simp only [normSq_apply, add_re, add_im, ofReal_re, ofReal_im, mul_I_re, mul_I_im,
    add_zero, zero_add, neg_zero, metricDen]
  linear_combination -4 * hs

theorem norm_mu_lt_one (hq : PlaneMetric q) : ‖metricMu q‖ < 1 := by
  rw [metricMu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq.den_pos,
    div_lt_one hq.den_pos, ← sq_lt_sq₀ (norm_nonneg _) hq.den_pos.le,
    ← normSq_eq_norm_sq, ← sub_pos, hq.den_sq_sub_normSq]
  exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hq.disc_pos)) hq.den_pos

private theorem numerator_sq (hq : PlaneMetric q) (z : ℂ) :
    normSq ((metricDen q : ℂ) * z +
      (((q 1 - q I : ℝ) : ℂ) + ((2 * metricCross q : ℝ) : ℂ) * I) * conj z) =
      4 * metricDen q * q z := by
  have hs := Real.sq_sqrt hq.disc_pos.le
  change Real.sqrt (metricDisc q) ^ 2 = q 1 * q I - metricCross q ^ 2 at hs
  rw [hq.expand z]
  simp only [normSq_apply, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
    conj_re, conj_im, I_re, I_im, metricDen]
  linear_combination 4 * (z.re ^ 2 + z.im ^ 2) * hs

/-- Recover the metric up to its explicit conformal factor. -/
theorem normalized_sq (hq : PlaneMetric q) (z : ℂ) :
    ‖z + metricMu q * conj z‖ ^ 2 = 4 / metricDen q * q z := by
  have ht : (metricDen q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq.den_pos.ne'
  have h := hq.numerator_sq z
  have he : (metricDen q : ℂ) * z +
      (((q 1 - q I : ℝ) : ℂ) + ((2 * metricCross q : ℝ) : ℂ) * I) * conj z =
        (metricDen q : ℂ) * (z + metricMu q * conj z) := by
    rw [metricMu, mul_add, ← mul_assoc _ (_ / _), mul_div_cancel₀ _ ht]
  rw [he, normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hq.den_pos, mul_pow] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hq.den_pos.ne')
  rw [h]
  have ht' := hq.den_pos.ne'
  field_simp

open Wirtinger

/-- The differential of a nonsingular solution of the Beltrami equation
has positive determinant and scales the given metric to the Euclidean metric. -/
theorem scales {D : ℂ →L[ℝ] ℂ} (hq : PlaneMetric q)
    (hd : dz D ≠ 0) (he : dbar D = metricMu q * dz D) :
    0 < LinearMap.det D.toLinearMap ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, ‖D z‖ ^ 2 = c * q z := by
  have hj : 0 < jacobian D := by
    rw [jacobian_pos_iff, he, norm_mul]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hd) hq.norm_mu_lt_one
  constructor
  · rw [det_eq_jacobian]
    exact hj
  · have hw : coeff D = metricMu q := by
      rw [coeff, he, mul_div_cancel_right₀ _ hd]
    refine ⟨‖dz D‖ ^ 2 * (4 / metricDen q),
      mul_pos (pow_pos (norm_pos_iff.mpr hd) 2) (div_pos (by norm_num) hq.den_pos), fun z => ?_⟩
    rw [factor D hj, hw, norm_mul, mul_pow, hq.normalized_sq, mul_assoc]

/-- Injectivity of the differential is sufficient for nonsingularity. -/
theorem scales_of_injective {D : ℂ →L[ℝ] ℂ} (hq : PlaneMetric q)
    (hd : Function.Injective D) (he : dbar D = metricMu q * dz D) :
    0 < LinearMap.det D.toLinearMap ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, ‖D z‖ ^ 2 = c * q z := by
  apply hq.scales _ he
  intro h
  apply one_ne_zero (hd (a₁ := 1) (a₂ := 0) ?_)
  rw [decompose D 1, he, h, map_zero]
  ring

end PlaneMetric
end Teichmuller
end
