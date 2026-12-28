/-
Released under Apache 2.0 license as described in the file LICENSE.
New for the Teichmuller port.
-/
module

public import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Symmetric second differences of the planar Cauchy kernel

The kernel is odd. Near its three poles absolute integrability suffices.
Outside a disk of twice the step size, the terms of orders one and two
in the reciprocal distance cancel, leaving an integrable third-order tail.
-/

public noncomputable section
open MeasureTheory Metric Set Complex
namespace TauCeti.CauchyEstimate

@[expose] def kernel (h z : ℂ) :=
  (h - z)⁻¹ + (-h - z)⁻¹ - ((0 - z)⁻¹ + (0 - z)⁻¹)

theorem kernel_neg (h z : ℂ) : kernel h (-z) = -kernel h z := by
  unfold kernel
  rw [show h - -z = -(-h - z) by ring, show -h - -z = -(h - z) by ring,
    show (0 : ℂ) - -z = -(0 - z) by ring]
  simp only [inv_neg]
  ring

private theorem kernel_far {h z : ℂ} (hz : 2 * ‖h‖ < ‖z‖) :
    ‖kernel h z‖ ≤ 8 * ‖h‖ ^ 2 / ‖z‖ ^ 3 := by
  have h0 : 0 < ‖z‖ := by linarith [norm_nonneg h]
  have h1 : ‖z‖ / 2 < ‖h-z‖ := by
    rw [norm_sub_rev]; linarith [norm_sub_norm_le z h]
  have h2 : ‖z‖ / 2 < ‖-h-z‖ := by
    rw [norm_sub_rev]; linarith [norm_sub_norm_le z (-h), norm_neg h]
  have hp := norm_pos_iff.mp (show 0 < ‖h-z‖ by linarith)
  have hm := norm_pos_iff.mp (show 0 < ‖-h-z‖ by linarith)
  have he : kernel h z = -(2*h^2) / ((h-z) * (-h-z) * z) := by
    unfold kernel
    rw [zero_sub, inv_neg]
    have hz0 := norm_pos_iff.mp h0
    field_simp
    ring
  rw [he, norm_div, norm_neg, norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat]
  calc
    _ ≤ 2 * ‖h‖ ^ 2 / ((‖z‖ / 2) * (‖z‖ / 2) * ‖z‖) := by gcongr
    _ = _ := by field_simp; ring

variable {α H : ℝ} {h : ℂ} {g : ℂ → ℂ}

private theorem near (ha : 0 < α) (hH : 0 ≤ H) (hg : ∀ z, ‖g z‖ ≤ H * ‖z‖ ^ α) :
    ‖∫ z in closedBall (0 : ℂ) (2*‖h‖), kernel h z * g z‖ ≤
      (32 * Real.pi * (2 : ℝ) ^ α) * H * ‖h‖ * ‖h‖ ^ α := by
  let r := 2 * ‖h‖
  let s := closedBall (0 : ℂ) r
  let p (w z : ℂ) := ‖z-w‖⁻¹
  have hi (w : ℂ) : IntegrableOn (p w) s := by
    simpa only [p, IntegrableOn, norm_inv, norm_sub_rev] using
      ((locallyIntegrable_sub_inv w).integrableOn_isCompact (isCompact_closedBall 0 r)).norm
  have hp (w : ℂ) (hw : w ∈ s) : (∫ z in s, p w z) ≤ 4 * Real.pi * r :=
    integral_norm_sub_inv_closedBall_le hw
  have hh : h ∈ s := by simp [s, r, mem_closedBall]; linarith [norm_nonneg h]
  have hm : -h ∈ s := by simpa [s, mem_closedBall] using hh
  have h0 : (0 : ℂ) ∈ s := mem_closedBall_self (by unfold r; positivity)
  have hfour : Integrable (fun z => p h z + p (-h) z + (p 0 z + p 0 z)) (volume.restrict s) :=
    ((hi h).add (hi (-h))).add ((hi 0).add (hi 0))
  refine (norm_integral_le_of_norm_le (hfour.mul_const (H * r ^ α)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (isClosed_closedBall (x := (0 : ℂ)) (ε := r)).measurableSet]
      with z hz
    rw [norm_mul]
    apply mul_le_mul _ ((hg z).trans (by
      have hz' : ‖z‖ ≤ r := by simpa [s, mem_closedBall] using hz
      gcongr)) (norm_nonneg _) (by unfold p; positivity)
    unfold kernel
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans_eq ?_)
    simp only [p, norm_inv, norm_sub_rev]
  · rw [integral_mul_const, integral_add (f := fun z => p h z + p (-h) z) (g := fun z => p 0 z + p 0 z) ((hi h).add (hi (-h))) ((hi 0).add (hi 0)),
      integral_add (hi h) (hi (-h)), integral_add (hi 0) (hi 0)]
    refine (mul_le_mul_of_nonneg_right
      (add_le_add (add_le_add (hp _ hh) (hp _ hm)) (add_le_add (hp _ h0) (hp _ h0)))
      (by positivity : 0 ≤ H * r ^ α)).trans_eq ?_
    unfold r
    rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
    ring

private theorem far (ha : α < 1) (hh : 0 < ‖h‖)
    (hg : ∀ z, ‖g z‖ ≤ H * ‖z‖ ^ α) :
    ‖∫ z in (closedBall (0 : ℂ) (2*‖h‖))ᶜ, kernel h z * g z‖ ≤
      (16 * Real.pi * (2 : ℝ) ^ (α-1) / (1-α)) * H * ‖h‖ * ‖h‖ ^ α := by
  have hr : 0 < 2 * ‖h‖ := by positivity
  have he : α - 3 < -(Module.finrank ℝ ℂ : ℝ) := by
    rw [Complex.finrank_real_complex]; push_cast; linarith
  have hi := (integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) hr).mpr he
  refine (norm_integral_le_of_norm_le (hi.const_mul (8 * ‖h‖ ^ 2 * H)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with z hz
    have hz' : 2 * ‖h‖ < ‖z‖ := by simpa [mem_closedBall] using hz
    rw [norm_mul]
    refine (mul_le_mul (kernel_far hz') (hg _) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [Real.rpow_sub (hr.trans hz') α 3, Real.rpow_ofNat]
    ring
  · rw [integral_const_mul, integral_norm_rpow_compl_closedBall he hr,
      Complex.finrank_real_complex, Complex.volume_real_ball 0 zero_le_one]
    push_cast
    rw [show (2:ℝ) + (α - 3) = α - 1 by ring, Real.mul_rpow (by norm_num) hh.le,
        Real.rpow_sub hh α 1, Real.rpow_one, neg_sub]
    field_simp
    ring

/-- A bound independent of the step size and the direction. -/
theorem kernel_estimate (ha : 0 < α) (ha1 : α < 1) (hH : 0 ≤ H)
    (hg : ∀ z, ‖g z‖ ≤ H * ‖z‖ ^ α) (hi : Integrable (fun z => kernel h z * g z)) :
    ‖∫ z, kernel h z * g z‖ ≤
      (32 * Real.pi * (2 : ℝ) ^ α + 16 * Real.pi * (2 : ℝ) ^ (α-1) / (1-α)) *
        H * ‖h‖ * ‖h‖ ^ α := by
  by_cases hh : h = 0
  · simp [hh, kernel]
  rw [← integral_add_compl (measurableSet_closedBall (x := (0 : ℂ)) (ε := 2*‖h‖)) hi]
  exact (norm_add_le _ _).trans ((add_le_add (near ha hH hg)
    (far ha1 (norm_pos_iff.mpr hh) hg)).trans_eq (by ring))

end TauCeti.CauchyEstimate
