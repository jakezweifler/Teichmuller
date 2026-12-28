/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Modified for Teichmuller on Lean 4.36.0. Replaced the PDE estimate with a proof
by finite differences of the Cauchy kernel. See Vendor/TauCeti/README.md.
-/
module

public import TauCeti.Analysis.Complex.Pompeiu.Holder.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Complex.Pompeiu.SecondDifference
import TauCeti.Analysis.Complex.Pompeiu.KernelDifference
import Mathlib.MeasureTheory.Group.Integral

/-!
# The smooth-data Cauchy estimate by symmetric differences

Symmetrizing the kernel against the data gives a bound for the second
difference of the integral in terms of the Hölder constant of the source.
Bisection gives the first derivative estimate. This avoids the use of
general interior Schauder theory.
-/

public noncomputable section
open MeasureTheory Metric Complex
open scoped NNReal ContDiff
namespace TauCeti
namespace CauchyEstimate

variable {f : ℂ → ℂ}

private theorem translated (hf : Continuous f) (hc : HasCompactSupport f) (x w : ℂ) :
    Integrable (fun z => (w-z)⁻¹ * f (x+z)) ∧
    cauchyTransform f (x+w) = (Real.pi : ℂ)⁻¹ * ∫ z, (w-z)⁻¹ * f (x+z) := by
  have hi := (locallyIntegrable_sub_inv (x+w)).integrable_smul_right_of_hasCompactSupport hf hc
  have he := integral_add_left_eq_self (μ := volume) (fun z => (x+w-z)⁻¹ * f z) x
  simp only [add_sub_add_left_eq_sub] at he
  rw [cauchyTransform_apply]
  simp only [smul_eq_mul]
  exact ⟨by simpa only [smul_eq_mul, add_sub_add_left_eq_sub] using hi.comp_add_left x,
    congrArg (fun v => (Real.pi : ℂ)⁻¹ * v) he.symm⟩

private theorem symmetrize (hf : Continuous f) (hc : HasCompactSupport f) (x h : ℂ) :
    let g := fun z => f (x+z) - f (x-z)
    Integrable (fun z => kernel h z * g z) ∧
    (2:ℂ) * (cauchyTransform f (x+h) + cauchyTransform f (x-h) -
      (cauchyTransform f x + cauchyTransform f x)) =
        (Real.pi : ℂ)⁻¹ * ∫ z, kernel h z * g z := by
  intro g
  let a := fun z => kernel h z * f (x+z)
  obtain ⟨ip, ep⟩ := translated hf hc x h
  obtain ⟨im, em⟩ := translated hf hc x (-h)
  obtain ⟨iz, ez⟩ := translated hf hc x 0
  have ia : Integrable a := by
    simp only [a, kernel, sub_mul, add_mul]
    exact (ip.add im).sub (iz.add iz)
  have e : (fun z => kernel h z * g z) = fun z => a z + a (-z) := by
    funext z
    simp only [a, g, kernel_neg, sub_eq_add_neg, neg_mul, mul_add, mul_neg]
  rw [e]
  refine ⟨ia.add ia.comp_neg, ?_⟩
  rw [integral_add ia ia.comp_neg, integral_neg_eq_self]
  rw [add_zero] at ez
  rw [sub_eq_add_neg x h, ep, em, ez]
  simp only [a, kernel, sub_mul, add_mul]
  rw [integral_sub (f := fun z => (h-z)⁻¹ * f (x+z) + (-h-z)⁻¹ * f (x+z))
      (g := fun z => (0-z)⁻¹ * f (x+z) + (0-z)⁻¹ * f (x+z)) (ip.add im) (iz.add iz),
      integral_add ip im, integral_add iz iz]
  ring

theorem second_difference {α H : ℝ≥0} (ha : 0 < α) (ha1 : α < 1)
    (hf : Continuous f) (hc : HasCompactSupport f) (hH : HolderWith H α f)
    (x h : ℂ) :
    ‖cauchyTransform f (x+h) + cauchyTransform f (x-h) -
      (cauchyTransform f x + cauchyTransform f x)‖ ≤
      (32 * (2 : ℝ) ^ (α : ℝ) + 16 * (2 : ℝ) ^ ((α:ℝ)-1) / (1-α)) *
        H * ‖h‖ * ‖h‖ ^ (α : ℝ) := by
  let g (z : ℂ) := f (x+z) - f (x-z)
  have hg (z) : ‖g z‖ ≤ (2 * H : ℝ) * ‖z‖ ^ (α : ℝ) := by
    rw [← dist_eq_norm, mul_assoc, two_mul]
    refine (dist_triangle _ (f x) _).trans (add_le_add ?_ ?_)
    · simpa using hH.dist_le (x+z) x
    · simpa [dist_eq_norm] using hH.dist_le x (x-z)
  obtain ⟨hi, he⟩ := symmetrize hf hc x h
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← Complex.norm_ofNat (n := 2), ← norm_mul, he, norm_mul, norm_inv, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  refine (mul_le_mul_of_nonneg_left
    (kernel_estimate (NNReal.coe_pos.mpr ha) (by exact_mod_cast ha1)
      (by positivity) hg hi) (by positivity)).trans_eq ?_
  rw [Complex.norm_ofNat]
  field_simp

end CauchyEstimate

open CauchyEstimate

/-- The Cauchy transform of smooth data supported in a fixed disk gains one
Hölder derivative. The constant only depends on the exponent and the radii.
This is the smooth estimate used by the approximation argument in `Holder.Gain`. -/
theorem exists_holderOnWith_fderiv_pi_inv_smul_integral_sub_inv_smul_real
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (c : ℂ) {r R : ℝ}
    (hr : 0 ≤ r) (hR : 0 ≤ R) :
    ∃ C : ℝ≥0, ∀ {f : ℂ → ℝ} {H M : ℝ≥0}, ContDiff ℝ ∞ f →
      Function.support f ⊆ closedBall c r → HolderWith H α f → (∀ x, ‖f x‖ ≤ M) →
      let T : ℂ → ℂ := fun w ↦ (Real.pi : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • (f z : ℂ)
      ContDiff ℝ ∞ T ∧ HolderOnWith (C * (H + M)) α (fderiv ℝ T) (closedBall c R) ∧
        ∀ x ∈ closedBall c R, ‖fderiv ℝ T x‖ ≤ C * (H + M) := by
  have ha := NNReal.coe_pos.mpr hα
  have ha1 : (α : ℝ) < 1 := by exact_mod_cast hα1
  let K := 32 * (2 : ℝ) ^ (α : ℝ) + 16 * (2 : ℝ) ^ ((α:ℝ)-1) / (1-α)
  let A := K / (1 - (1/2 : ℝ) ^ (α:ℝ))
  let B := 2 * (2 : ℝ) ^ (α:ℝ) + 2
  let D := 2 * (r + (R + 1))
  have hK : 0 ≤ K := by unfold K; have := sub_pos.mpr ha1; positivity
  have hA : 0 ≤ A := div_nonneg hK (sub_nonneg.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) ha).le)
  have hB : 0 ≤ B := by unfold B; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  let C : ℝ≥0 := ⟨B * A + A + 2 * D, by positivity⟩
  refine ⟨C, fun {f H M} hf hs hH hM => ?_⟩
  let F := fun z => (f z : ℂ)
  have hsF : Function.support F ⊆ closedBall c r := by simpa [F, Function.support] using hs
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c r) hsF
  have hF : ContDiff ℝ ∞ F := ofRealCLM.contDiff.comp hf
  have hh : HolderWith H α F := by
    intro x y
    simpa only [F, edist_dist, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using hH x y
  let T := cauchyTransform F
  have ht : ContDiff ℝ ∞ T := hc.contDiff_cauchyTransform hF
  have hd := ht.differentiable (by simp)
  have hdiff := second_difference hα hα1 hF.continuous hc hh
  have hkh : 0 ≤ K * H := by positivity
  have hcoeff : K * H / (1 - (1/2 : ℝ) ^ (α:ℝ)) = A * H := by unfold A; ring
  have he : (fun w : ℂ => (Real.pi : ℂ)⁻¹ • ∫ z, (w-z)⁻¹ • (f z : ℂ)) = T :=
    (funext (cauchyTransform_apply F)).symm
  rw [he]
  refine ⟨ht, ?_, ?_⟩
  · apply HolderOnWith.of_dist_le
    intro x _ y _
    rw [dist_eq_norm, NNReal.coe_mul, NNReal.coe_add]
    refine (derivative ha hkh hd hdiff x y).trans ?_
    rw [hcoeff, ← mul_assoc B]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change B * A * H ≤ (B * A + A + 2 * D) * (H + M : ℝ)
    gcongr <;> linarith [M.coe_nonneg]
  · have hT (x : ℂ) (hx : x ∈ closedBall c (R + 1)) : ‖T x‖ ≤ D * M := by
      rw [show T x = _ from cauchyTransform_apply F x]
      exact norm_pi_inv_smul_integral_sub_inv_smul_le hr (by positivity) hsF
        (fun z => by simpa [F] using hM z) hx
    intro x hx
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro u hu
    have hxu : x + u ∈ closedBall c (R + 1) := by
      rw [mem_closedBall, dist_eq_norm, add_sub_right_comm]
      exact (norm_add_le _ _).trans (add_le_add (by rwa [← dist_eq_norm]) hu.le)
    have htx := hT x (closedBall_subset_closedBall (by linarith : R ≤ R + 1) hx)
    have hrem := remainder ha hkh hd hdiff x u
    rw [hu, Real.one_rpow, mul_one, mul_one, hcoeff] at hrem
    have htxu := (norm_sub_le (T (x+u)) (T x)).trans (add_le_add (hT _ hxu) htx)
    have hlow := norm_sub_norm_le (fderiv ℝ T x u) (T (x+u) - T x)
    rw [norm_sub_rev] at hrem
    change ‖fderiv ℝ T x u‖ ≤ (B * A + A + 2 * D) * (H + M : ℝ)
    linarith [mul_nonneg hA M.coe_nonneg, mul_nonneg hD H.coe_nonneg,
      mul_nonneg (mul_nonneg hB hA) (add_nonneg H.coe_nonneg M.coe_nonneg)]

end TauCeti
