/-
Released under Apache 2.0 license as described in the file LICENSE.
New for the Teichmuller port.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module

/-!
# A first derivative estimate from symmetric second differences

The slopes at successive dyadic scales differ by a geometric sequence.
Taking their limit first gives a uniform Taylor remainder, then a bound
on the difference of the derivatives at two base points.
-/

public noncomputable section
open Filter Topology
namespace TauCeti.CauchyEstimate

variable {α K : ℝ} {f : ℂ → ℂ}

/-- Bound the error in the linear approximation by summing the changes
of slope under repeated bisection. -/
theorem remainder (ha : 0 < α) (hK : 0 ≤ K) (hf : Differentiable ℝ f)
    (hd : ∀ x h : ℂ, ‖f (x+h) + f (x-h) - (f x + f x)‖ ≤ K * ‖h‖ * ‖h‖ ^ α)
    (x h : ℂ) :
    ‖f (x+h) - f x - fderiv ℝ f x h‖ ≤ K / (1 - (1/2 : ℝ) ^ α) * ‖h‖ * ‖h‖ ^ α := by
  let s (t : ℝ) := t⁻¹ • (f (x + t • h) - f x)
  let A := K / (1 - (1/2 : ℝ) ^ α) * ‖h‖ * ‖h‖ ^ α
  have ha1 : (1/2 : ℝ) ^ α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have hp := sub_pos.mpr ha1
  have hA : 0 ≤ A := by unfold A; positivity
  have step (t : ℝ) (ht : 0 < t) :
      ‖s t - s (t * (1/2))‖ ≤ A * (t ^ α - (t * (1/2)) ^ α) := by
    let v := (t * (1/2)) • h
    have he : s t - s (t * (1/2)) =
        t⁻¹ • (f (x+v+v) + f (x+v-v) - (f (x+v) + f (x+v))) := by
      have hv : x + v + v = x + t • h := by unfold v; module
      rw [hv, add_sub_cancel_right]
      unfold s v
      rw [show (t * (1/2))⁻¹ = 2 * t⁻¹ by field_simp]
      module
    have hv : ‖v‖ ≤ t * ‖h‖ := by
      rw [show v = (t * (1/2)) • h from rfl, norm_smul_of_nonneg (by positivity)]
      gcongr
      linarith
    rw [he, norm_smul_of_nonneg (by positivity)]
    calc
      _ ≤ t⁻¹ * (K * ‖v‖ * ‖v‖ ^ α) := by gcongr; exact hd _ _
      _ ≤ t⁻¹ * (K * (t * ‖h‖) * (t * ‖h‖) ^ α) := by gcongr
      _ = A * (t ^ α - (t * (1/2)) ^ α) := by
        unfold A
        rw [Real.mul_rpow ht.le (norm_nonneg _), Real.mul_rpow ht.le (by norm_num)]
        field_simp
  let q (n : ℕ) := (1/2 : ℝ) ^ n
  have hq (n : ℕ) : 0 < q n := by unfold q; positivity
  have bound (n : ℕ) : ‖s 1 - s (q n)‖ ≤ A * (1 - (q n) ^ α) := by
    induction n with
    | zero => simp [q]
    | succ n ih =>
      rw [show q (n+1) = q n * (1/2) by exact pow_succ _ _]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (s (q n)) _).trans
        ((add_le_add ih (step _ (hq n))).trans_eq (by ring))
  have hlim : Tendsto q atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall fun n => (hq n).ne'⟩
  have hs : Tendsto (fun n => s (q n)) atTop (𝓝 (fderiv ℝ f x h)) :=
    ((hf x).hasFDerivAt.hasLineDerivAt h).tendsto_slope_zero.comp hlim
  have h1 : s 1 = f (x+h) - f x := by simp [s]
  rw [← h1]
  exact le_of_tendsto (tendsto_const_nhds.sub hs).norm
    (Eventually.of_forall fun n => (bound n).trans (mul_le_of_le_one_right hA
      (sub_le_self _ (by positivity))))

/-- Three Taylor remainders control the difference of derivatives at distance `d`
by testing the derivative on vectors of norm `d`. -/
theorem derivative (ha : 0 < α) (hK : 0 ≤ K) (hf : Differentiable ℝ f)
    (hd : ∀ x h : ℂ, ‖f (x+h) + f (x-h) - (f x + f x)‖ ≤ K * ‖h‖ * ‖h‖ ^ α)
    (x y : ℂ) :
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤
      (2 * (2 : ℝ) ^ α + 2) * (K / (1 - (1/2 : ℝ) ^ α)) * dist x y ^ α := by
  let A := K / (1 - (1/2 : ℝ) ^ α)
  have hA : 0 ≤ A := div_nonneg hK (sub_nonneg.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) ha).le)
  let d := dist x y
  change _ ≤ (2 * (2 : ℝ) ^ α + 2) * A * d ^ α
  by_cases he : x = y
  · rw [he, sub_self, norm_zero]; positivity
  have hp : 0 < d := dist_pos.mpr he
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro u hu
  let h := d • u
  have hh : ‖h‖ = d := by rw [norm_smul_of_nonneg hp.le, hu, mul_one]
  have hy : ‖y-x‖ = d := by rw [norm_sub_rev, ← dist_eq_norm]
  have hh' : ‖y-x+h‖ ≤ 2*d := (norm_add_le _ _).trans (by rw [hy, hh, two_mul])
  let R (z v : ℂ) := f (z+v) - f z - fderiv ℝ f z v
  have hb (z v : ℂ) : ‖R z v‖ ≤ A * ‖v‖ * ‖v‖ ^ α := remainder ha hK hf hd _ _
  have hbig : ‖R x (y-x+h)‖ ≤ A * (2*d) * (2*d) ^ α :=
    (hb _ _).trans (by gcongr)
  have hlin : d • (fderiv ℝ f x - fderiv ℝ f y) u =
      R y h + R x (y-x) - R x (y-x+h) := by
    rw [← map_smul, sub_apply]
    change fderiv ℝ f x h - fderiv ℝ f y h = _
    unfold R
    rw [← add_assoc x (y-x) h, add_sub_cancel, map_add]
    abel
  apply le_of_mul_le_mul_left _ hp
  rw [← norm_smul_of_nonneg hp.le, hlin]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (hb _ _) (hb _ _))) hbig).trans_eq ?_)
  rw [hy, hh, Real.mul_rpow (by norm_num) hp.le]
  ring

end TauCeti.CauchyEstimate
