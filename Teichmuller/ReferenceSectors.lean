module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Joining half-planes by a root coordinate

For positive `k`, take `2*k` copies of the closed right half-plane. Rotate
the principal `k`th root on each copy through successive angles `-π / k`.
The resulting sectors fill the plane. Only a negative imaginary ray and
the following positive imaginary ray coincide, apart from the common origin.
-/

@[expose] public noncomputable section
open Complex Set
open scoped Real
namespace Teichmuller.Sectors

variable {k : ℕ} [NeZero k]

abbrev Index (k : ℕ) := Fin (2 * k)

def Next (i j : Index k) : Prop := i.val + 1 = j.val ∨ i.val + 1 = 2 * k ∧ j.val = 0

theorem next_exists (i : Index k) : ∃ j, Next i j := by
  by_cases h : i.val + 1 < 2 * k
  · exact ⟨⟨i.val + 1, h⟩, .inl rfl⟩
  · exact ⟨0, .inr ⟨by omega, rfl⟩⟩

omit [NeZero k] in
theorem Next.unique {i j l : Index k} (h : Next i j) (h' : Next i l) : j = l := by
  unfold Next at *
  apply Fin.ext
  omega

omit [NeZero k] in
theorem Next.prev_unique {i j l : Index k} (h : Next j i) (h' : Next l i) : j = l := by
  unfold Next at *
  apply Fin.ext
  omega

omit [NeZero k] in
theorem prev_exists (i : Index k) : ∃ j, Next j i := by
  by_cases h : i.val = 0
  · exact ⟨⟨2*k - 1, by omega⟩, .inr ⟨by simp; omega, h⟩⟩
  · exact ⟨⟨i.val - 1, by omega⟩, .inl (by simp; omega)⟩

/-- One clockwise step through the sectors. -/
def turn (k : ℕ) : ℂ := exp (-(π * I / k))

theorem turn_primitive : IsPrimitiveRoot (turn k) (2 * k) := by
  unfold turn
  rw [exp_neg]
  have h : (π : ℂ) * I / k = 2 * π * I / ↑(2 * k) := by
    push_cast
    ring
  rw [h]
  exact (isPrimitiveRoot_exp _ (NeZero.ne _)).inv

theorem turn_pow (k : ℕ) [NeZero k] : turn k ^ k = -1 := by
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  rw [turn, ← exp_natCast_mul, mul_neg, mul_div_cancel₀ _ hk, exp_neg, exp_pi_mul_I, inv_neg,
    inv_one]

/-- Root coordinate on the `i`th half-plane. -/
def fan (i : Index k) (w : ℂ) : ℂ := turn k ^ i.val * w ^ (k⁻¹ : ℂ)

def sign (i : Index k) : ℂ := (-1 : ℂ) ^ i.val

omit [NeZero k] in
theorem sign_cases (i : Index k) : sign i = 1 ∨ sign i = -1 := by
  rcases Nat.even_or_odd i.val with h | h
  · exact .inl h.neg_one_pow
  · exact .inr h.neg_one_pow

theorem fan_pow (i : Index k) (w : ℂ) : fan i w ^ k = sign i * w := by
  rw [fan, mul_pow, cpow_nat_inv_pow _ (NeZero.ne k), pow_right_comm, turn_pow]
  rfl

theorem recover (i : Index k) (w : ℂ) : sign i * fan i w ^ k = w := by
  rw [fan_pow]
  rcases sign_cases i with h | h <;> simp [h]

theorem fan_twice (i : Index k) (w : ℂ) : fan i w ^ (2 * k) = w ^ 2 := by
  rw [Nat.mul_comm, pow_mul, fan_pow]
  rcases sign_cases i with h | h <;> simp [h]

theorem norm_fan (i : Index k) (w : ℂ) : ‖fan i w‖ ^ k = ‖w‖ := by
  rw [← norm_pow, fan_pow]
  rcases sign_cases i with h | h <;> simp [h]

@[simp] theorem fan_zero (i : Index k) : fan i 0 = 0 := by
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  simp [fan, hk]

theorem fan_continuousAt (i : Index k) {w : ℂ} (hw : 0 ≤ w.re) :
    ContinuousAt (fan i) w := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast NeZero.pos k
  have h : 0 < (k⁻¹ : ℂ).re := by
    rw [← ofReal_natCast, ← ofReal_inv, ofReal_re]
    positivity
  exact continuousAt_const.mul (continuousAt_cpow_const_of_re_pos (.inl hw) h)

theorem fan_inj {i j : Index k} {w : ℂ} (hw : w ≠ 0) (h : fan i w = fan j w) : i = j := by
  have hn := cpow_ne_zero_iff (x := w) (y := (k⁻¹ : ℂ)) |>.mpr (.inl hw)
  exact Fin.ext (turn_primitive.pow_inj i.isLt j.isLt (mul_right_cancel₀ hn h))

theorem Next.turn_pow_eq {i j : Index k} (h : Next i j) :
    turn k ^ j.val = turn k ^ i.val * turn k := by
  rw [← pow_succ]
  rcases h with h | ⟨h, h'⟩
  · rw [h]
  · rw [h, h', pow_zero, turn_primitive.pow_eq_one]

omit [NeZero k] in
private theorem root_neg_I {r : ℝ} (hr : 0 < r) :
    (-(r * I) : ℂ) ^ (k⁻¹ : ℂ) = turn k * (r * I) ^ (k⁻¹ : ℂ) := by
  have h : (r : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr.ne') I_ne_zero
  rw [cpow_def_of_ne_zero (neg_ne_zero.mpr h), cpow_def_of_ne_zero h, turn, ← exp_add]
  congr 1
  rw [log, log, norm_neg]
  simp only [← mul_neg, arg_ofReal_mul hr, arg_neg_I, arg_I, ofReal_neg,
    ofReal_div, ofReal_ofNat]
  ring

theorem seam {i j : Index k} (h : Next i j) {r : ℝ} (hr : 0 ≤ r) :
    fan i (-(r * I)) = fan j (r * I) := by
  rcases hr.eq_or_lt with h0 | h0
  · subst r
    simp
  rw [fan, fan, h.turn_pow_eq, mul_assoc, root_neg_I h0]

theorem fan_surjective (k : ℕ) [NeZero k] (z : ℂ) :
    ∃ (i : Index k) (w : ℂ), 0 ≤ w.re ∧ fan i w = z := by
  by_cases hz : z = 0
  · exact ⟨0, 0, le_rfl, (fan_zero _).trans hz.symm⟩
  obtain ⟨w, hw, hsq⟩ : ∃ w : ℂ, 0 ≤ w.re ∧ w ^ 2 = z ^ (2 * k) := by
    rw [Nat.mul_comm, pow_mul]
    rcases le_total 0 (z ^ k).re with h | h
    · exact ⟨z ^ k, h, rfl⟩
    · exact ⟨-(z ^ k), by simpa, neg_sq _⟩
  let v := w ^ (k⁻¹ : ℂ)
  have hv : v ^ (2 * k) = z ^ (2 * k) := by
    change (w ^ (k⁻¹ : ℂ)) ^ (2 * k) = _
    rw [Nat.mul_comm, pow_mul, cpow_nat_inv_pow _ (NeZero.ne k), hsq, Nat.mul_comm]
  have hq : (z / v) ^ (2 * k) = 1 := by rw [div_pow, hv, div_self (pow_ne_zero _ hz)]
  obtain ⟨n, hn, h⟩ := turn_primitive.eq_pow_of_pow_eq_one hq
  have hne : v ≠ 0 := by
    rintro h0
    rw [h0, zero_pow (NeZero.ne _)] at hv
    exact pow_ne_zero _ hz hv.symm
  exact ⟨⟨n, hn⟩, w, hw, (eq_div_iff hne).mp h⟩

private theorem overlap_neg {i j : Index k} {r : ℝ} (hr : 0 < r)
    (h : fan i (-(r * I)) = fan j (r * I)) : Next i j := by
  obtain ⟨l, hl⟩ := next_exists i
  have hn : (r : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr.ne') I_ne_zero
  exact fan_inj hn ((seam hl hr.le).symm.trans h) ▸ hl

theorem overlap {i j : Index k} {w v : ℂ} (hw : 0 ≤ w.re) (hv : 0 ≤ v.re)
    (h : fan i w = fan j v) :
    (i = j ∧ w = v) ∨ (w = 0 ∧ v = 0) ∨
    (Next i j ∧ ∃ r : ℝ, 0 < r ∧ w = -(r * I) ∧ v = r * I) ∨
    (Next j i ∧ ∃ r : ℝ, 0 < r ∧ v = -(r * I) ∧ w = r * I) := by
  have hsq : w ^ 2 = v ^ 2 := by rw [← fan_twice i, h, fan_twice]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
  · by_cases h0 : w = 0
    · exact .inr (.inl ⟨h0, h0⟩)
    · exact .inl ⟨fan_inj h0 h, rfl⟩
  · have hre : v.re = 0 := le_antisymm (by simpa using hw) hv
    have he : v = v.im * I := by simpa only [hre, ofReal_zero, zero_add] using (re_add_im v).symm
    rcases lt_trichotomy 0 v.im with hp | h0 | hn
    · exact .inr (.inr (.inl ⟨overlap_neg hp (by simpa only [← he] using h),
        v.im, hp, congrArg Neg.neg he, he⟩))
    · have hv0 : v = 0 := ext hre h0.symm
      exact .inr (.inl ⟨by rw [hv0, neg_zero], hv0⟩)
    · have hn' : 0 < -v.im := neg_pos.mpr hn
      have he' : (-v.im : ℝ) * I = -v := by rw [ofReal_neg, neg_mul, ← he]
      exact .inr (.inr (.inr ⟨overlap_neg hn' (by rw [he', neg_neg]; exact h.symm),
        -v.im, hn', by rw [he', neg_neg], he'.symm⟩))

end Teichmuller.Sectors
end
