module

public import Teichmuller.ReferenceCycle

/-!
# Logarithmic half-disc parametrizations at a boundary fiber

Write nearby points of the disc as `c * exp (-w)` with `0 ≤ w.re`. We
choose a common radius such that the parametrizations at different points
of the fiber are disjoint before gluing. The root maps then identify exactly
the pairs identified by the polygon projection.
-/

@[expose] public noncomputable section
open Set Topology Complex Filter Metric
open scoped Real
namespace Teichmuller.SurfaceModels.HandlePair
open Sectors

variable {p k : ℕ}

namespace Cycle

variable (C : Cycle p k)

theorem ne_zero (i : Index k) : (C.c i).val ≠ 0 :=
  norm_ne_zero_iff.mp ((C.norm i).trans_ne one_ne_zero)

/-- A disk point described by a logarithmic half-plane parameter. -/
def point (i : Index k) (w : ℂ) (hw : 0 ≤ w.re) : Disc :=
  ⟨(C.c i).val * exp (-w), by
    rw [mem_closedBall, dist_zero_right, norm_mul, C.norm, one_mul, norm_exp,
      neg_re, Real.exp_le_one_iff]
    exact neg_nonpos.mpr hw⟩

@[simp] theorem point_zero (i : Index k) (h : 0 ≤ (0 : ℂ).re) :
    C.point i 0 h = C.c i := by
  ext1
  simp [point]

theorem point_ne_zero (i : Index k) (w : ℂ) (hw : 0 ≤ w.re) :
    (C.point i w hw).val ≠ 0 := mul_ne_zero (C.ne_zero i) (exp_ne_zero _)

theorem point_neg_I (i : Index k) (r : ℝ) (h : 0 ≤ (-(r * I)).re) :
    C.point i (-(r * I)) h = rim (C.c i) r := by
  ext1
  simp only [point, rim, neg_neg]

theorem point_I (i : Index k) (r : ℝ) (h : 0 ≤ (r * I).re) :
    C.point i (r * I) h = rim (C.c i) (-r) := by
  ext1
  simp only [point, rim, ofReal_neg, neg_mul]

/-- A small common radius, ensuring disjoint coordinate patches before
the identifications. -/
structure Cut where
  radius : ℝ
  pos : 0 < radius
  lt_pi : radius < π
  lt_limit : radius < C.limit
  disjoint : ∀ (i j : Index k) (w : ℂ), ‖w‖ ≤ radius → i ≠ j →
    dist ((C.c i).val * exp (-w)) (C.c i).val < dist (C.c i).val (C.c j).val / 2

theorem exists_cut : Nonempty C.Cut := by
  have h : ∀ᶠ w : ℂ in 𝓝 0, ∀ i j : Index k, i ≠ j →
      dist ((C.c i).val * exp (-w)) (C.c i).val < dist (C.c i).val (C.c j).val / 2 := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ hn ↦ (hn he).elim
    have hd := dist_pos.mpr (show (C.c i).val ≠ (C.c j).val from
      fun eq ↦ he (C.injective (Subtype.ext eq)))
    have hc : Continuous (fun w : ℂ ↦ dist ((C.c i).val * exp (-w)) (C.c i).val) := by fun_prop
    have h0 : dist ((C.c i).val * exp (-0)) (C.c i).val < dist (C.c i).val (C.c j).val / 2 :=
      by simpa only [neg_zero, exp_zero, mul_one, dist_self] using half_pos hd
    exact (hc.continuousAt.eventually (gt_mem_nhds h0)).mono fun _ h _ ↦ h
  obtain ⟨d, hd, hsub⟩ := nhds_basis_closedBall.mem_iff.mp h
  let r := min d (min (π / 2) (C.limit / 2))
  refine ⟨⟨r, lt_min hd (lt_min (half_pos Real.pi_pos) (half_pos C.pos)),
    (min_le_of_right_le (min_le_left _ _)).trans_lt (half_lt_self Real.pi_pos),
    (min_le_of_right_le (min_le_right _ _)).trans_lt (half_lt_self C.pos), ?_⟩⟩
  intro i j w hw
  exact hsub (show w ∈ closedBall (0 : ℂ) d by
    rw [mem_closedBall, dist_zero_right]; exact hw.trans (min_le_left _ _)) i j

end Cycle

namespace Cycle.Cut

variable {C : Cycle p k} (A : C.Cut)
variable {i j : Index k} {w v : ℂ} {hw : 0 ≤ w.re} {hv : 0 ≤ v.re}

/-- The principal logarithm inverts each parametrization on the small half-disc. -/
theorem point_log (hw' : ‖w‖ ≤ A.radius) (i : Index k) (hw : 0 ≤ w.re) :
    -log ((C.point i w hw).val / (C.c i).val) = w := by
  have h := (abs_im_le_norm (-w)).trans_lt
    (show ‖-w‖ < π by rw [norm_neg]; exact hw'.trans_lt A.lt_pi)
  rw [point, mul_div_cancel_left₀ _ (C.ne_zero i),
    log_exp (abs_lt.mp h).1 (abs_lt.mp h).2.le, neg_neg]

theorem point_inj (hw' : ‖w‖ ≤ A.radius) (hv' : ‖v‖ ≤ A.radius)
    (h : C.point i w hw = C.point j v hv) : i = j ∧ w = v := by
  have he : i = j := by
    by_contra hn
    have h₁ : dist (C.point i w hw).val (C.c i).val < dist (C.c i).val (C.c j).val / 2 :=
      A.disjoint i j w hw' hn
    have h₂ : dist (C.point j v hv).val (C.c j).val < dist (C.c j).val (C.c i).val / 2 :=
      A.disjoint j i v hv' (Ne.symm hn)
    rw [h, dist_comm] at h₁
    rw [dist_comm (C.c j).val (C.c i).val] at h₂
    linarith [dist_triangle (C.c i).val (C.point j v hv).val (C.c j).val]
  subst j
  refine ⟨rfl, ?_⟩
  exact (A.point_log hw' i hw).symm.trans (by rw [h, A.point_log hv' i hv])

/-- A full neighborhood in the disc lifts through a logarithmic coordinate,
also at the diameter of the half-disc. -/
theorem point_nhds (hw' : ‖w‖ < A.radius) (i : Index k) (hw : 0 ≤ w.re) :
    ∀ᶠ z in 𝓝 (C.point i w hw), ∃ (v : ℂ) (hv : 0 ≤ v.re),
      ‖v‖ < A.radius ∧ C.point i v hv = z := by
  let x := C.point i w hw
  let F (z : Disc) := z.val / (C.c i).val
  have hs : F x ∈ slitPlane := by
    change (C.c i).val * exp (-w) / (C.c i).val ∈ slitPlane
    rw [mul_div_cancel_left₀ _ (C.ne_zero i)]
    apply expOpenPartialHomeomorph.map_source
    exact abs_lt.mp ((abs_im_le_norm (-w)).trans_lt (by
      rw [norm_neg]; exact hw'.trans A.lt_pi))
  have hc : Continuous F := continuous_subtypeVal.div_const _
  have hcl : ContinuousAt (fun z ↦ -log (F z)) x :=
    ((continuousAt_clog hs).comp hc.continuousAt).neg
  have hr : ‖-log (F x)‖ < A.radius := by
    unfold F x
    rwa [A.point_log hw'.le i hw]
  filter_upwards [hcl.norm.eventually (gt_mem_nhds hr),
    hc.continuousAt.eventually (isOpen_slitPlane.mem_nhds hs)] with z hz hs'
  have hneg : 0 ≤ (-log (F z)).re := by
    rw [neg_re, log_re, neg_nonneg]
    apply Real.log_nonpos (norm_nonneg _)
    unfold F
    rw [norm_div, C.norm, div_one]
    simpa only [mem_closedBall, dist_zero_right] using z.property
  refine ⟨_, hneg, hz, Subtype.ext ?_⟩
  change (C.c i).val * exp (- -log (F z)) = z.val
  rw [neg_neg, exp_log (slitPlane_ne_zero hs')]
  exact mul_div_cancel₀ _ (C.ne_zero i)

variable [NeZero p] [NeZero k]

omit [NeZero p] [NeZero k] in
private theorem eq_boundary {r : ℝ} (hr : 0 < r) (hr' : r ≤ A.radius)
    (h : Next i j) (y : Disc) :
    glue p (rim (C.c i) r) = glue p y ↔ y = rim (C.c i) r ∨ y = rim (C.c j) (-r) :=
  C.seam h hr (hr'.trans_lt A.lt_limit) y

/-- Any representative of the same glued point is covered, with the same
root coordinate. -/
theorem lift_fiber (hw' : ‖w‖ ≤ A.radius) (y : Disc)
    (he : glue p (C.point i w hw) = glue p y) :
    ∃ (j : Index k) (v : ℂ) (hv : 0 ≤ v.re), C.point j v hv = y ∧ fan i w = fan j v := by
  by_cases h : y = C.point i w hw
  · exact ⟨i, w, hw, h.symm, rfl⟩
  have hw0 : w.re = 0 := by
    rcases hw.eq_or_lt with h0 | h0
    · exact h0.symm
    have hlt : ‖(C.point i w hw).val‖ < 1 := by
      rw [point, norm_mul, C.norm, one_mul, norm_exp, neg_re, Real.exp_lt_one_iff]
      exact neg_lt_zero.mpr h0
    exact (h ((interior_fiber _ _ hlt).mp he).symm).elim
  have hew : w = w.im * I :=
    by simpa only [hw0, ofReal_zero, zero_add] using (re_add_im w).symm
  rcases lt_trichotomy 0 w.im with hp | hz | hn
  · obtain ⟨j, hj⟩ := prev_exists i
    have h₁ : C.point i w hw = rim (C.c i) (-w.im) := by
      exact (show C.point i w hw = C.point i (w.im * I) (by simp) from
        by congr 1).trans (C.point_I i w.im _)
    have h₂ : w.im ≤ A.radius := (im_le_norm w).trans hw'
    have hh := A.eq_boundary hp h₂ hj
    have h₃ : glue p (rim (C.c j) w.im) = glue p y :=
      ((hh _).mpr (.inr rfl)).trans (h₁ ▸ he)
    have hy := ((hh y).mp h₃).resolve_right (fun hy ↦ h (hy.trans h₁.symm))
    exact ⟨j, -(w.im * I), by simp, (C.point_neg_I j w.im _).trans hy.symm,
      by rw [Sectors.seam hj hp.le, ← hew]⟩
  · have heq : w = 0 := ext hw0 hz.symm
    subst w
    rw [point_zero] at he
    obtain ⟨j, rfl⟩ := (C.fiber i y).mp he
    exact ⟨j, 0, le_rfl, C.point_zero j _, by simp⟩
  · obtain ⟨j, hj⟩ := next_exists i
    have h₁ : C.point i w hw = rim (C.c i) (-w.im) := by
      have he' : w = -((-w.im : ℝ) * I) := by rw [ofReal_neg, neg_mul, neg_neg, ← hew]
      exact (show C.point i w hw = C.point i (-((-w.im : ℝ) * I)) (by simp) from
        by congr 1).trans (C.point_neg_I i (-w.im) _)
    have h₂ : -w.im ≤ A.radius := (neg_le_abs w.im).trans ((abs_im_le_norm w).trans hw')
    rw [h₁] at he
    have hy := ((A.eq_boundary (neg_pos.mpr hn) h₂ hj y).mp he).resolve_left
      (fun hy ↦ h (hy.trans h₁.symm))
    exact ⟨j, (-w.im : ℝ) * I, by simp, (C.point_I j (-w.im) _).trans hy.symm,
      by rw [← Sectors.seam hj (neg_pos.mpr hn).le, ofReal_neg, neg_mul, neg_neg, ← hew]⟩

theorem same_fibers (hw' : ‖w‖ ≤ A.radius) (hv' : ‖v‖ ≤ A.radius) :
    glue p (C.point i w hw) = glue p (C.point j v hv) ↔ fan i w = fan j v := by
  constructor
  · intro h
    obtain ⟨l, u, hu, hl, he⟩ := A.lift_fiber hw' _ h
    have hu' : ‖u‖ ≤ A.radius := by rw [← norm_fan l u, ← he, norm_fan]; exact hw'
    obtain ⟨rfl, rfl⟩ := A.point_inj hu' hv' hl
    exact he
  · intro h
    rcases overlap hw hv h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨hij, r, hr, rfl, rfl⟩ | ⟨hji, r, hr, rfl, rfl⟩
    · rfl
    · rw [point_zero, point_zero]
      exact (C.fiber i _).mpr (mem_range_self j)
    · rw [point_neg_I, point_I]
      exact (A.eq_boundary hr (by simpa [abs_of_pos hr] using hv') hij _).mpr (.inr rfl)
    · rw [point_I, point_neg_I]
      exact ((A.eq_boundary hr (by simpa [abs_of_pos hr] using hw') hji _).mpr (.inr rfl)).symm

end Cycle.Cut

end Teichmuller.SurfaceModels.HandlePair
end
