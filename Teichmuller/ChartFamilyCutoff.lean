module

public import TauCeti.Analysis.Holder.Localization
import TauCeti.Analysis.Holder.JetBounds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Localization of families of Beltrami coefficients

Uniform convergence and a common Lipschitz constant imply convergence in exponent
`1/2` after multiplication by one fixed cutoff. A single dilation makes the base
coefficient small. Continuity then gives the same smallness for nearby parameters.
-/

@[expose] public noncomputable section
open Set Metric Filter TauCeti
open scoped ContDiff NNReal Topology

namespace Teichmuller.ChartFamily

/-- The Banach space used by the contraction, with support in the disc of radius two. -/
abbrev Source := ↥(supportedCkHolderSubmodule (E := ℂ) (F := ℂ) 0 (1 / 2)
  (closedBall (0 : ℂ) 2))

private def χ : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The estimate follows by using the Lipschitz and supremum bounds once each in
the square of a difference. -/
theorem holder_half_of_lipschitz {s : Set ℂ} {C : ℝ≥0} {f : ℂ → ℂ}
    (hf : LipschitzOnWith C f s) {M : ℝ} (hb : ∀ z ∈ s, ‖f z‖ ≤ M) :
    HolderOnWith (Real.sqrt (2 * C * M)).toNNReal (1 / 2) f s := by
  apply HolderOnWith.of_dist_le
  intro x hx y hy
  have hm : 0 ≤ M := (norm_nonneg _).trans (hb x hx)
  have hxy : dist (f x) (f y) ≤ M + M :=
    (dist_le_norm_add_norm _ _).trans (add_le_add (hb x hx) (hb y hy))
  push_cast
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), ← Real.sqrt_eq_rpow,
    ← sq_le_sq₀ dist_nonneg (by positivity), mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt dist_nonneg, sq]
  calc
    _ ≤ (C * dist x y) * (M + M) :=
      mul_le_mul (hf.dist_le_mul x hx y hy) hxy dist_nonneg (by positivity)
    _ = _ := by ring

private def localized (f : ℂ → ℂ) (g : Source) : Prop :=
  ∀ z, g.val z = χ z • f z

private theorem localized_unique {f : ℂ → ℂ} {g h : Source}
    (hg : localized f g) (hh : localized f h) : g = h :=
  Subtype.ext (CkHolderSpace.ext fun z => (hg z).trans (hh z).symm)

private theorem exists_localized_bound :
    ∃ N : ℝ≥0, ∀ {C : ℝ≥0} {f : ℂ → ℂ}, LipschitzOnWith C f (ball 0 3) →
      ∀ {M : ℝ}, 0 ≤ M → (∀ z ∈ ball (0 : ℂ) 3, ‖f z‖ ≤ M) →
      ∃ g : Source, localized f g ∧ ‖g‖ ≤ N * (Real.sqrt (2 * C * M) + 7 * M) := by
  obtain ⟨N, hN, hχ⟩ := χ.hasCompactSupport.exists_bound_iteratedFDeriv χ.contDiff 1
  lift N to ℝ≥0 using hN
  refine ⟨N, ?_⟩
  intro C f hf M hm hb
  have hc : ContDiffOn ℝ (0 : ℕ) f (ball 0 3) := by
    simpa using (contDiffOn_zero (𝕜 := ℝ)).mpr hf.continuousOn
  have hs : tsupport χ ⊆ ball (0 : ℂ) 3 := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by norm_num [χ])
  have hM : ∀ i ≤ 0, ∀ z ∈ ball (0 : ℂ) 3, ‖iteratedFDeriv ℝ i f z‖ ≤ M.toNNReal := by
    intro i hi z hz
    obtain rfl : i = 0 := by omega
    rw [norm_iteratedFDeriv_zero, Real.coe_toNNReal _ hm]
    exact hb z hz
  have hH := holderOnWith_iteratedFDeriv_zero_iff.mpr (holder_half_of_lipschitz hf hb)
  have hhalf : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  let g := CkHolderSpace.cutoff hc χ.contDiff isOpen_ball (convex_ball _ _) hs hhalf hM hχ hH
  have hg (z : ℂ) : g z = χ z • f z := CkHolderSpace.cutoff_apply _ _ _ _ _ _ _ _ _ z
  have hmem : g ∈ supportedCkHolderSubmodule (E := ℂ) (F := ℂ) 0 (1 / 2)
      (closedBall (0 : ℂ) 2) := by
    refine mem_supportedCkHolderSubmodule_iff.mpr fun z hz => ?_
    rw [hg, χ.zero_of_le_dist (le_of_not_ge (mt mem_closedBall.mpr hz)), zero_smul]
  refine ⟨⟨g, hmem⟩, hg, ?_⟩
  change ‖g‖ ≤ _
  simpa only [Real.coe_toNNReal _ hm, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
    pow_zero, one_mul, Nat.cast_zero, zero_add] using
    CkHolderSpace.norm_cutoff_le hc χ.contDiff isOpen_ball (convex_ball _ _) hs hhalf hM hχ hH

private theorem exists_localized {C : ℝ≥0} {f : ℂ → ℂ}
    (hf : LipschitzOnWith C f (ball 0 3)) : ∃ g : Source, localized f g := by
  obtain ⟨_, h⟩ := exists_localized_bound
  have hb (z : ℂ) (hz : z ∈ ball (0 : ℂ) 3) : ‖f z‖ ≤ ‖f 0‖ + C * 3 := by
    refine (norm_le_norm_add_norm_sub' _ (f 0)).trans (add_le_add le_rfl ?_)
    rw [← dist_eq_norm]
    exact (hf.dist_le_mul z hz 0 (mem_ball_self (by norm_num))).trans
      (mul_le_mul_of_nonneg_left (mem_ball.mp hz).le C.coe_nonneg)
  obtain ⟨g, hg, _⟩ := h hf (by positivity : 0 ≤ ‖f 0‖ + C * 3) hb
  exact ⟨g, hg⟩

private theorem localized_small (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ {f : ℂ → ℂ} {g : Source}, LipschitzOnWith C f (ball 0 3) →
      localized f g → (∀ z ∈ ball (0 : ℂ) 3, ‖f z‖ ≤ η) → ‖g‖ < δ := by
  obtain ⟨N, h⟩ := exists_localized_bound
  have hlim : Tendsto (fun x : ℝ => N * (Real.sqrt (2 * C * x) + 7 * x))
      (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun x : ℝ => N * (Real.sqrt (2 * C * x) + 7 * x))
      from by fun_prop).tendsto 0
  obtain ⟨η, hη, hηδ⟩ := (eventually_mem_nhdsWithin.and
    ((hlim.eventually (gt_mem_nhds hδ)).filter_mono nhdsWithin_le_nhds) :
      ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ) ∧ _).exists
  refine ⟨η, hη, ?_⟩
  intro f g hf hg hb
  obtain ⟨g', hg', hbound⟩ := h hf (le_of_lt hη) hb
  rw [localized_unique hg hg']
  exact hbound.trans_lt hηδ


private theorem localized_tendsto {T : Type*} [TopologicalSpace T] {t₀ : T}
    {f : T → ℂ → ℂ} {g : T → Source} {C : ℝ≥0}
    (hl : ∀ t, LipschitzOnWith C (f t) (ball 0 3))
    (hg : ∀ t, localized (f t) (g t))
    (hu : TendstoUniformlyOn f (f t₀) (𝓝 t₀) (ball 0 3)) :
    Tendsto g (𝓝 t₀) (𝓝 (g t₀)) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨η, hη, hsmall⟩ := localized_small (C + C) hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu η hη] with t ht
  rw [dist_eq_norm]
  refine hsmall ((hl t).sub (hl t₀)) ?_ ?_
  · intro z
    change ((g t).val - (g t₀).val) z = _
    rw [CkHolderSpace.coe_sub, Pi.sub_apply, hg, hg, smul_sub]
  · intro z hz
    rw [← dist_eq_norm, dist_comm]
    exact (ht z hz).le

/-- If the coefficient vanishes at the base parameter and centre, one scale and cutoff
give a family of small supported coefficients continuous there in the Hölder norm.
Away from a neighbourhood of the base parameter we use its coefficient as a fallback. -/
theorem cutoff_family {T : Type*} [TopologicalSpace T] {t₀ : T}
    {f : T → ℂ → ℂ} {C : ℝ≥0} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (h0 : f t₀ 0 = 0)
    (hl : ∀ t, LipschitzOnWith C (f t) (ball 0 r))
    (hu : TendstoUniformlyOn f (f t₀) (𝓝 t₀) (ball 0 r)) :
    ∃ ε > (0 : ℝ), MapsTo (fun w => ε • w) (ball (0 : ℂ) 1) (ball 0 r) ∧
      ∃ g : T → Source, (∀ t, ‖g t‖ < δ) ∧ Tendsto g (𝓝 t₀) (𝓝 (g t₀)) ∧
        ∀ᶠ t in 𝓝 t₀, ∀ w ∈ ball (0 : ℂ) 1, (g t).val w = f t (ε • w) := by
  obtain ⟨η, hη, hsmall⟩ := localized_small C hδ
  have hc := (hl t₀).continuousOn.continuousAt (ball_mem_nhds _ hr)
  obtain ⟨r', hr', hclose⟩ := Metric.continuousAt_iff.mp hc η hη
  let ε := min 1 (min r r' / 3)
  have hε : 0 < ε := by unfold ε; positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεr : ε * 3 ≤ min r r' := (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mp
    (min_le_right _ _)
  have hmap (z : ℂ) (hz : z ∈ ball (0 : ℂ) 3) : dist (ε • z) 0 < min r r' := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hε).trans_le hεr
  have hm : MapsTo (fun z : ℂ => ε • z) (ball 0 3) (ball 0 r) :=
    fun z hz => mem_ball.mpr ((hmap z hz).trans_le (min_le_left _ _))
  let F := fun t (z : ℂ) => f t (ε • z)
  have hF (t : T) : LipschitzOnWith C (F t) (ball 0 3) := by
    refine ((hl t).comp (lipschitzWith_smul ε).lipschitzOnWith hm).weaken
      (mul_le_of_le_one_right (by positivity) ?_)
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_of_nonneg hε.le]
    exact hε1
  choose g hg using fun t => exists_localized (hF t)
  have hg0 : ‖g t₀‖ < δ := hsmall (hF t₀) (hg t₀) fun z hz => by
    have h := hclose ((hmap z hz).trans_le (min_le_right _ _))
    rw [h0, dist_zero_right] at h
    exact h.le
  have ht : Tendsto g (𝓝 t₀) (𝓝 (g t₀)) :=
    localized_tendsto hF hg ((hu.comp (fun z : ℂ => ε • z)).mono hm)
  let G := fun t => if ‖g t‖ < δ then g t else g t₀
  have hG : g =ᶠ[𝓝 t₀] G := (ht.norm.eventually (gt_mem_nhds hg0)).mono fun t h =>
    (ite_eq_left (show ‖g t‖ < δ from h)).symm
  refine ⟨ε, hε, fun _ hz => hm (ball_subset_ball (by norm_num) hz), G, ?_, ?_, ?_⟩
  · intro t
    unfold G
    split
    · assumption
    · exact hg0
  · rw [← hG.self_of_nhds]
    exact ht.congr' hG
  · filter_upwards [hG] with t he
    intro w hw
    rw [← he, hg t, χ.one_of_mem_closedBall (ball_subset_closedBall hw), one_smul]

end Teichmuller.ChartFamily
end
