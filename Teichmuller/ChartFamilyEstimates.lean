module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Tactic.Linarith

/-!
# Stability estimates for local solutions of the Beltrami equation

The source equation has the form `h = μ + A μ h`. A uniform bound below one on the
operator norm gives continuous dependence of the source on `μ`. A derivative bound on
the resulting maps gives one common domain of injectivity for all nearby solutions.
-/

@[expose] public noncomputable section
open Set Metric Filter Complex
open scoped ContDiff NNReal Topology ComplexConjugate

namespace Teichmuller.ChartFamily

section FixedPoint

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A : X → X →L[ℝ] X} {K : ℝ}

/-- Quantitative stability for two fixed points when the first operator contracts.
The perturbation of the operator is estimated at the second fixed point. -/
theorem norm_fixedPoint_sub_le (hA : ∀ μ, ‖A μ‖ ≤ K * ‖μ‖)
    (hsub : ∀ μ ν h, A (μ - ν) h = A μ h - A ν h)
    {μ ν x y : X} (hx : x = μ + A μ x) (hy : y = ν + A ν y)
    (hsmall : K * ‖μ‖ ≤ 1 / 2) :
    ‖x - y‖ ≤ 2 * (1 + K * ‖y‖) * ‖μ - ν‖ := by
  have he : x - y = (μ - ν + A (μ - ν) y) + A μ (x - y) := by
    rw [hsub, map_sub]
    calc
      x - y = (μ + A μ x) - (ν + A ν y) := congrArg₂ (· - ·) hx hy
      _ = _ := by abel
  have h₁ := ((A (μ - ν)).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _))
  have h₂ := ((A μ).le_opNorm (x - y)).trans
    (mul_le_mul_of_nonneg_right ((hA _).trans hsmall) (norm_nonneg _))
  have h₃ : ‖x - y‖ ≤ ‖μ - ν‖ + K * ‖μ - ν‖ * ‖y‖ + 1 / 2 * ‖x - y‖ := by
    calc
      _ = ‖(μ - ν + A (μ - ν) y) + A μ (x - y)‖ := congrArg norm he
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add le_rfl h₁)) h₂)
  linarith

/-- A family of fixed points depends continuously on the coefficients at a prescribed
parameter. Only the fixed-point identities near this parameter are required. -/
theorem tendsto_fixedPoint {T : Type*} [TopologicalSpace T] {t₀ : T} {μ h : T → X}
    (hA : ∀ ν, ‖A ν‖ ≤ K * ‖ν‖)
    (hsub : ∀ ν ξ x, A (ν - ξ) x = A ν x - A ξ x)
    (hfix : ∀ᶠ t in 𝓝 t₀, h t = μ t + A (μ t) (h t))
    (hsmall : ∀ᶠ t in 𝓝 t₀, K * ‖μ t‖ ≤ 1 / 2)
    (hμ : Tendsto μ (𝓝 t₀) (𝓝 (μ t₀))) : Tendsto h (𝓝 t₀) (𝓝 (h t₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hμ ⊢
  have hlim := hμ.const_mul (2 * (1 + K * ‖h t₀‖))
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hfix, hsmall] with t ht hst
  exact norm_fixedPoint_sub_le hA hsub ht hfix.self_of_nhds hst

end FixedPoint

/-- A uniform derivative bound on the entire unit disc guarantees a chart on that disc.
This avoids shrinking domains separately for different parameter values. -/
theorem chart_of_near_id {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (hnear : ∀ z ∈ ball (0 : ℂ) 1,
      ‖fderiv ℝ f z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, ⇑e = f ∧ e.source = ball (0 : ℂ) 1 := by
  let L := ContinuousLinearEquiv.refl ℝ ℂ
  have hL : ApproximatesLinearOn f (L : ℂ →L[ℝ] ℂ) (ball 0 1) (1 / 2) := by
    apply LipschitzOnWith.approximatesLinearOn
    apply (convex_ball (0 : ℂ) 1).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fun z => fderiv ℝ f z - ContinuousLinearMap.id ℝ ℂ)
    · exact fun z _ => (((hf.differentiable one_ne_zero z).hasFDerivAt).sub
        (ContinuousLinearMap.id ℝ ℂ).hasFDerivAt).hasFDerivWithinAt
    · intro z hz
      rw [← NNReal.coe_le_coe]
      push_cast
      exact hnear z hz
  have hhalf : (1 / 2 : ℝ≥0) < ‖(L.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    change (1 / 2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ ℂ‖₊⁻¹
    rw [← NNReal.coe_lt_coe]
    norm_num
  exact ⟨hL.toOpenPartialHomeomorph f _ (.inr hhalf) isOpen_ball, rfl, rfl⟩

/-- The fixed change of Beltrami coefficient used throughout the family. -/
def recenter (a w : ℂ) : ℂ := (w - a) / (1 - conj a * w)

theorem denom_ne_zero {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) : 1 - conj a * w ≠ 0 := by
  have h : ‖conj a * w‖ < 1 := by
    rw [norm_mul, norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans_lt ha
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at h
  exact lt_irrefl _ h

/-- The centre is fixed strictly inside the unit disc. Hence the fractional linear
change of coefficients is Lipschitz even on the closed unit disc. -/
theorem recenter_lipschitz {a : ℂ} (ha : ‖a‖ < 1) :
    ∃ K : ℝ≥0, LipschitzOnWith K (recenter a) (closedBall 0 1) := by
  have h : ContDiffOn ℝ 1 (recenter a) (closedBall 0 1) := by
    unfold recenter
    simp only [div_eq_mul_inv]
    exact (contDiff_id.contDiffOn.sub contDiffOn_const).mul
      ((contDiffOn_const.sub (contDiffOn_const.mul contDiff_id.contDiffOn)).inv
        (fun _ hw => denom_ne_zero ha (mem_closedBall_zero_iff.mp hw)))
  exact h.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)


/-- Normalize all coefficients with the same centre and affine transformation, and
retain a common Lipschitz constant and uniform convergence on a smaller disc. -/
theorem recenter_family {T : Type*} [TopologicalSpace T] {t₀ : T}
    {μ : T → ℂ → ℂ} {c : ℂ} {ρ : ℝ} {C : ℝ≥0}
    (hρ : 0 < ρ) (hb : ∀ t, ∀ z ∈ ball c ρ, ‖μ t z‖ < 1)
    (hl : ∀ t, HolderOnWith C 1 (μ t) (ball c ρ))
    (hu : TendstoUniformlyOn μ (μ t₀) (𝓝 t₀) (ball c ρ))
    (M : ℂ →L[ℝ] ℂ) :
    let L := fun z => c + M z
    let ν := fun t z => recenter (μ t₀ c) (μ t (L z))
    ∃ r > 0, ∃ K : ℝ≥0, MapsTo L (ball 0 r) (ball c ρ) ∧ ν t₀ 0 = 0 ∧
      (∀ t, LipschitzOnWith K (ν t) (ball 0 r)) ∧
      TendstoUniformlyOn ν (ν t₀) (𝓝 t₀) (ball 0 r) := by
  intro L ν
  obtain ⟨K, hK⟩ := recenter_lipschitz (hb t₀ c (mem_ball_self hρ))
  have hL : LipschitzWith ‖M‖₊ L := LipschitzWith.of_dist_le_mul fun x y => by
    dsimp only [L]
    rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact M.le_opNorm _
  have hc : L 0 = c := by simp [L]
  obtain ⟨r, hr, hmap⟩ := Metric.mem_nhds_iff.mp
    (hL.continuous.continuousAt.preimage_mem_nhds
      (show ball c ρ ∈ 𝓝 (L 0) by rw [hc]; exact ball_mem_nhds _ hρ))
  have hinc (t : T) : MapsTo (μ t ∘ L) (ball 0 r) (closedBall 0 1) :=
    fun z hz => mem_closedBall_zero_iff.mpr (hb t _ (hmap hz)).le
  refine ⟨r, hr, K * (C * ‖M‖₊), hmap, by simp [ν, hc, recenter], fun t => ?_, ?_⟩
  · exact hK.comp ((holderOnWith_one.mp (hl t)).comp hL.lipschitzOnWith hmap) (hinc t)
  · exact hK.uniformContinuousOn.comp_tendstoUniformlyOn_eventually
      (Eventually.of_forall hinc) (hinc t₀) ((hu.comp L).mono hmap)

end Teichmuller.ChartFamily
end
