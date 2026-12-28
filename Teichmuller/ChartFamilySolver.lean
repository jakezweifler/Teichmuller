module

public import Teichmuller.ChartFamilyCutoff
public import Teichmuller.ChartFamilyEstimates
public import Teichmuller.Markings
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Complex.Beltrami.HigherHolder

/-!
# Dependence of the Beltrami solution on a small supported coefficient

The sources in Tau Ceti's existence theorem solve a common fixed-point equation.
Its contraction estimate implies convergence in the supported Hölder space. The
bounded Cauchy operator then gives uniform convergence of the solutions and their
real derivatives on the disc.
-/

@[expose] public noncomputable section
open Set Metric Filter Complex TauCeti
open scoped ContDiff NNReal Topology BoundedContinuousFunction

namespace Teichmuller.ChartFamily
open Wirtinger

private theorem half_pos : (0 : ℝ≥0) < 1 / 2 := by norm_num
private theorem half_lt : (1 / 2 : ℝ≥0) < 1 := by norm_num

private def potential (h : Source) := cauchyTransform h.val
private def solution (h : Source) (w : ℂ) := w + potential h w

private theorem potential_diff (h : Source) : Differentiable ℝ (potential h) :=
  (contDiff_cauchyTransform_of_mem_supportedCkHolderSubmodule half_pos half_lt
    (isCompact_closedBall (0 : ℂ) 2) h.property).differentiable (by simp)

private theorem solution_fderiv (h : Source) (w : ℂ) :
    fderiv ℝ (solution h) w = ContinuousLinearMap.id ℝ ℂ + fderiv ℝ (potential h) w := by
  unfold solution
  rw [fderiv_fun_add differentiableAt_fun_id (potential_diff h w), fderiv_fun_id]

private theorem potential_converges {T : Type*} [TopologicalSpace T] {t₀ : T}
    {h : T → Source} (hh : Tendsto h (𝓝 t₀) (𝓝 (h t₀))) (i : Fin 2) :
    TendstoUniformlyOn (fun t => iteratedFDeriv ℝ i (potential (h t)))
      (iteratedFDeriv ℝ i (potential (h t₀))) (𝓝 t₀) (ball (0 : ℂ) 1) := by
  let D := cauchyTransformCkCLM (F := ℂ) (c := 0) 0 half_pos half_lt
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1)
  have hD := ((D.continuous.tendsto _).comp hh).fst_nhds.apply_nhds i
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp hD ε hε] with t ht
  intro z hz
  let w : closedBall (0 : ℂ) 1 := ⟨z, ball_subset_closedBall hz⟩
  have hdist : dist ((D (h t₀)).1 i w) ((D (h t)).1 i w) < ε := by
    rw [dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist w).trans_lt ht
  unfold D at hdist
  rw [cauchyTransformCkCLM_apply_fst, cauchyTransformCkCLM_apply_fst] at hdist
  exact hdist

private theorem solution_converges {T : Type*} [TopologicalSpace T] {t₀ : T}
    {h : T → Source} (hh : Tendsto h (𝓝 t₀) (𝓝 (h t₀))) :
    TendstoUniformlyOn (fun t => solution (h t)) (solution (h t₀)) (𝓝 t₀) (ball 0 1) ∧
    TendstoUniformlyOn (fun t => fderiv ℝ (solution (h t))) (fderiv ℝ (solution (h t₀)))
      (𝓝 t₀) (ball 0 1) := by
  constructor
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (potential_converges hh 0) ε hε]
      with t ht
    intro z hz
    rw [solution, solution, dist_add_left]
    have h := ht z hz
    simpa only [Fin.val_zero, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      LinearIsometryEquiv.dist_map] using h
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (potential_converges hh 1) ε hε]
      with t ht
    intro z hz
    rw [solution_fderiv, solution_fderiv, dist_add_left,
      ← continuousMultilinearCurryFin1_iteratedFDeriv_one,
      ← continuousMultilinearCurryFin1_iteratedFDeriv_one, LinearIsometryEquiv.dist_map]
    exact ht z hz

private theorem dbar_eq_of_conjWirtingerDeriv {f : ℂ → ℂ} {z μ : ℂ}
    (h : conjWirtingerDeriv f z 1 = μ * wirtingerDeriv f z 1) :
    dbar (fderiv ℝ f z) = μ * dz (fderiv ℝ f z) := by
  simp only [conjWirtingerDeriv_apply, wirtingerDeriv_apply, smul_eq_mul, mul_one] at h
  rw [dbar, dz]
  linear_combination h

/-- A uniform radius of smallness works for all coefficient families. The solution
depends continuously at the base parameter in the uniform norm of values and first
derivatives. -/
theorem solve_small_family {T : Type*} [TopologicalSpace T] (t₀ : T) :
    ∃ δ > (0 : ℝ), ∀ β : T → Source, (∀ t, ‖β t‖ < δ) → Tendsto β (𝓝 t₀) (𝓝 (β t₀)) →
    ∃ ψ : T → ℂ → ℂ, (∀ t, ContDiff ℝ 1 (ψ t)) ∧
      (∀ t, ∀ w ∈ ball (0 : ℂ) 1,
        ‖fderiv ℝ (ψ t) w - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) ∧
      (∀ t, ∀ w ∈ ball (0 : ℂ) 1, (fderiv ℝ (ψ t) w).IsInvertible) ∧
      (∀ t w, dbar (fderiv ℝ (ψ t) w) = (β t).val w * dz (fderiv ℝ (ψ t) w)) ∧
      TendstoUniformlyOn ψ (ψ t₀) (𝓝 t₀) (ball 0 1) ∧
      TendstoUniformlyOn (fun t => fderiv ℝ (ψ t)) (fderiv ℝ (ψ t₀)) (𝓝 t₀) (ball 0 1) := by
  obtain ⟨K, hK, A, hA, hpt⟩ :=
    TauCeti.Beltrami.exists_beltrami_operator 0 half_pos half_lt 0 (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨δ, hδ, C, hsol⟩ :=
    exists_ckHolder_conjWirtingerDeriv_eq_mul_wirtingerDeriv 0 half_pos half_lt 0 2
  refine ⟨min δ (1 / (2 * (K + C + 1))), lt_min hδ (by positivity), ?_⟩
  intro β hβ hlim
  have hsmall (t : T) : K * ‖β t‖ ≤ 1 / 2 ∧ (C : ℝ) * ‖β t‖ ≤ 1 / 2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * (K + C + 1))).mp (lt_min_iff.mp (hβ t)).2
    constructor <;> nlinarith [norm_nonneg (β t), mul_nonneg hK (norm_nonneg (β t)),
      mul_nonneg C.coe_nonneg (norm_nonneg (β t))]
  have hsub (μ ν g : Source) : A (μ - ν) g = A μ g - A ν g := by
    apply Subtype.ext
    apply CkHolderSpace.ext
    intro z
    rw [Submodule.coe_sub, CkHolderSpace.coe_sub, Pi.sub_apply, hpt, hpt, hpt,
      Submodule.coe_sub, CkHolderSpace.coe_sub, Pi.sub_apply, sub_mul]
  have hex (t : T) : ∃ g : Source, g = β t + A (β t) g ∧ ContDiff ℝ 1 (solution g) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (solution g) w - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) ∧
      (∀ w ∈ ball (0 : ℂ) 1, (fderiv ℝ (solution g) w).IsInvertible) ∧
      (∀ w, dbar (fderiv ℝ (solution g) w) = (β t).val w * dz (fderiv ℝ (solution g) w)) := by
    obtain ⟨g, hg, _, hreg, hbar, hbel, _, hnear, _, hinv⟩ :=
      hsol _ (β t).property (by rw [Submodule.norm_coe]; exact (lt_min_iff.mp (hβ t)).1)
    let u : Source := ⟨g, hg⟩
    have hinc : ball (0 : ℂ) 1 ⊆ closedBall 0 2 :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)
    refine ⟨u, ?_, ?_, ?_, ?_, fun z => dbar_eq_of_conjWirtingerDeriv (hbel z)⟩
    · apply Subtype.ext
      apply CkHolderSpace.ext
      intro z
      change g z = ((β t).val + (A (β t) u).val) z
      rw [CkHolderSpace.coe_add, Pi.add_apply, hpt, ← hbar z, hbel z,
        wirtingerDeriv_id_add (f := cauchyTransform g) (potential_diff u z), add_apply,
        ContinuousLinearMap.id_apply, mul_add, mul_one]
    · simp only [Nat.cast_one, zero_add] at hreg
      exact hreg
    · intro w hw
      exact (hnear w (hinc hw)).trans (hsmall t).2
    · intro w hw
      obtain ⟨L, hL⟩ := hinv w (hinc hw)
      exact ⟨L, hL.hasFDerivAt.fderiv.symm⟩
  choose g hfix hreg hnear hinv heq using hex
  have hg := tendsto_fixedPoint hA hsub (Eventually.of_forall hfix)
    (Eventually.of_forall fun t => (hsmall t).1) hlim
  exact ⟨fun t => solution (g t), hreg, hnear, hinv, heq, solution_converges hg⟩

end Teichmuller.ChartFamily
end
