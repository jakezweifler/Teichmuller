module

public import Teichmuller.ChartConvergence
public import Teichmuller.ChartFamilyEstimates

/-!
# Transporting a convergent family of local solutions

The normalizing coefficient `a` and the rescaling factor `ε` are independent of the
parameter. This gives a common source and preserves uniform convergence of the derivatives.
-/

@[expose] public noncomputable section
open Set Metric Filter Complex
open scoped ContDiff NNReal Topology ComplexConjugate
namespace Teichmuller.ChartFamily
open Wirtinger

/-- Change back from the normalized coefficient to the original almost complex structure. -/
theorem intertwine {μ a : ℂ} {D : ℂ →L[ℝ] ℂ} (hμ : ‖μ‖ < 1) (ha : ‖a‖ < 1)
    (hD : dbar D = recenter a μ * dz D) (r : ℝ) (v : ℂ) :
    D (r • normalized a (planeStructure μ v)) = I * D (r • normalized a v) := by
  have hν : recenter a μ * (1 - conj a * μ) = μ - a :=
    div_mul_cancel₀ _ (denom_ne_zero ha hμ.le)
  have hf (w : ℂ) :
      D (normalized a w) = dz D * (1 + recenter a μ * conj a) * normalized μ w := by
    rw [decompose, hD, normalized_apply, normalized_apply, map_add, map_mul,
      starRingEnd_self_apply]
    linear_combination dz D * conj w * hν
  rw [map_smul, map_smul, hf, hf, planeStructure_apply, inverseNormalized_right hμ,
    real_smul, real_smul]
  ring

theorem normalizing_isInvertible {a : ℂ} (ha : ‖a‖ < 1) {ε : ℝ} (hε : ε ≠ 0) :
    (ε⁻¹ • normalized a).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := ε • inverseNormalized a)
  · apply ContinuousLinearMap.ext
    intro w
    change ε⁻¹ • normalized a (ε • inverseNormalized a w) = w
    rw [map_smul, inverseNormalized_right ha, inv_smul_smul₀ hε]
  · apply ContinuousLinearMap.ext
    intro w
    change ε • inverseNormalized a (ε⁻¹ • normalized a w) = w
    rw [map_smul, inverseNormalized_left ha, smul_inv_smul₀ hε]

/-- A family of solutions on the unit disc, with derivatives uniformly close to the identity,
gives charts on a common neighbourhood in the initial coordinate. -/
theorem transport {T : Type*} [TopologicalSpace T] {t₀ : T}
    {μ ψ : T → ℂ → ℂ} {c a : ℂ} {ρ ε : ℝ}
    (ha : ‖a‖ < 1) (hε : 0 < ε)
    (hb : ∀ t, ∀ z ∈ ball c ρ, ‖μ t z‖ < 1)
    (hmaps : MapsTo (fun w => c + inverseNormalized a (ε • w)) (ball 0 1) (ball c ρ))
    (hreg : ∀ t, ContDiff ℝ 1 (ψ t))
    (hnear : ∀ t, ∀ w ∈ ball (0 : ℂ) 1,
      ‖fderiv ℝ (ψ t) w - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2)
    (hinv : ∀ t, ∀ w ∈ ball (0 : ℂ) 1, (fderiv ℝ (ψ t) w).IsInvertible)
    (heq : ∀ᶠ t in 𝓝 t₀, ∀ w ∈ ball (0 : ℂ) 1, dbar (fderiv ℝ (ψ t) w) =
      recenter a (μ t (c + inverseNormalized a (ε • w))) * dz (fderiv ℝ (ψ t) w))
    (hu : TendstoUniformlyOn ψ (ψ t₀) (𝓝 t₀) (ball 0 1))
    (hd : TendstoUniformlyOn (fun t => fderiv ℝ (ψ t)) (fderiv ℝ (ψ t₀)) (𝓝 t₀) (ball 0 1)) :
    ∃ V : Set ℂ, IsOpen V ∧ c ∈ V ∧ V ⊆ ball c ρ ∧
      ∃ es : T → OpenPartialHomeomorph ℂ ℂ,
        (∀ᶠ t in 𝓝 t₀, IntegratesOn (μ t) V (es t)) ∧
        TendstoUniformlyOn (fun t => ⇑(es t)) (es t₀) (𝓝 t₀) V ∧
        TendstoUniformlyOn (fun t => fderiv ℝ (es t)) (fderiv ℝ (es t₀)) (𝓝 t₀) V := by
  obtain ⟨L, hL⟩ := normalizing_isInvertible ha hε.ne'
  let A := (Homeomorph.subRight c).trans L.toHomeomorph
  let V := A ⁻¹' ball (0 : ℂ) 1
  have hA (z : ℂ) : A z = ε⁻¹ • normalized a (z - c) := by
    change (L : ℂ →L[ℝ] ℂ) (z - c) = _
    rw [hL]
    rfl
  have hAi (z : ℂ) : c + inverseNormalized a (ε • A z) = z := by
    rw [hA, smul_inv_smul₀ hε.ne', inverseNormalized_left ha, add_sub_cancel]
  have hAc : c ∈ V := by
    change A c ∈ ball (0 : ℂ) 1
    rw [hA, sub_self, map_zero, smul_zero]
    exact mem_ball_self one_pos
  have hsub : V ⊆ ball c ρ := fun z hz => by
    have h := hmaps (show A z ∈ ball (0 : ℂ) 1 from hz)
    simpa only [hAi] using h
  choose e he hes using fun t => chart_of_near_id (hreg t) (hnear t)
  let es := fun t => A.transOpenPartialHomeomorph (e t)
  have hesf (t : T) : ⇑(es t) = ψ t ∘ A := by
    rw [show es t = A.transOpenPartialHomeomorph (e t) from rfl,
      Homeomorph.transOpenPartialHomeomorph_apply, he]
  have hAd (z : ℂ) : HasFDerivAt A (L : ℂ →L[ℝ] ℂ) z :=
    L.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)
  have hder (t : T) (z : ℂ) :
      fderiv ℝ (es t) z = (fderiv ℝ (ψ t) (A z)).comp (L : ℂ →L[ℝ] ℂ) := by
    rw [hesf]
    exact (((hreg t).differentiable one_ne_zero (A z)).hasFDerivAt.comp z (hAd z)).fderiv
  refine ⟨V, isOpen_ball.preimage A.continuous, hAc, hsub, es, ?_, ?_, ?_⟩
  · filter_upwards [heq] with t ht
    refine ⟨?_, ?_, fun z hz => ?_, fun z hz v => ?_⟩
    · exact congrArg (fun s => A ⁻¹' s) (hes t)
    · rw [hesf]
      have hAreg : ContDiff ℝ 1 A :=
        L.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
      exact ((hreg t).comp hAreg).contDiffOn
    · rw [hder]
      exact (hinv t _ hz).comp ContinuousLinearMap.isInvertible_equiv
    · have h := ht (A z) hz
      rw [hAi] at h
      rw [hder, hL]
      exact intertwine (hb t z (hsub hz)) ha h ε⁻¹ v
  · simpa only [hesf] using hu.comp A
  · let B := (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip (L : ℂ →L[ℝ] ℂ)
    have hd' (t : T) : fderiv ℝ (es t) = B ∘ fderiv ℝ (ψ t) ∘ A := funext (hder t)
    simp only [hd']
    exact B.uniformContinuous.comp_tendstoUniformlyOn (hd.comp A)

end Teichmuller.ChartFamily
end
