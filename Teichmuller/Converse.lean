module

public import Teichmuller.Riemann

/-!
# A biholomorphism is an oriented conformal diffeomorphism

The complex derivative in a surface chart restricts to the real derivative.
Since the inverse change of marking already exists, this derivative is a
nonzero complex homothety. Its real determinant is the squared absolute
value of its multiplier. The metric scaling law then follows for arbitrary
Hermitian metrics on the two surfaces.
-/

@[expose] public noncomputable section

open scoped Manifold ContDiff
namespace Teichmuller

local notation "J" => 𝓘(ℝ, ℂ)
local notation "K" => 𝓘(ℂ, ℂ)

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace T] [ChartedSpace ℂ T] {f : SurfaceEquiv S T}

/-- The real differential of a holomorphic map acts by complex multiplication. -/
theorem surfaceDifferential_mul_of_holomorphic (hf : MDifferentiable K K f)
    (x : S) (z : ℂ) :
    surfaceDifferential f x z = z * surfaceDifferential f x 1 := by
  let d : ℂ →L[ℂ] ℂ := (tangentSpaceCastModel K (f x)) ∘L
    (mfderiv K K f x) ∘L (tangentSpaceCastModel K x).symm
  have hc : HasFDerivWithinAt (writtenInExtChartAt J J x f) d
      (Set.range J) ((extChartAt J x) x) := (hf x).hasMFDerivAt.2
  have hr := (f.mdifferentiable (by simp) x).hasMFDerivAt.2
  have hu : UniqueDiffWithinAt ℝ (Set.range J) ((extChartAt J x) x) :=
    (J).uniqueDiffOn _ (Set.mem_range_self ((chartAt ℂ x) x))
  have he : LinearMap.toContinuousLinearMap (surfaceDifferential f x) = d.restrictScalars ℝ :=
    hu.eq hr (hc.restrictScalars ℝ)
  change (LinearMap.toContinuousLinearMap (surfaceDifferential f x)) z =
    z * (LinearMap.toContinuousLinearMap (surfaceDifferential f x)) 1
  rw [he]
  change d z = z * d 1
  simpa only [smul_eq_mul, mul_one] using d.map_smul z (1 : ℂ)

/-- The derivative of a smooth change of marking is invertible. -/
theorem surfaceDifferential_one_ne_zero (f : SurfaceEquiv S T) (x : S) :
    surfaceDifferential f x 1 ≠ 0 := by
  intro h
  have hi := surfaceDifferential_symm_apply f x 1
  rw [h, map_zero] at hi
  exact zero_ne_one hi

theorem det_of_holomorphic (hf : MDifferentiable K K f) (x : S) :
    LinearMap.det (surfaceDifferential f x) = ‖surfaceDifferential f x 1‖ ^ 2 := by
  rw [det_eq_jacobian, Wirtinger.jacobian, LinearMap.coe_toContinuousLinearMap',
    surfaceDifferential_mul_of_holomorphic hf x Complex.I, Complex.I_mul_re, Complex.I_mul_im,
    mul_neg, sub_neg_eq_add, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

theorem positive_of_holomorphic (hf : MDifferentiable K K f) : Positive f := by
  intro x
  rw [det_of_holomorphic hf]
  exact pow_pos (norm_pos_iff.mpr (surfaceDifferential_one_ne_zero f x)) _

variable [IsManifold J ∞ S] [IsManifold J ∞ T]

theorem scales_of_holomorphic (hf : MDifferentiable K K f)
    {p : SmoothMetric S} {q : SmoothMetric T} (hp : Hermitian p) (hq : Hermitian q) :
    Scales f p q := by
  have aux : ∀ x : S, ∃ c : ℝ, 0 < c ∧ ∀ v : TangentSpace J x,
      q.val (tangentMap J J f ⟨x, v⟩) = c * p.val ⟨x, v⟩ := by
    intro x
    obtain ⟨a, ha, ea⟩ := hp x
    obtain ⟨b, hb, eb⟩ := hq (f x)
    refine ⟨b * ‖surfaceDifferential f x 1‖ ^ 2 / a, div_pos (mul_pos hb
      (pow_pos (norm_pos_iff.mpr (surfaceDifferential_one_ne_zero f x)) _)) ha, fun v => ?_⟩
    let z := tangentSpaceCastModel J x v
    change q.val ⟨f x, (tangentSpaceCastModel J (f x)).symm (surfaceDifferential f x z)⟩ =
      _ * p.val ⟨x, (tangentSpaceCastModel J x).symm z⟩
    rw [ea, eb, surfaceDifferential_mul_of_holomorphic hf x z, norm_mul, mul_pow,
      ← mul_assoc (_ / a) a, div_mul_cancel₀ _ ha.ne']
    ring
  exact ⟨fun x => (aux x).choose, fun x => (aux x).choose_spec.1,
    fun v => (aux v.1).choose_spec.2 v.2⟩

variable {g n : ℕ}

/-- Biholomorphic labelled curves agree as metric presentations. -/
theorem LabelledCurve.matches_of_bihol {X Y : LabelledCurve g n} (h : X.Bihol Y) :
    ∃ f : SurfaceEquiv X.space Y.space, Matches f X.data Y.data := by
  obtain ⟨f, hf, _, hlabels⟩ := h
  exact ⟨f, positive_of_holomorphic hf,
    scales_of_holomorphic hf X.surface.hermitian Y.surface.hermitian, hlabels⟩

theorem LabelledCurve.bihol_iff_matches (X Y : LabelledCurve g n) :
    X.Bihol Y ↔ ∃ f : SurfaceEquiv X.space Y.space, Matches f X.data Y.data :=
  ⟨matches_of_bihol, fun ⟨_, h⟩ => bihol_of_matches h⟩

end Teichmuller
end
