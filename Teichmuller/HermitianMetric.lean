module

public import Teichmuller.Riemann

/-!
# A Hermitian metric from the complex atlas

Given any smooth real squared norm q, the squared norm v ↦ q(v) + q(iv)
is smooth and Hermitian. The local expressions for multiplication by i
agree because tangent coordinate changes are complex linear.
-/

@[expose] public noncomputable section

open scoped Manifold ContDiff Topology
open Complex
namespace Teichmuller
local notation "J" => 𝓘(ℝ, ℂ)
local notation "K" => 𝓘(ℂ, ℂ)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold J ∞ S] [IsManifold K ∞ S]

/-- A quarter turn in a complex tangent coordinate. -/
def quarter : ℂ →L[ℝ] ℂ := I • ContinuousLinearMap.id ℝ ℂ

/-- Multiplication by i on the real tangent bundle. -/
def rotateTangent (v : TangentBundle J S) : TangentBundle J S :=
  ⟨v.1, (tangentSpaceCastModel J v.1).symm (quarter (tangentSpaceCastModel J v.1 v.2))⟩

/-- The real tangent transition map comes from its complex counterpart. -/
theorem tangent_change_complex {x y : S} (hy : y ∈ (chartAt ℂ x).source) :
    tangentCoordChange J y x y = (tangentCoordChange K y x y).restrictScalars ℝ := by
  have jr : y ∈ (extChartAt J y).source ∩ (extChartAt J x).source := by
    rw [extChartAt_source, extChartAt_source]
    exact ⟨mem_chart_source _ _, hy⟩
  have jc : y ∈ (extChartAt K y).source ∩ (extChartAt K x).source := by
    rw [extChartAt_source, extChartAt_source]
    exact ⟨mem_chart_source _ _, hy⟩
  have hu : UniqueDiffWithinAt ℝ (Set.range J) (extChartAt J y y) :=
    (J).uniqueDiffOn _ (Set.mem_range_self ((chartAt ℂ y) y))
  exact hu.eq (hasFDerivWithinAt_tangentCoordChange jr)
    ((hasFDerivWithinAt_tangentCoordChange jc).restrictScalars ℝ)

theorem rotateTangent_smooth :
    ContMDiff ((J).prod J) ((J).prod J) ∞ (rotateTangent (S := S)) := by
  intro v
  have hd : ContMDiffAt ((J).prod J) ((J).prod J) ∞ id v := contMDiffAt_id
  rw [Bundle.contMDiffAt_totalSpace_iff] at hd ⊢
  refine ⟨hd.1, ?_⟩
  apply (quarter.contDiff.contMDiff.contMDiffAt.comp v hd.2).congr_of_eventuallyEq
  filter_upwards [hd.1.continuousAt.preimage_mem_nhds
    (chart_source_mem_nhds ℂ v.1)] with p hp
  change tangentCoordChange J p.1 v.1 p.1 (I * tangentSpaceCastModel J p.1 p.2) =
    I * (tangentCoordChange J p.1 v.1 p.1 (tangentSpaceCastModel J p.1 p.2))
  rw [tangent_change_complex (x := v.1) (y := p.1) hp]
  exact (tangentCoordChange K p.1 v.1 p.1).map_smul I _

/-- Averaging over a quarter turn produces a metric invariant under rotations. -/
def hermitianize (q : SmoothMetric S) : SmoothMetric S := by
  have hs : ContMDiff ((J).prod J) 𝓘(ℝ, ℝ) ∞
      (fun v => q.val v + q.val (rotateTangent v)) :=
    q.property.1.add (q.property.1.comp rotateTangent_smooth)
  refine ⟨⟨_, hs.continuous⟩, hs, ?_, ?_⟩
  · intro x
    obtain ⟨b, hb⟩ := q.property.2.1 x
    let L := (tangentSpaceCastModel J x).symm.toLinearEquiv.toLinearMap.comp
      (quarter.toLinearMap.comp (tangentSpaceCastModel J x).toLinearEquiv.toLinearMap)
    refine ⟨b + b.compl₁₂ L L, fun v => ?_⟩
    exact congrArg₂ (· + ·) (hb v) (hb (L v))
  · intro x v hv
    apply add_pos_of_pos_of_nonneg (q.property.2.2 x v hv)
    generalize (rotateTangent (S := S) ⟨x,v⟩) = p
    by_cases h : p.2 = 0
    · obtain ⟨b, hb⟩ := q.property.2.1 p.1
      change 0 ≤ q.val ⟨p.1, p.2⟩
      rw [hb, h, map_zero]
    · exact (q.property.2.2 p.1 p.2 h).le

private theorem symmetrize_diag (b : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ) (z : ℂ) :
    b z z + b (I * z) (I * z) = (b 1 1 + b I I) * ‖z‖ ^ 2 := by
  have hz : z.re • (1 : ℂ) + z.im • I = z := by simp only [real_smul, mul_one, re_add_im]
  have hi : (-z.im) • (1 : ℂ) + z.re • I = I * z := by
    apply Complex.ext <;> simp [real_smul]
  rw [← normSq_eq_norm_sq, normSq_apply]
  conv_lhs => lhs; rw [← hz]
  conv_lhs => rhs; rw [← hi]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem hermitianize_spec (q : SmoothMetric S) : Hermitian (hermitianize q) := by
  intro x
  let E := (tangentSpaceCastModel J x).symm
  obtain ⟨b, hb⟩ := q.property.2.1 x
  have hp (z : ℂ) (hz : z ≠ 0) : 0 < q.val ⟨x, E z⟩ :=
    q.property.2.2 x _ (fun h => hz (E.injective (h.trans (map_zero E).symm)))
  refine ⟨_, add_pos (hp 1 one_ne_zero) (hp I I_ne_zero), fun z => ?_⟩
  change q.val ⟨x, E z⟩ + q.val ⟨x, E (I * z)⟩ =
      (q.val ⟨x, E 1⟩ + q.val ⟨x, E I⟩) * ‖z‖ ^ 2
  rw [hb, hb, hb, hb]
  exact symmetrize_diag (b.compl₁₂ E.toLinearEquiv.toLinearMap E.toLinearEquiv.toLinearMap) z

/-- The additional compatible metric in `RiemannSurface` is always available. -/
theorem exists_hermitian_metric (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold J ∞ S] [IsManifold K ∞ S] [T2Space S] [CompactSpace S] :
    ∃ q : SmoothMetric S, Hermitian q := by
  obtain ⟨q, hq⟩ := metrics_nonempty S
  exact ⟨_, hermitianize_spec (S := S) ⟨q, hq⟩⟩

def Reference.asRiemannSurface {g : ℕ} (R : Reference g) : RiemannSurface g :=
  ⟨R, (exists_hermitian_metric R.carrier).choose, (exists_hermitian_metric R.carrier).choose_spec⟩

@[simp] theorem Reference.asRiemannSurface_ref {g : ℕ} (R : Reference g) :
    R.asRiemannSurface.ref = R := rfl

/-- The surface classification input does not need any choice of Hermitian metrics. -/
theorem hasMarkings_iff_reference {g : ℕ} (R : Reference g) :
    HasMarkings R ↔ ∀ T : Reference g, ∃ f : SurfaceEquiv R.carrier T.carrier, Positive f :=
  ⟨fun h T => h T.asRiemannSurface, fun h X => h X.ref⟩

/-- Restrict the scalars of every chart transition from ℂ to ℝ. -/
theorem real_manifold_of_complex (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold K ∞ M] : IsManifold J ∞ M := by
  apply isManifold_of_contDiffOn
  intro e f he hf
  have h := ((contDiffGroupoid ∞ K).compatible he hf).1
  change ContDiffOn ℂ ∞ ((K) ∘ (e.symm.trans f) ∘ (K).symm)
    ((K).symm ⁻¹' (e.symm.trans f).source ∩ Set.range K) at h
  exact h.restrict_scalars ℝ

/-- A compact complex curve of the prescribed topological genus supplies
the reference surface, including its real smooth structure. -/
def Reference.ofComplex (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold K ∞ M] {g : ℕ}
    (h : ∃ s : M, Nonempty
      (Additive (Group.Abelianization (FundamentalGroup M s)) ≃+ (Fin (2 * g) → ℤ))) :
    Reference g :=
  @Reference.mk g M inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance (real_manifold_of_complex M) h

end Teichmuller
end
