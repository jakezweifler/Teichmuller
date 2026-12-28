module

public import Teichmuller.ReferenceCover
public import Teichmuller.MetricQuotient
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# The Riemann sphere as a reference surface

Use reciprocal coordinates on the one-point compactification of ℂ. The
intersection of the two coordinate patches is a punctured complex plane.
Complex conjugation gives a reflection fixing the real axis and infinity.
-/

@[expose] public noncomputable section
open Set Filter Complex
open scoped Manifold Topology ContDiff ComplexConjugate
namespace Teichmuller
namespace RiemannSphere

local notation "S" => OnePoint ℂ
local notation "J" => 𝓘(ℝ, ℂ)

/-- The finite coordinate. -/
def finiteChart : OpenPartialHomeomorph S ℂ where
  source := {OnePoint.infty}ᶜ
  target := univ
  toFun p := p.elim 0 id
  invFun := OnePoint.some
  map_source' _ _ := trivial
  map_target' z _ := OnePoint.coe_ne_infty z
  left_inv' := by
    intro p hp
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hp
    rfl
  right_inv' _ _ := rfl
  open_source := OnePoint.isClosed_infty.isOpen_compl
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro p hp
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hp
    apply ContinuousAt.continuousWithinAt
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_id
  continuousOn_invFun := OnePoint.continuous_coe.continuousOn

/-- Reciprocal parametrization, including its value at zero. -/
def reciprocal (z : ℂ) : S := if z = 0 then OnePoint.infty else ↑(z⁻¹)

theorem continuous_reciprocal : Continuous reciprocal := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    rw [continuousAt_iff_punctured_nhds, show reciprocal 0 = OnePoint.infty by simp [reciprocal]]
    have h : Tendsto (OnePoint.some : ℂ → S) (Bornology.cobounded ℂ) (𝓝 OnePoint.infty) := by
      rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    refine (h.comp tendsto_inv₀_nhdsNE_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (ite_eq_right (show z ≠ 0 from hz)).symm
  · have h : ContinuousAt (fun w : ℂ ↦ OnePoint.some (w⁻¹)) z :=
      OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
    refine h.congr ?_
    filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hz] with w hw
    exact (ite_eq_right (show w ≠ 0 from hw)).symm

/-- The coordinate at infinity. -/
def infinityChart : OpenPartialHomeomorph S ℂ where
  source := {OnePoint.some (0 : ℂ)}ᶜ
  target := univ
  toFun p := p.elim 0 Inv.inv
  invFun := reciprocal
  map_source' _ _ := trivial
  map_target' z _ := by
    change reciprocal z ≠ OnePoint.some 0
    by_cases h : z = 0 <;> simp [reciprocal, h]
  left_inv' := by
    apply OnePoint.rec
    · simp [reciprocal]
    · intro z hz
      have h : z ≠ 0 := fun e ↦ hz (congrArg OnePoint.some e)
      simp [reciprocal, h]
  right_inv' := by
    intro z _
    by_cases h : z = 0 <;> simp [reciprocal, h]
  open_source := isClosed_singleton.isOpen_compl
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    induction p using OnePoint.rec with
    | infty =>
      rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact,
        ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    | coe z =>
      have h : z ≠ 0 := fun e ↦ hp (congrArg OnePoint.some e)
      exact OnePoint.continuousAt_coe.mpr (continuousAt_inv₀ h)
  continuousOn_invFun := continuous_reciprocal.continuousOn

private theorem simplyConnected_chart {e : OpenPartialHomeomorph S ℂ} (he : e.target = univ) :
    IsSimplyConnected e.source := by
  let : SimplyConnectedSpace e.target := by
    rw [he]
    exact (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace
  exact e.toHomeomorphSourceTarget.toHomotopyEquiv.simplyConnectedSpace

/-- Simple connectedness follows from the two planar patches. -/
theorem simplyConnected : SimplyConnectedSpace S := by
  apply simplyConnectedSpace_of_two_opens finiteChart.open_source infinityChart.open_source _
    (simplyConnected_chart rfl) (simplyConnected_chart rfl)
  · have hi : finiteChart.source ∩ infinityChart.source =
        OnePoint.some '' ({0}ᶜ : Set ℂ) := by
      ext p
      induction p using OnePoint.rec with
      | infty => simp [finiteChart]
      | coe z => simp [finiteChart, infinityChart]
    rw [hi]
    exact (isPathConnected_compl_singleton_of_one_lt_rank
      (rank_real_complex ▸ Nat.one_lt_ofNat) 0).image OnePoint.continuous_coe
  · apply eq_univ_of_forall
    apply OnePoint.rec
    · exact .inr (OnePoint.infty_ne_coe 0)
    · exact fun z ↦ .inl (OnePoint.coe_ne_infty z)

/-- Prefer the finite chart at every finite point. -/
abbrev charts : ChartedSpace ℂ S where
  atlas := {finiteChart, infinityChart}
  chartAt p := p.elim infinityChart (fun _ ↦ finiteChart)
  mem_chart_source := by
    apply OnePoint.rec
    · exact OnePoint.infty_ne_coe 0
    · exact fun z ↦ OnePoint.coe_ne_infty z
  chart_mem_atlas := by
    apply OnePoint.rec
    · exact .inr rfl
    · exact fun _ ↦ .inl rfl

attribute [local instance] charts

private theorem transition {e f : OpenPartialHomeomorph S ℂ}
    (he : e ∈ atlas ℂ S) (hf : f ∈ atlas ℂ S) :
    ContDiffOn ℂ ∞ (f ∘ e.symm) (e.symm.trans f).source := by
  have same (a : OpenPartialHomeomorph S ℂ) :
      ContDiffOn ℂ ∞ (a ∘ a.symm) (a.symm.trans a).source :=
    contDiffOn_id.congr fun _ hz ↦ a.right_inv hz.1
  rcases he with rfl | he <;> rcases hf with rfl | hf
  · exact same _
  · change f = infinityChart at hf
    subst f
    exact (contDiffOn_inv ℂ).mono fun z hz h ↦ hz.2 (congrArg OnePoint.some h)
  · change e = infinityChart at he
    subst e
    have aux (z) (hz : z ∈ (infinityChart.symm.trans finiteChart).source) : z ≠ 0 := by
      intro h
      apply hz.2
      change reciprocal z = OnePoint.infty
      simp [reciprocal, h]
    refine ((contDiffOn_inv ℂ).mono aux).congr ?_
    intro z hz
    change (reciprocal z).elim 0 id = z⁻¹
    simp [reciprocal, aux z hz]
  · change e = infinityChart at he
    change f = infinityChart at hf
    subst e f
    exact same _

theorem complexAtlas : IsManifold 𝓘(ℂ, ℂ) ∞ S := by
  apply isManifold_of_contDiffOn
  exact fun _ _ he hf ↦ (transition he hf).mono fun _ hz ↦ hz.1

theorem realAtlas : IsManifold J ∞ S := by
  apply isManifold_of_contDiffOn
  exact fun _ _ he hf ↦ ((transition he hf).restrict_scalars ℝ).mono fun _ hz ↦ hz.1

private theorem reflection_chart (x : S) :
    chartAt ℂ (OnePoint.map conj x) ∘ OnePoint.map conj ∘ (chartAt ℂ x).symm = conj := by
  induction x using OnePoint.rec with
  | infty =>
    funext z
    change (OnePoint.map conj (reciprocal z)).elim 0 Inv.inv = conj z
    by_cases h : z = 0 <;> simp [reciprocal, h]
  | coe z => rfl

theorem contMDiff_reflection : ContMDiff J J ∞ (OnePoint.map (conj : ℂ → ℂ)) := by
  intro x
  apply contMDiffAt_iff.mpr
  refine ⟨conjCLE.toHomeomorph.onePointCongr.continuous.continuousAt, ?_⟩
  change ContDiffWithinAt ℝ ∞ (chartAt ℂ (OnePoint.map conj x) ∘ OnePoint.map conj ∘
    (chartAt ℂ x).symm) (range J) (chartAt ℂ x x)
  rw [reflection_chart]
  exact conjCLE.contDiff.contDiffAt.contDiffWithinAt

/-- Reflection in the extended real axis. -/
def reflection : SurfaceDiff S where
  toEquiv := conjCLE.toHomeomorph.onePointCongr.toEquiv
  contMDiff_toFun := contMDiff_reflection
  contMDiff_invFun := contMDiff_reflection

theorem det_reflection (x : S) :
    LinearMap.det (surfaceDifferential reflection x) = -1 := by
  have hf := reflection.mdifferentiable (by simp) x
  unfold surfaceDifferential
  rw [hf.mfderiv, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  change LinearMap.det (fderiv ℝ (chartAt ℂ (OnePoint.map conj x) ∘ OnePoint.map conj ∘
    (chartAt ℂ x).symm) (chartAt ℂ x x)).toLinearMap = -1
  rw [reflection_chart, show (conj : ℂ → ℂ) = ⇑conjCLE by rfl, conjCLE.hasFDerivAt.fderiv]
  exact det_conjLIE

/-- The Riemann sphere has genus zero as measured by the abelianization of π₁. -/
def reference : Reference 0 where
  carrier := S
  charts := charts
  complex := complexAtlas
  smooth := realAtlas
  genus := by
    let := simplyConnected
    let : Unique (FundamentalGroup S OnePoint.infty) := uniqueOfSubsingleton 1
    refine ⟨OnePoint.infty, ⟨?_⟩⟩
    rw [Nat.mul_zero]
    exact AddEquiv.ofUnique

end RiemannSphere

/-- Genus zero has a compact connected reference surface with a reflection. -/
theorem reference_exists_zero :
    ∃ R : Reference 0, ∃ (r : SurfaceDiff R.carrier) (x : R.carrier),
      LinearMap.det (surfaceDifferential r x) < 0 := by
  refine ⟨RiemannSphere.reference, RiemannSphere.reflection, OnePoint.infty, ?_⟩
  exact (RiemannSphere.det_reflection _).trans_lt neg_one_lt_zero

end Teichmuller
end
