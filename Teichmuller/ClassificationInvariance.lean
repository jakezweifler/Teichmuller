module

public import Teichmuller.TopologicalModels
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Planar invariance of domain

An injective map on a closed disk takes the centre to an interior point of
its image. To see this, deform the difference with a nearby omitted value
to an odd map on the boundary. A nonvanishing extension would have a
continuous logarithm whose difference at antipodes is constant.
-/

@[expose] public noncomputable section
open Topology Metric Filter Set
namespace Teichmuller.SurfaceModels

local notation "D" => Disc

/-- Origin in the model disk. -/
def centre : D := ⟨0, by simp⟩

/-- Inclusion of the boundary circle. -/
def rim (z : Circle) : D :=
  ⟨z, by simp [mem_closedBall, Circle.norm_coe]⟩

/-- An odd map of the circle cannot extend over the disk while omitting zero. -/
theorem odd_boundary_has_zero (f : D → ℂ) (hf : Continuous f)
    (ho : ∀ z : Circle, f (rim (-z)) = - f (rim z)) :
    ∃ x, f x = 0 := by
  by_contra! hn
  let : ContractibleSpace D :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let : LocallyPathConnectedSpace D :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let F : C(D, ℂ) := ⟨f, hf⟩
  obtain ⟨g, ⟨_, hg⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    F (a₀ := centre) (Complex.exp_log (hn centre)) hn
  have hex (z : Circle) : Complex.exp (g (rim z)) = f (rim z) :=
    congrFun hg _
  let h (z : Circle) := g (rim (-z)) - g (rim z)
  have hc : Continuous rim := Continuous.subtype_mk continuous_subtypeVal _
  have hh : Continuous h :=
    (g.continuous.comp (hc.comp continuous_neg)).sub (g.continuous.comp hc)
  have he (z : Circle) : Complex.exp (h z) = -1 := by
    unfold h
    rw [Complex.exp_sub, hex, hex, ho, neg_div,
      div_self (hn _)]
  have hconst := Complex.isCoveringMap_exp.const_of_comp hh
    (fun x y => Subtype.ext ((he x).trans (he y).symm)) 1 (-1)
  have heq : h 1 = 0 := by
    have heq : h 1 = -h 1 := by
      conv => lhs; rw [hconst]
      simp [h]
    exact CharZero.neg_eq_self_iff.mp heq.symm
  have habs := he 1
  rw [heq, Complex.exp_zero] at habs
  norm_num at habs

private def cut (z : D) := min (0 : ℝ) (1 - 2 * ‖z.val‖)

private theorem cut_continuous : Continuous cut := by unfold cut; fun_prop

private def antipode (z : D) : D := by
  refine ⟨cut z • z.val, ?_⟩
  have hz : ‖z.val‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using z.property
  have hu : ‖cut z‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨le_min (by norm_num) (by linarith), (min_le_left _ _).trans (by norm_num)⟩
  rw [mem_closedBall, dist_zero_right, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans hz

/-- The image of an embedded disk contains a neighbourhood of its centre.
The coefficient `cut` vanishes on the inner half-disk and is `-1` on
the boundary. Thus zeros of `g` give preimages in the inner half-disk.
Compactness excludes such zeros in the outer annulus uniformly for
the parameter `y` close to the image of the centre. -/
theorem centre_mem_nhds_image (f : D → ℂ) (hf : Continuous f)
    (hi : Function.Injective f) : range f ∈ 𝓝 (f centre) := by
  let g (y : ℂ) (z : D) := f z - f (antipode z) - (1 + cut z) • (y - f centre)
  have ha : Continuous antipode :=
    Continuous.subtype_mk (cut_continuous.smul continuous_subtypeVal) _
  have hc : Continuous (fun p : ℂ × D => g p.1 p.2) := by
    unfold g
    have := cut_continuous
    fun_prop
  have hb (z : Circle) : cut (rim z) = -1 := by
    norm_num [cut, rim, Circle.norm_coe]
  have hop (z : Circle) : antipode (rim z) = rim (-z) := by
    apply Subtype.ext
    change cut (rim z) • (z : ℂ) = ((-z : Circle) : ℂ)
    rw [hb, neg_one_smul]
    rfl
  have hodd (y : ℂ) (z : Circle) : g y (rim (-z)) = -g y (rim z) := by
    simp [g, hb, hop]
  let K := {z : D | (1 : ℝ) / 2 ≤ ‖z.val‖}
  have hk : IsCompact K :=
    (isClosed_le continuous_const continuous_subtypeVal.norm).isCompact
  have hne : ∀ᶠ y in 𝓝 (f centre), ∀ z ∈ K, g y z ≠ 0 := by
    apply hk.eventually_forall_of_forall_eventually
    intro z hz
    apply hc.continuousAt.eventually_ne
    change g (f centre) z ≠ 0
    simp only [g, sub_self, smul_zero, sub_zero, sub_ne_zero]
    apply hi.ne
    intro heq
    have hs : (1 - cut z) • z.val = 0 := by
      rw [sub_smul, one_smul]
      exact sub_eq_zero.mpr (congrArg Subtype.val heq)
    have hu : cut z ≤ 0 := min_le_left _ _
    have hv := (smul_eq_zero.mp hs).resolve_left (by linarith)
    change (1 : ℝ) / 2 ≤ ‖z.val‖ at hz
    rw [hv, norm_zero] at hz
    norm_num at hz
  filter_upwards [hne] with y hy
  obtain ⟨z, hz⟩ := odd_boundary_has_zero (g y)
    (hc.comp (continuous_const.prodMk continuous_id)) (hodd y)
  have hlo : ‖z.val‖ < (1 : ℝ) / 2 := lt_of_not_ge (fun h => hy z h hz)
  have hcut : cut z = 0 := min_eq_left (by linarith)
  have hant : antipode z = centre := Subtype.ext (show cut z • z.val = 0 by rw [hcut, zero_smul])
  refine ⟨z, ?_⟩
  simpa [g, hant, hcut, sub_eq_zero] using hz

/-- Planar invariance of domain for open subsets of the complex numbers. -/
theorem complex_invariance (f : ℂ → ℂ) (U : Set ℂ) (ho : IsOpen U)
    (hc : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let a (z : D) := x + r • z.val
  have ha (z : D) : a z ∈ U := by
    apply hs
    have hz : ‖z.val‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using z.property
    rw [mem_closedBall, dist_eq_norm]
    unfold a
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hz
  have hci : Continuous (f ∘ a) := hc.comp_continuous (by unfold a; fun_prop) ha
  have hii : Function.Injective (f ∘ a) := by
    intro z w he
    apply Subtype.ext
    apply smul_right_injective ℂ hr.ne'
    exact add_left_cancel (hi (ha z) (ha w) he)
  have hmem := centre_mem_nhds_image (f ∘ a) hci hii
  have he : (f ∘ a) centre = f x := by simp [a, centre]
  rw [he] at hmem
  apply mem_of_superset hmem
  rintro _ ⟨z, rfl⟩
  exact ⟨a z, ha z, rfl⟩

/-- The invariance hypothesis in the topological classification argument. -/
theorem planarInvariance : Invariance := by
  intro f U ho hc hi
  let e : Plane ≃ₜ ℂ :=
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Plane) (F := ℂ)
      (by simp [Plane])).toHomeomorph
  let V := e.symm ⁻¹' U
  let F := e ∘ f ∘ e.symm
  have hF : ContinuousOn F V := e.continuous.comp_continuousOn
    (hc.comp e.symm.continuous.continuousOn (mapsTo_preimage _ _))
  have hI : InjOn F V := fun _ hx _ hy he =>
    e.symm.injective (hi hx hy (e.injective he))
  have heq : e ⁻¹' (F '' V) = f '' U := by
    ext z
    constructor
    · rintro ⟨y, hy, hz⟩
      exact ⟨e.symm y, hy, e.injective hz⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨e y, ?_, ?_⟩
      · change e.symm (e y) ∈ U
        rwa [e.symm_apply_apply]
      · simp [F]
  rw [← heq]
  exact (complex_invariance F V (ho.preimage e.symm.continuous) hF hI).preimage e.continuous

end Teichmuller.SurfaceModels
end
