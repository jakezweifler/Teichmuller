module

public import Teichmuller.ClassificationWinding
public import Teichmuller.ClassificationAntipodal
public import ClassificationOfSurfaces.LeanEval.ChallengeDeps
import Mathlib.Analysis.Complex.Tietze

/-!
# Two-torsion on the closed nonorientable polygon

In the abelianized fundamental group, twice the sum of the jumps across
the crosscaps telescopes to zero. To show the sum is nonzero, map to the
antipodal quotient of punctured three-space. The first pair of edges
traverses opposite semicircles, and every other edge maps to a single point.
-/

@[expose] public noncomputable section
open Set Topology
open scoped unitInterval
namespace Teichmuller.SurfaceModels.Crosscaps

open Polygon LeanEval.Topology.ClassificationOfSurfaces

variable {p : ℕ}

local instance diskContractible : ContractibleSpace Disc :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩

abbrev Model (p : ℕ) := Quot (NonOrientableRel p 0)

private def q (p : ℕ) : C(Disc, Model p) :=
  ⟨Quot.mk _, isQuotientMap_quot_mk.continuous⟩

private theorem quotient (p : ℕ) : IsQuotientMap (q p) := isQuotientMap_quot_mk

local instance modelPathConnected (p : ℕ) : PathConnectedSpace (Model p) :=
  (quotient p).surjective.pathConnectedSpace (q p).continuous

private def a (i : Fin p) (t : I) : Disc := boundary ((2 * i + t) / (2 * p))
private def b (i : Fin p) (t : I) : Disc := boundary ((2 * i + 1 + t) / (2 * p))

private theorem identify (i : Fin p) (t : I) : q p (a i t) = q p (b i t) := by
  have h := NonOrientableRel.a (n := 0) t i
  push_cast at h
  simpa only [a, b, Complex.ClosedUnitDisc.bdyPtOfReal, boundary, Nat.cast_zero, mul_zero,
    add_zero] using (show q p _ = q p _ from Quot.sound h)

private def g (i : Fin p) : LoopGroup (q p centre) :=
  jump (q p) centre (a i 0) (b i 0) (identify i 0)

private theorem g_eq (i : Fin p) :
    jump (q p) centre (a i 1) (b i 1) (identify i 1) = g i := by
  have hc : Continuous boundary := Continuous.subtype_mk
    (continuous_subtypeVal.comp Real.continuous_fourierChar) _
  apply jump_eq_along (q p) centre (a i) (b i) _ _ (identify i)
  · unfold a; fun_prop
  · unfold b; fun_prop

private theorem end_boundary : boundary 1 = boundary 0 := by
  apply Subtype.ext
  simp [boundary, Real.fourierChar_apply', Circle.exp_two_pi]

private theorem twice_eq_zero (hp : 1 ≤ p) :
    (∑ i : Fin p, g i) + (∑ i : Fin p, g i) = 0 := by
  let r := PathConnectedSpace.somePath (q p centre)
  let φ := AddMonoidHom.id (LoopGroup (q p centre))
  let w := potential r φ (q p) centre
  let v (k : ℕ) := w (boundary ((2 * k) / (2 * p)))
  have aux (i : Fin p) : g i + g i = v i - v (i.val + 1) := by
    have h₀ : g i = w (a i 0) - w (b i 0) := jump_eq (q p) centre r φ _ _ (identify i 0)
    have h₁ : g i = w (a i 1) - w (b i 1) := by
      rw [← g_eq i]
      exact jump_eq (q p) centre r φ _ _ (identify i 1)
    have ha : w (a i 0) = v i := by simp [a, v]
    have hb : w (b i 1) = v (i.val + 1) := by
      simp only [b, v, Nat.cast_add, Nat.cast_one, show ((1 : I) : ℝ) = 1 from rfl]
      congr 3
      ring
    have hc : b i 0 = a i 1 := by simp [a, b]
    rw [ha, hc] at h₀
    rw [hb] at h₁
    exact (congrArg₂ (· + ·) h₀ h₁).trans (by abel)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have he : v p = v 0 := by
    unfold v
    rw [div_self (by positivity), end_boundary]
    simp
  rw [← Finset.sum_add_distrib]
  simp_rw [aux]
  rw [Fin.sum_univ_eq_sum_range (fun n => v n - v (n + 1)), Finset.sum_range_sub', he, sub_self]

private theorem boundary_surjective (z : Disc) (hz : ‖z.val‖ = 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, z = boundary t := by
  let c : Circle := ⟨z.val, by
    change z.val ∈ Metric.sphere (0 : ℂ) 1
    simpa only [Metric.mem_sphere, dist_zero_right] using hz⟩
  let e := AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 by norm_num)
  let t := AddCircle.equivIco (1 : ℝ) 0 (e.symm c)
  have ht : t.val ∈ Ico (0 : ℝ) 1 := by simpa only [zero_add] using t.property
  refine ⟨t.val, Ico_subset_Icc_self ht, ?_⟩
  have he : e (t.val : AddCircle (1 : ℝ)) = c := by
    unfold t
    rw [AddCircle.coe_equivIco, e.apply_symm_apply]
  unfold e at he
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one] at he
  exact Subtype.ext (congrArg (fun x : Circle => (x : ℂ)) he.symm)

private def trace (p : ℕ) (t : ℝ) : ℂ :=
  Circle.exp (Real.pi * min 2 (2 * p * t))

private theorem trace_end (hp : 1 ≤ p) : trace p 0 = trace p 1 := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  unfold trace
  rw [mul_zero, min_eq_right (by norm_num), mul_zero, Circle.exp_zero, mul_one,
    min_eq_left (by linarith), mul_comm Real.pi, Circle.exp_two_pi]

private theorem trace_extension (hp : 1 ≤ p) :
    ∃ F : C(Disc, Antipodal.Punctured), ∀ u, 0 ≤ u → u ≤ 2 * (p : ℝ) →
      (F (boundary (u / (2 * p)))).val =
        ((Circle.exp (Real.pi * min 2 u) : ℂ), (0 : ℝ)) := by
  have ht : Continuous (trace p) := by unfold trace; fun_prop
  obtain ⟨F, hF⟩ := boundary_extension _ ht (trace_end hp)
  have hne (z : Disc) : (F z, 1 - ‖z.val‖) ≠ ((0, 0) : ℂ × ℝ) := by
    intro he
    have h₁ : F z = 0 := congrArg Prod.fst he
    have h₂ : 1 - ‖z.val‖ = 0 := congrArg Prod.snd he
    obtain ⟨t, ht, rfl⟩ := boundary_surjective z (sub_eq_zero.mp h₂).symm
    rw [hF t ht] at h₁
    exact (Circle.coe_ne_zero _) h₁
  let L : C(Disc, Antipodal.Punctured) :=
    ⟨fun z => ⟨_, hne z⟩, Continuous.subtype_mk
      (F.continuous.prodMk (continuous_const.sub continuous_subtypeVal.norm)) _⟩
  refine ⟨L, fun u hu hu' => ?_⟩
  have hp' : 0 < (2 : ℝ) * p := by
    have : (0 : ℝ) < p := by exact_mod_cast hp
    positivity
  have hm : u / (2 * p) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hu hp'.le, (div_le_one hp').mpr hu'⟩
  apply Prod.ext
  · change F (boundary _) = _
    rw [hF _ hm]
    unfold trace
    rw [mul_div_cancel₀ _ hp'.ne']
  · exact sub_eq_zero.mpr (Circle.norm_coe _).symm

private def sign (i : Fin p) : ℤˣ := if i.val = 0 then -1 else 1

private theorem sign_map (hp : 1 ≤ p) :
    ∃ F : C(Disc, Antipodal.Punctured), ∀ (i : Fin p) (t : I),
      (F (a i t)).val = (sign i : ℤ) • (F (b i t)).val := by
  obtain ⟨F, hF⟩ := trace_extension hp
  refine ⟨F, fun i t => ?_⟩
  have ⟨ht₀, ht₁⟩ := t.property
  have hi : (i : ℝ) + 1 ≤ p := by exact_mod_cast i.isLt
  unfold a b
  rw [hF _ (by positivity) (by linarith), hF _ (by positivity) (by linarith)]
  by_cases h : i.val = 0
  · have he : (Circle.exp Real.pi : ℂ) = -1 := by
      rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    simp only [sign, h, Nat.cast_zero, mul_zero, zero_add]
    rw [min_eq_right (by linarith), min_eq_right (by linarith), mul_add, mul_one,
      Circle.exp_add, Circle.coe_mul, he]
    simp
  · have hhi : 1 ≤ (i : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    rw [min_eq_left (by linarith), min_eq_left (by linarith)]
    simp [sign, h]

private theorem sign_factors {F : C(Disc, Antipodal.Punctured)}
    (hF : ∀ (i : Fin p) (t : I), (F (a i t)).val = (sign i : ℤ) • (F (b i t)).val)
    (x y : Disc) (h : q p x = q p y) :
    ∃ s : ℤˣ, (F x).val = (s : ℤ) • (F y).val := by
  replace h := Quot.eqvGen_exact (r := NonOrientableRel p 0) h
  induction h with
  | rel u v huv =>
    cases huv with
    | a t i =>
      refine ⟨sign i, ?_⟩
      simpa only [a, b, Complex.ClosedUnitDisc.bdyPtOfReal, boundary, Nat.cast_zero,
        mul_zero, add_zero] using hF i t
    | c t i => exact Fin.elim0 i
  | refl u => exact ⟨1, by simp⟩
  | symm u v _ ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s⁻¹, ?_⟩
    rw [hs, ← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  | trans u v w _ _ huv hvw =>
    obtain ⟨s, hs⟩ := huv
    obtain ⟨t, ht⟩ := hvw
    exact ⟨s * t, by rw [hs, ht, Units.val_mul, mul_smul]⟩

private theorem sum_ne_zero (hp : 1 ≤ p) : (∑ i : Fin p, g i) ≠ 0 := by
  obtain ⟨F, hF⟩ := sign_map hp
  obtain ⟨φ, hφ⟩ := Antipodal.character (q p) centre (quotient p) F (sign_factors hF)
  have hg (i : Fin p) : φ (g i) = Additive.ofMul (MulOpposite.op (sign i)) :=
    hφ _ _ (identify i 0) (sign i) (hF i 0)
  let i₀ : Fin p := ⟨0, hp⟩
  intro h
  have he := congrArg φ h
  rw [map_sum, map_zero, Fintype.sum_eq_single i₀] at he
  · rw [hg] at he
    have hne : sign i₀ = 1 := congrArg (fun v : Additive (ℤˣ)ᵐᵒᵖ => v.toMul.unop) he
    norm_num [sign, i₀] at hne
  · intro j hj
    have hne : j.val ≠ 0 := fun he => hj (Fin.ext he)
    rw [hg, sign, ite_eq_right hne]
    rfl

/-- Every closed nonorientable polygon, including the projective plane,
has nonzero two-torsion in the abelianization of its fundamental group. -/
theorem two_torsion (p : ℕ) (hp : 1 ≤ p) :
    ∃ (x : Quot (NonOrientableRel p 0)) (z : LoopGroup x), z ≠ 0 ∧ z + z = 0 :=
  ⟨q p centre, ∑ i : Fin p, g i, sum_ne_zero hp, twice_eq_zero hp⟩

end Teichmuller.SurfaceModels.Crosscaps
end
