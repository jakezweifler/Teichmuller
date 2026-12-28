module

public import Teichmuller.Beltrami
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Beltrami tensors of oriented real differentials

In a source frame and a conformal target coordinate a marking has real
differential `D z = a * z + b * conj z`. We construct its tensor `b / a`
directly from the differential, with the sign condition stated using the
ordinary real Jacobian. The normalized map `z ↦ z + μ * conj z` recovers
the marked conformal structure on tangent spaces. Integrating a field of
these maps to a complex atlas is a separate global issue.
-/

@[expose] public noncomputable section
namespace Teichmuller

open Complex
open scoped ComplexConjugate

namespace Wirtinger

variable (D : ℂ →L[ℝ] ℂ)

/-- Signed area of the image of the oriented standard real basis. -/
def jacobian : ℝ := (D 1).re * (D I).im - (D 1).im * (D I).re

/-- The complex-linear coefficient of a real differential. -/
def dz : ℂ := (D 1 - I * D I) / 2

/-- The conjugate-linear coefficient of a real differential. -/
def dbar : ℂ := (D 1 + I * D I) / 2

/-- The Beltrami coefficient in the given pair of frames. -/
def coeff : ℂ := dbar D / dz D

theorem decompose (z : ℂ) : D z = dz D * z + dbar D * conj z := by
  have hz : z.re • (1 : ℂ) + z.im • I = z := by
    simp only [real_smul, mul_one, re_add_im]
  have hD := congrArg D hz
  rw [map_add, map_smul, map_smul, real_smul, real_smul] at hD
  rw [← hD, ← re_add_im z]
  simp only [map_add, map_mul, conj_ofReal, conj_I, add_re, ofReal_re, mul_I_re,
    ofReal_im, neg_zero, add_zero, add_im, mul_I_im, zero_add, dz, dbar]
  linear_combination (z.im : ℂ) * D I * I_sq

theorem jacobian_eq : jacobian D = ‖dz D‖ ^ 2 - ‖dbar D‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  simp only [jacobian, dz, dbar, normSq_apply, div_ofNat_re, div_ofNat_im,
    sub_re, sub_im, add_re, add_im, I_mul_re, I_mul_im]
  ring

theorem jacobian_pos_iff : 0 < jacobian D ↔ ‖dbar D‖ < ‖dz D‖ := by
  rw [jacobian_eq, sub_pos, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem dz_ne_zero (h : 0 < jacobian D) : dz D ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt ((jacobian_pos_iff D).mp h))

theorem norm_coeff_lt_one (h : 0 < jacobian D) : ‖coeff D‖ < 1 := by
  rw [coeff, norm_div, div_lt_one (norm_pos_iff.mpr (dz_ne_zero D h))]
  exact (jacobian_pos_iff D).mp h

theorem factor (h : 0 < jacobian D) (z : ℂ) :
    D z = dz D * (z + coeff D * conj z) := by
  rw [decompose D z, coeff]
  have h₁ := dz_ne_zero D h
  field_simp

/-- Uniqueness of the two coefficients, tested at `1` and `I`. -/
theorem unique_parts {a b c d : ℂ}
    (h : ∀ z : ℂ, a * z + b * conj z = c * z + d * conj z) :
    a = c ∧ b = d := by
  have h₁ := h 1
  have hI := h I
  simp only [map_one, mul_one] at h₁
  rw [conj_I] at hI
  have h₂ : a - b = c - d := by
    apply mul_right_cancel₀ I_ne_zero
    rw [sub_mul, sub_mul]
    simpa only [mul_neg, sub_eq_add_neg] using hI
  constructor
  · linear_combination (h₁ + h₂) / 2
  · linear_combination (h₁ - h₂) / 2

/-- The target coordinate derivative cancels. Only the source rotation remains. -/
theorem change_frame {E : ℂ →L[ℝ] ℂ} {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∀ z : ℂ, E (u * z) = v * D z) :
    coeff E = (u / conj u) * coeff D := by
  have hp : ∀ z : ℂ, dz E * u * z + dbar E * conj u * conj z =
      v * dz D * z + v * dbar D * conj z := by
    intro z
    have hh := h z
    rw [decompose E, decompose D, map_mul] at hh
    linear_combination hh
  obtain ⟨h₁, h₂⟩ := unique_parts hp
  have huc := (map_ne_zero (starRingEnd ℂ)).mpr hu
  rw [coeff, coeff, (eq_div_iff hu).mpr h₁, (eq_div_iff huc).mpr h₂]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

/-- Two positive differentials define the same conformal structure precisely
when one is the postcomposition of the other by a complex homothety. -/
theorem coeff_eq_iff {E : ℂ →L[ℝ] ℂ} (hd : 0 < jacobian D) (he : 0 < jacobian E) :
    coeff D = coeff E ↔ ∃ v : ℂ, v ≠ 0 ∧ ∀ z : ℂ, E z = v * D z := by
  constructor
  · intro h
    have h₁ := dz_ne_zero D hd
    refine ⟨dz E / dz D, div_ne_zero (dz_ne_zero E he) h₁, fun z => ?_⟩
    rw [factor D hd z, factor E he z, h]
    field_simp
  · rintro ⟨v, hv, h⟩
    have hc := change_frame D (E := E) one_ne_zero hv (by simpa using h)
    simpa using hc.symm

/-- Real-linear representative of a disk-valued Beltrami coefficient. -/
def normalized (μ : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.id ℝ ℂ + μ • conjCLE.toContinuousLinearMap

@[simp] theorem normalized_apply (μ z : ℂ) :
    normalized μ z = z + μ * conj z := rfl

theorem normalized_parts (μ : ℂ) :
    dz (normalized μ) = 1 ∧ dbar (normalized μ) = μ :=
  unique_parts (fun z => by rw [← decompose, normalized_apply, one_mul])

@[simp] theorem coeff_normalized (μ : ℂ) : coeff (normalized μ) = μ := by
  rw [coeff, (normalized_parts μ).1, (normalized_parts μ).2, div_one]

theorem jacobian_normalized_pos {μ : ℂ} (hμ : ‖μ‖ < 1) :
    0 < jacobian (normalized μ) := by
  rwa [jacobian_pos_iff, (normalized_parts μ).1, (normalized_parts μ).2, norm_one]


/-- On the orientation-preserving locus the coefficient depends continuously
on the real differential, in its operator norm. -/
theorem continuous_coeff {X : Type*} [TopologicalSpace X] {F : X → ℂ →L[ℝ] ℂ}
    (hc : Continuous F) (hp : ∀ x, 0 < jacobian (F x)) :
    Continuous (fun x => coeff (F x)) := by
  have h₁ : Continuous fun x => F x 1 := hc.clm_apply continuous_const
  have hI : Continuous fun x => F x I := hc.clm_apply continuous_const
  exact ((h₁.add (continuous_const.mul hI)).div_const 2).div
    ((h₁.sub (continuous_const.mul hI)).div_const 2) (fun x => dz_ne_zero (F x) (hp x))

theorem continuous_normalized : Continuous normalized :=
  continuous_const.add (continuous_id.smul continuous_const)

end Wirtinger

open Wirtinger

/-- Differentials of an oriented marking expressed in local frames. A target
chart may vary with the source frame. Its change of coordinates at the point
is multiplication by a nonzero complex number `v`.

This is data on tangent spaces only. In particular a field need not be the
derivative of a map to a *prescribed* complex curve. -/
structure MarkedDifferential (B : BeltramiBundle) where
  linear : B.Frame → ℂ →L[ℝ] ℂ
  continuous : Continuous linear
  positive : ∀ i, 0 < jacobian (linear i)
  change : ∀ i j, B.point i = B.point j → ∃ v : ℂ, v ≠ 0 ∧
    ∀ z : ℂ, linear j (B.rotate i j * z) = v * linear i z
  bound : ∃ r : ℝ, r < 1 ∧ ∀ i, ‖coeff (linear i)‖ ≤ r

namespace MarkedDifferential
variable {B : BeltramiBundle}

/-- For a compact space of frames, positivity gives the uniform bound. -/
def ofCompact [CompactSpace B.Frame]
    (L : B.Frame → ℂ →L[ℝ] ℂ) (hc : Continuous L) (hp : ∀ i, 0 < jacobian (L i))
    (ht : ∀ i j, B.point i = B.point j → ∃ v : ℂ, v ≠ 0 ∧
      ∀ z : ℂ, L j (B.rotate i j * z) = v * L i z) : MarkedDifferential B where
  linear := L
  continuous := hc
  positive := hp
  change := ht
  bound := Beltrami.uniform_bound_of_compact (B := B) _ (continuous_coeff hc hp)
    (fun i => norm_coeff_lt_one (L i) (hp i))

private theorem rotate_ne_zero (i j : B.Frame) (h : B.point i = B.point j) :
    B.rotate i j ≠ 0 := norm_pos_iff.mp (by rw [B.unit i j h]; exact zero_lt_one)

/-- The Beltrami tensor of an oriented differential field. -/
def toBeltrami (D : MarkedDifferential B) : Beltrami B :=
  Beltrami.mk (fun i => coeff (D.linear i)) (continuous_coeff D.continuous D.positive)
    (by
      intro i j h
      obtain ⟨v, hv, ht⟩ := D.change i j h
      exact change_frame (D.linear i) (rotate_ne_zero i j h) hv ht)
    D.bound

@[simp] theorem toBeltrami_apply (D : MarkedDifferential B) (i : B.Frame) :
    D.toBeltrami i = coeff (D.linear i) := rfl

/-- Choose the normalized representative of the conformal structure in each
tangent space. The same rotations now work in target and source frames. -/
def normalized (μ : Beltrami B) : MarkedDifferential B where
  linear i := Wirtinger.normalized (μ i)
  continuous := continuous_normalized.comp μ.continuous
  positive i := jacobian_normalized_pos (μ.norm_lt_one i)
  change := by
    intro i j h
    have hu := rotate_ne_zero i j h
    have huc := (map_ne_zero (starRingEnd ℂ)).mpr hu
    refine ⟨B.rotate i j, hu, fun z => ?_⟩
    rw [normalized_apply, normalized_apply, map_mul, μ.compatible i j h]
    field_simp
  bound := by simpa only [coeff_normalized] using μ.bound

@[simp] theorem toBeltrami_normalized (μ : Beltrami B) :
    (normalized μ).toBeltrami = μ :=
  Beltrami.ext fun i => coeff_normalized (μ i)

theorem surjective_toBeltrami : Function.Surjective (toBeltrami (B := B)) :=
  fun μ => ⟨normalized μ, toBeltrami_normalized μ⟩

/-- Equality of tensors detects precisely pointwise conformal target changes. -/
theorem toBeltrami_eq_iff (D E : MarkedDifferential B) :
    D.toBeltrami = E.toBeltrami ↔ ∀ i, ∃ v : ℂ, v ≠ 0 ∧
      ∀ z : ℂ, E.linear i z = v * D.linear i z := by
  constructor
  · intro h i
    exact (coeff_eq_iff _ (D.positive i) (E.positive i)).mp
      (congrArg (fun μ : Beltrami B => μ i) h)
  · intro h
    exact Beltrami.ext fun i => (coeff_eq_iff _ (D.positive i) (E.positive i)).mpr (h i)

end MarkedDifferential
end Teichmuller

end
