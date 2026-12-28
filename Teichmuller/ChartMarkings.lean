module

public import Teichmuller.Integration
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Markings in conformal coordinates

A marking is a homeomorphism out of the reference surface. Compute its real
derivative in charts and use the chain rule to get the change-of-frame law.
For two markings with equal Beltrami tensors, the induced comparison of their
targets has a nonzero complex derivative in the chosen charts at every point.
-/

@[expose] public noncomputable section

namespace Teichmuller
open Filter Wirtinger
open scoped Topology ComplexConjugate

namespace Wirtinger

theorem injective_of_positive {D : ℂ →L[ℝ] ℂ} (h : 0 < jacobian D) :
    Function.Injective D := by
  intro x y hxy
  have hzero : D (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [factor D h] at hzero
  have he := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hzero).resolve_left (dz_ne_zero D h))
  have hn := congrArg norm he
  rw [norm_neg, norm_mul, Complex.norm_conj] at hn
  by_contra hne
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact (mul_lt_of_lt_one_left hp (norm_coeff_lt_one D h)).ne hn.symm

/-- A positive real differential is invertible. -/
def equivOfPositive (D : ℂ →L[ℝ] ℂ) (h : 0 < jacobian D) : ℂ ≃L[ℝ] ℂ :=
  (LinearEquiv.ofInjectiveEndo D.toLinearMap (injective_of_positive h)).toContinuousLinearEquiv

/-- The local comparison of two positive solutions with the same Beltrami
coefficient is complex differentiable, with nonzero derivative. -/
theorem hasDerivAt_comparison {f g : OpenPartialHomeomorph ℂ ℂ} {x : ℂ}
    (hx : x ∈ f.source) {D E : ℂ →L[ℝ] ℂ}
    (hf : HasFDerivAt f D x) (hg : HasFDerivAt g E x)
    (hd : 0 < jacobian D) (he : 0 < jacobian E) (hc : coeff D = coeff E) :
    ∃ v : ℂ, v ≠ 0 ∧ HasDerivAt (g ∘ f.symm) v (f x) := by
  obtain ⟨v, hv, hv'⟩ := (coeff_eq_iff _ hd he).mp hc
  let L := equivOfPositive D hd
  have hi : HasFDerivAt f.symm (L.symm : ℂ →L[ℝ] ℂ) (f x) := by
    apply f.hasFDerivAt_symm (f.map_source hx)
    rw [f.left_inv hx]
    exact hf
  have hg' : HasFDerivAt g E (f.symm (f x)) := by rwa [f.left_inv hx]
  refine ⟨v, hv, ?_⟩
  rw [hasDerivAt_iff_hasFDerivAt]
  apply hasFDerivAt_of_restrictScalars ℝ (hg'.comp (f x) hi)
  ext1 z
  symm
  change E (L.symm z) = z * v
  rw [hv', mul_comm z]
  exact congrArg (v * ·) (L.apply_symm_apply z)

end Wirtinger

variable (B : BeltramiBundle) [TopologicalSpace B.Surface]

/-- Centered conformal coordinates realizing the prescribed unitary frames. -/
structure ReferenceCharts where
  chart : B.Frame → OpenPartialHomeomorph B.Surface ℂ
  mem : ∀ i, B.point i ∈ (chart i).source
  center : ∀ i, chart i (B.point i) = 0
  transition : ∀ i j, B.point i = B.point j →
    HasDerivAt (chart j ∘ (chart i).symm) (B.rotate i j) 0

variable {B}

namespace ReferenceCharts

variable (A : ReferenceCharts B)

theorem zero_mem (i : B.Frame) : 0 ∈ (A.chart i).target := by
  rw [← A.center i]
  exact (A.chart i).map_source (A.mem i)

@[simp] theorem symm_zero (i : B.Frame) : (A.chart i).symm 0 = B.point i := by
  rw [← A.center i]
  exact (A.chart i).left_inv (A.mem i)

variable {T : Type*} [TopologicalSpace T] (m : B.Surface ≃ₜ T)

/-- Local expression of the actual marking in source and target charts. -/
def expression (t : B.Frame → OpenPartialHomeomorph T ℂ) (i : B.Frame) :
    OpenPartialHomeomorph ℂ ℂ :=
  ((A.chart i).symm.trans m.toOpenPartialHomeomorph).trans (t i)

/-- Chart data for a differentiable orientation-preserving marking.
The continuity condition concerns the variation of the derivative over frames. -/
structure Marking where
  target : B.Frame → OpenPartialHomeomorph T ℂ
  mem : ∀ i, m (B.point i) ∈ (target i).source
  transition : ∀ i j, B.point i = B.point j → ∃ v : ℂ, v ≠ 0 ∧
    HasDerivAt (target j ∘ (target i).symm) v (target i (m (B.point i)))
  differentiable : ∀ i, DifferentiableAt ℝ (A.expression m target i) 0
  continuous : Continuous (fun i => fderiv ℝ (A.expression m target i) 0)
  positive : ∀ i, 0 < jacobian (fderiv ℝ (A.expression m target i) 0)

namespace Marking

variable {A m} (M : A.Marking m)

def localMap (i : B.Frame) := A.expression m M.target i

theorem localMap_apply (i : B.Frame) (z : ℂ) :
    M.localMap i z = M.target i (m ((A.chart i).symm z)) := rfl

@[simp] theorem localMap_zero (i : B.Frame) :
    M.localMap i 0 = M.target i (m (B.point i)) := by rw [localMap_apply, symm_zero]

theorem zero_mem_source (i : B.Frame) : 0 ∈ (M.localMap i).source := by
  refine ⟨⟨A.zero_mem i, Set.mem_univ _⟩, ?_⟩
  change m ((A.chart i).symm 0) ∈ (M.target i).source
  rw [A.symm_zero]
  exact M.mem i

/-- The square of transition functions and local markings commutes as germs. -/
theorem overlap (i j : B.Frame) (h : B.point i = B.point j) :
    M.localMap j ∘ (A.chart j ∘ (A.chart i).symm) =ᶠ[𝓝 0]
      (M.target j ∘ (M.target i).symm) ∘ M.localMap i := by
  have h₀ := (A.chart i).symm.continuousAt (A.zero_mem i)
  have hs : ∀ᶠ z in 𝓝 (0 : ℂ), (A.chart i).symm z ∈ (A.chart j).source :=
    h₀.eventually ((A.chart j).open_source.eventually_mem (by rw [A.symm_zero, h]; exact A.mem j))
  have ht : ∀ᶠ z in 𝓝 (0 : ℂ), m ((A.chart i).symm z) ∈ (M.target i).source :=
    (m.continuous.continuousAt.comp h₀).eventually ((M.target i).open_source.eventually_mem
      (by rw [Function.comp_apply, A.symm_zero]; exact M.mem i))
  filter_upwards [hs, ht] with z hz hz'
  simp only [Function.comp_apply, localMap_apply, (A.chart j).left_inv hz,
    (M.target i).left_inv hz']

/-- Differentiating the commutative square gives the required frame law. -/
theorem change (i j : B.Frame) (h : B.point i = B.point j) :
    ∃ v : ℂ, v ≠ 0 ∧ ∀ z : ℂ, fderiv ℝ (M.localMap j) 0 (B.rotate i j * z) =
      v * fderiv ℝ (M.localMap i) 0 z := by
  obtain ⟨v, hv, ht⟩ := M.transition i j h
  rw [← M.localMap_zero i] at ht
  have hj : HasFDerivAt (M.localMap j) (fderiv ℝ (M.localMap j) 0)
      ((A.chart j ∘ (A.chart i).symm) 0) := by
    rw [Function.comp_apply, A.symm_zero, h, A.center]
    exact (M.differentiable j).hasFDerivAt
  have hi : HasFDerivAt (M.localMap i) (fderiv ℝ (M.localMap i) 0) 0 :=
    (M.differentiable i).hasFDerivAt
  have he := (hj.comp 0 ((A.transition i j h).hasFDerivAt.restrictScalars ℝ)).unique
    (((ht.hasFDerivAt.restrictScalars ℝ).comp 0 hi).congr_of_eventuallyEq (M.overlap i j h))
  refine ⟨v, hv, fun z => ?_⟩
  rw [mul_comm (B.rotate i j), mul_comm v]
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L z) he

/-- No uniform distortion assumption is needed on a compact frame bundle. -/
def differential [CompactSpace B.Frame] : MarkedDifferential B :=
  MarkedDifferential.ofCompact (fun i => fderiv ℝ (M.localMap i) 0)
    M.continuous M.positive M.change

variable {U : Type*} [TopologicalSpace U] {n : B.Surface ≃ₜ U} (N : A.Marking n)

/-- In the selected target charts the comparison homeomorphism is locally
the composition of the second marking and the inverse of the first. -/
theorem comparison_germ (i : B.Frame) :
    N.target i ∘ (m.symm.trans n) ∘ (M.target i).symm =ᶠ[𝓝 (M.target i (m (B.point i)))]
      N.localMap i ∘ (M.localMap i).symm := by
  have hc := (M.target i).symm.continuousAt ((M.target i).map_source (M.mem i))
  have hs : ∀ᶠ z in 𝓝 (M.target i (m (B.point i))),
      m.symm ((M.target i).symm z) ∈ (A.chart i).source :=
    (m.symm.continuous.continuousAt.comp hc).eventually
      ((A.chart i).open_source.eventually_mem (by
        rw [Function.comp_apply, (M.target i).left_inv (M.mem i), m.symm_apply_apply]
        exact A.mem i))
  filter_upwards [hs] with z hz
  change N.target i (n (m.symm ((M.target i).symm z))) =
    N.target i (n ((A.chart i).symm (A.chart i (m.symm ((M.target i).symm z)))))
  rw [(A.chart i).left_inv hz]

/-- Equality of coefficients forces conformality of the comparison
homeomorphism at the image of each reference point. -/
theorem comparison_hasDerivAt [CompactSpace B.Frame]
    (h : M.differential.toBeltrami = N.differential.toBeltrami) (i : B.Frame) :
    ∃ v : ℂ, v ≠ 0 ∧ HasDerivAt (N.target i ∘ (m.symm.trans n) ∘ (M.target i).symm)
      v (M.target i (m (B.point i))) := by
  have he : coeff (M.differential.linear i) = coeff (N.differential.linear i) :=
    congrArg (fun μ : Beltrami B => μ i) h
  obtain ⟨v, hv, hd⟩ := hasDerivAt_comparison (g := N.localMap i)
    (M.zero_mem_source i) (M.differentiable i).hasFDerivAt (N.differentiable i).hasFDerivAt
    (M.positive i) (N.positive i) he
  rw [M.localMap_zero] at hd
  exact ⟨v, hv, hd.congr_of_eventuallyEq (M.comparison_germ N i)⟩

end Marking
end ReferenceCharts

namespace DifferentialModel

universe v w

variable {C : Type v} {F : SurfaceFamily.{0,v,w} B.Surface C} {W : Submodule ℝ B.sections}
  [CompactSpace B.Frame]

/-- Build the differential model from surface charts. The remaining criterion
only identifies the family's notion of biholomorphism with its chartwise test.
The computation that the given transition satisfies that test is proved here. -/
def ofCharts (A : ReferenceCharts B)
    (charts : ∀ x : F.Marked, A.Marking x.2.val)
    (regular : ∀ x, (charts x).differential.toBeltrami.val ∈ W)
    (criterion : ∀ x y : F.Marked,
      (∀ i, ∃ v : ℂ, v ≠ 0 ∧ HasDerivAt
        ((charts y).target i ∘ (x.2.val.symm.trans y.2.val) ∘ ((charts x).target i).symm)
        v ((charts x).target i (x.2.val (B.point i)))) →
      F.bihol (x.2.val.symm.trans y.2.val)) : DifferentialModel B F W where
  derivative x := (charts x).differential
  regular := regular
  conformal x y h := criterion x y ((charts x).comparison_hasDerivAt (charts y)
    ((MarkedDifferential.toBeltrami_eq_iff _ _).mpr h))

end DifferentialModel
end Teichmuller

end
