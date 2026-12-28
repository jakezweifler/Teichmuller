module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Continuous Beltrami differentials

A reference conformal surface can be described in local unitary frames. At
a point with coordinates related by `zⱼ = b zᵢ`, the coefficients of
`μ d̄z / dz` transform by `b / conj b`. Thus they form a linear space.
We give it the uniform norm on frames. The parameter space consists of
sections with norm strictly smaller than one.

Only the frame data used by the construction are required here. This
keeps the convexity argument independent of integration of the Beltrami
equation and of the choice of charts on a differentiable surface.
-/

@[expose] public noncomputable section
open scoped ComplexConjugate

namespace Teichmuller

/-- A presentation of a weight-two line bundle by unitary coordinate changes.
One may use the disjoint union of the open sets of a trivializing cover for
`Frame`. A point of `Frame` then records a base point together with its chart. -/
structure BeltramiBundle where
  Surface : Type
  Frame : Type
  [frameTop : TopologicalSpace Frame]
  point : Frame → Surface
  cover : Function.Surjective point
  rotate : Frame → Frame → ℂ
  unit : ∀ i j, point i = point j → ‖rotate i j‖ = 1
  cocycle : ∀ i j k, point i = point j → point j = point k →
    rotate i k = rotate j k * rotate i j

attribute [instance] BeltramiBundle.frameTop

namespace BeltramiBundle

variable (B : BeltramiBundle)

/-- Transformation law for a Beltrami differential. -/
def Compatible (μ : B.Frame → ℂ) : Prop :=
  ∀ i j, B.point i = B.point j →
    μ j = (B.rotate i j / conj (B.rotate i j)) * μ i

/-- The unitary transformation law preserves the pointwise norm. -/
theorem Compatible.norm_eq {B : BeltramiBundle} {μ : B.Frame → ℂ}
    (hμ : B.Compatible μ) {i j : B.Frame} (h : B.point i = B.point j) :
    ‖μ j‖ = ‖μ i‖ := by
  rw [hμ i j h, norm_mul, norm_div, Complex.norm_conj, B.unit i j h, div_one, one_mul]

/-- Bounded continuous sections, with the uniform norm. -/
def sections : Submodule ℝ (BoundedContinuousFunction B.Frame ℂ) where
  carrier := {μ | B.Compatible μ}
  zero_mem' := by
    intro i j _
    exact (mul_zero _).symm
  add_mem' := by
    intro μ ν hμ hν i j h
    change μ j + ν j = _ * (μ i + ν i)
    rw [hμ i j h, hν i j h, mul_add]
  smul_mem' := by
    intro a μ hμ i j h
    change a • μ j = _ * (a • μ i)
    rw [hμ i j h, mul_smul_comm]

/-- The strict uniform bound rules out degeneration of the deformed metric. -/
def ball : Set B.sections := Metric.ball 0 1

theorem zero_mem_ball : (0 : B.sections) ∈ B.ball :=
  Metric.mem_ball_self zero_lt_one

theorem convex_ball : Convex ℝ B.ball :=
  _root_.convex_ball _ _

end BeltramiBundle

/-- The open unit ball of continuous Beltrami differentials. -/
def Beltrami (B : BeltramiBundle) := ↥B.ball

namespace Beltrami

variable {B : BeltramiBundle}

instance : MetricSpace (Beltrami B) := inferInstanceAs (MetricSpace ↥B.ball)

instance : Zero (Beltrami B) := ⟨⟨0, B.zero_mem_ball⟩⟩

instance : Inhabited (Beltrami B) := ⟨0⟩

instance : CoeFun (Beltrami B) (fun _ => B.Frame → ℂ) := ⟨fun μ => μ.val.val⟩

@[simp] theorem zero_apply (i : B.Frame) : (0 : Beltrami B) i = 0 := rfl

@[ext] theorem ext {μ ν : Beltrami B} (h : ∀ i, μ i = ν i) : μ = ν :=
  Subtype.ext (Subtype.ext (BoundedContinuousFunction.ext h))

theorem compatible (μ : Beltrami B) : B.Compatible μ := μ.val.property

theorem continuous (μ : Beltrami B) : Continuous μ := μ.val.val.continuous

theorem bound (μ : Beltrami B) : ∃ r : ℝ, r < 1 ∧ ∀ i, ‖μ i‖ ≤ r :=
  ⟨‖μ.val‖, mem_ball_zero_iff.mp μ.property, μ.val.val.norm_coe_le_norm⟩

theorem norm_lt_one (μ : Beltrami B) (i : B.Frame) : ‖μ i‖ < 1 := by
  obtain ⟨_, hr, h⟩ := μ.bound
  exact (h i).trans_lt hr

/-- Assemble a differential from its compatible local coefficient functions. -/
def mk (μ : B.Frame → ℂ) (hc : Continuous μ) (hμ : B.Compatible μ)
    (hb : ∃ r : ℝ, r < 1 ∧ ∀ i, ‖μ i‖ ≤ r) : Beltrami B := by
  let f := BoundedContinuousFunction.ofNormedAddCommGroup μ hc 1
    (fun i => (hb.choose_spec.2 i).trans hb.choose_spec.1.le)
  refine ⟨⟨f, hμ⟩, ?_⟩
  obtain ⟨r, hr, h⟩ := hb
  apply mem_ball_zero_iff.mpr
  change ‖f‖ < 1
  exact lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (le_max_left 0 r)).2
    (fun i => (h i).trans (le_max_right 0 r))) (max_lt zero_lt_one hr)

@[simp] theorem mk_apply (μ : B.Frame → ℂ) (hc : Continuous μ)
    (hμ : B.Compatible μ) (hb : ∃ r : ℝ, r < 1 ∧ ∀ i, ‖μ i‖ ≤ r)
    (i : B.Frame) : mk μ hc hμ hb i = μ i := rfl

/-- Compactness of the unitary frame bundle upgrades a pointwise strict
inequality to a single strict uniform bound. -/
theorem uniform_bound_of_compact [CompactSpace B.Frame] (μ : B.Frame → ℂ)
    (hc : Continuous μ) (h : ∀ i, ‖μ i‖ < 1) :
    ∃ r : ℝ, r < 1 ∧ ∀ i, ‖μ i‖ ≤ r := by
  let f := BoundedContinuousFunction.ofNormedAddCommGroup μ hc 1 (fun i => (h i).le)
  exact ⟨‖f‖, (BoundedContinuousFunction.norm_lt_iff_of_compact zero_lt_one).mpr h,
    f.norm_coe_le_norm⟩

/-- For compact frame spaces it suffices to check the pointwise disk condition. -/
def mkOfCompact [CompactSpace B.Frame] (μ : B.Frame → ℂ) (hc : Continuous μ)
    (hμ : B.Compatible μ) (h : ∀ i, ‖μ i‖ < 1) : Beltrami B :=
  mk μ hc hμ (uniform_bound_of_compact μ hc h)

@[simp] theorem mkOfCompact_apply [CompactSpace B.Frame] (μ : B.Frame → ℂ)
    (hc : Continuous μ) (hμ : B.Compatible μ) (h : ∀ i, ‖μ i‖ < 1) (i : B.Frame) :
    mkOfCompact μ hc hμ h i = μ i := rfl

instance : ContractibleSpace (Beltrami B) :=
  B.convex_ball.contractibleSpace ⟨0, B.zero_mem_ball⟩

instance : PathConnectedSpace (Beltrami B) :=
  isPathConnected_iff_pathConnectedSpace.mp
    (B.convex_ball.isPathConnected ⟨0, B.zero_mem_ball⟩)

end Beltrami

/-- One may impose any linear regularity condition, for example smoothness
on a smooth unitary frame bundle. We give this space the uniform topology.
The submodule need not be closed in the space of continuous sections. -/
def RegularBeltrami {B : BeltramiBundle} (W : Submodule ℝ B.sections) :=
  ↥(Metric.ball (0 : W) 1)

namespace RegularBeltrami

variable {B : BeltramiBundle} {W : Submodule ℝ B.sections}

instance : MetricSpace (RegularBeltrami W) :=
  inferInstanceAs (MetricSpace ↥(Metric.ball (0 : W) 1))

instance : Zero (RegularBeltrami W) := ⟨⟨0, Metric.mem_ball_self zero_lt_one⟩⟩

instance : Inhabited (RegularBeltrami W) := ⟨0⟩

/-- The inclusion into the ball of all continuous differentials. -/
def toBeltrami (μ : RegularBeltrami W) : Beltrami B :=
  ⟨μ.val.val, μ.property⟩

theorem isometry_toBeltrami :
    Isometry (toBeltrami : RegularBeltrami W → Beltrami B) :=
  fun _ _ => rfl

@[fun_prop] theorem continuous_toBeltrami :
    Continuous (toBeltrami : RegularBeltrami W → Beltrami B) :=
  isometry_toBeltrami.continuous

theorem mem (μ : RegularBeltrami W) : μ.toBeltrami.val ∈ W :=
  μ.val.property

/-- A differential satisfying the regularity condition belongs to the smaller ball. -/
def ofMem (μ : Beltrami B) (h : μ.val ∈ W) : RegularBeltrami W :=
  ⟨⟨μ.val, h⟩, μ.property⟩

@[simp] theorem toBeltrami_ofMem (μ : Beltrami B) (h : μ.val ∈ W) :
    (ofMem μ h).toBeltrami = μ := rfl

@[simp] theorem ofMem_toBeltrami (μ : RegularBeltrami W) :
    ofMem μ.toBeltrami μ.mem = μ := rfl

@[simp] theorem toBeltrami_zero :
    toBeltrami (0 : RegularBeltrami W) = 0 := rfl

instance : ContractibleSpace (RegularBeltrami W) :=
  (convex_ball (0 : W) 1).contractibleSpace ⟨0, Metric.mem_ball_self zero_lt_one⟩

instance : PathConnectedSpace (RegularBeltrami W) :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((convex_ball (0 : W) 1).isPathConnected ⟨0, Metric.mem_ball_self zero_lt_one⟩)

end RegularBeltrami
end Teichmuller

end
