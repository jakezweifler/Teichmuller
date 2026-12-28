module

public import Teichmuller.ReferencePatch
public import Teichmuller.ReferenceCompactChart
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Charts across the polygon boundary

The logarithmic half-discs and the root sectors have the same fibers.
The induced change of coordinates is a homeomorphism between open sets.
Away from the common vertex, its inverse in disc coordinates is regular.
Across a seam the two lifts are related by a reciprocal map.
-/

@[expose] public noncomputable section
open Set Topology Complex Filter Metric
open scoped Classical
namespace Teichmuller.SurfaceModels.HandlePair
open Sectors

variable {p k : ℕ}

/-- To unfold the two sides at a point `x`, keep the representative on
the `x` side and use a reciprocal coordinate on the opposite side. -/
def unfoldAt (x y z : Disc) : ℂ :=
  if y = x then z.val else x.val * y.val / z.val

/-- A chart has a holomorphic, nonsingular change of coordinates to the
unfolded disc away from the common vertex. -/
def Regular (e : OpenPartialHomeomorph (Quot (HandlePair p)) ℂ) : Prop :=
  ∀ x : Disc, glue p x ∈ e.source → glue p x ≠ vertex p →
    ∃ (F : ℂ → ℂ) (d : ℂ), HasDerivAt F d (e (glue p x)) ∧ d ≠ 0 ∧
      ∀ y : Disc, glue p x = glue p y →
        ∀ᶠ z in 𝓝 y, F (e (glue p z)) = unfoldAt x y z

namespace Cycle.Cut

variable {C : Cycle p k} (A : C.Cut)

def halfDisc : Set ℂ := {w | 0 ≤ w.re ∧ ‖w‖ ≤ A.radius}

theorem halfDisc_compact : IsCompact A.halfDisc := by
  have h : A.halfDisc = closedBall (0 : ℂ) A.radius ∩ {w : ℂ | 0 ≤ w.re} := by
    ext
    simp [halfDisc, and_comm]
  rw [h]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_re)

abbrev Parameters := Index k × A.halfDisc

def inner : Set A.Parameters := {a | ‖a.2.val‖ < A.radius}

def physical (a : A.Parameters) : Quot (HandlePair p) :=
  glue p (C.point a.1 a.2.val a.2.property.1)

def planar (a : A.Parameters) : ℂ := fan a.1 a.2.val

theorem physical_continuous : Continuous A.physical := by
  rw [continuous_prod_of_discrete_left]
  intro i
  apply (isQuotientMap_glue p).continuous.comp
  apply Continuous.subtype_mk
  change Continuous (fun w : A.halfDisc ↦ (C.c i).val * exp (-w.val))
  fun_prop

variable [NeZero k]

theorem planar_continuous : Continuous A.planar := by
  rw [continuous_prod_of_discrete_left]
  intro i
  exact continuous_iff_continuousAt.mpr fun w ↦
    (fan_continuousAt i w.property.1).comp continuous_subtypeVal.continuousAt

theorem planar_open : IsOpen (A.planar '' A.inner) := by
  have h : A.planar '' A.inner = {z : ℂ | ‖z‖ ^ k < A.radius} := by
    ext z
    constructor
    · rintro ⟨⟨i, w⟩, hw, rfl⟩
      change ‖fan i w.val‖ ^ k < A.radius
      rw [norm_fan]
      exact hw
    · intro hz
      obtain ⟨i, w, hw, rfl⟩ := fan_surjective k z
      have h' : ‖w‖ < A.radius := (norm_fan i w).symm.trans_lt hz
      exact ⟨(i, ⟨w, hw, h'.le⟩), h', rfl⟩
  rw [h]
  exact isOpen_lt (continuous_norm.pow _) continuous_const

variable [NeZero p]

theorem physical_mem (x : Disc) :
    glue p x ∈ A.physical '' A.inner ↔
      ∃ (i : Index k) (w : ℂ) (hw : 0 ≤ w.re), ‖w‖ < A.radius ∧ C.point i w hw = x := by
  constructor
  · rintro ⟨⟨i, w⟩, hw, h⟩
    obtain ⟨j, v, hv, rfl, he⟩ := A.lift_fiber (i := i) (hw := w.property.1) w.property.2 x h
    exact ⟨j, v, hv, by rw [← norm_fan j, ← he, norm_fan]; exact hw, rfl⟩
  · rintro ⟨i, w, hw, h, rfl⟩
    exact ⟨(i, ⟨w, hw, h.le⟩), h, rfl⟩

theorem physical_open : IsOpen (A.physical '' A.inner) := by
  apply (isQuotientMap_glue p).isCoinducing.isOpen_preimage.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨i, w, hw, h, rfl⟩ := (A.physical_mem x).mp hx
  filter_upwards [A.point_nhds h i hw] with y hy
  obtain ⟨v, hv, hv', rfl⟩ := hy
  exact (A.physical_mem _).mpr ⟨i, v, hv, hv', rfl⟩

theorem chart_exists :
    ∃ e : OpenPartialHomeomorph (Quot (HandlePair p)) ℂ,
      e.source = A.physical '' A.inner ∧ e.target = A.planar '' A.inner ∧
      ∀ a, e (A.physical a) = A.planar a := by
  let : CompactSpace A.halfDisc := isCompact_iff_compactSpace.mp A.halfDisc_compact
  let : Nonempty A.Parameters := ⟨(0, ⟨0, le_rfl, by simp [A.pos.le]⟩)⟩
  let := hausdorff p
  exact exists_chart_of_compact A.physical_continuous A.planar_continuous
    (fun a b ↦ A.same_fibers (hw := a.2.property.1) (hv := b.2.property.1)
      a.2.property.2 b.2.property.2) A.physical_open A.planar_open

/-- The coordinate around a boundary fiber. -/
def chart := A.chart_exists.choose

theorem mem_chart (x : Disc) :
    glue p x ∈ A.chart.source ↔
      ∃ (i : Index k) (w : ℂ) (hw : 0 ≤ w.re), ‖w‖ < A.radius ∧ C.point i w hw = x := by
  rw [chart, A.chart_exists.choose_spec.1]
  exact A.physical_mem x

theorem center_mem (i : Index k) : glue p (C.c i) ∈ A.chart.source :=
  (A.mem_chart _).mpr ⟨i, 0, le_rfl, by simpa using A.pos, C.point_zero i _⟩

theorem chart_point (i : Index k) (w : ℂ) (hw : 0 ≤ w.re) (h : ‖w‖ ≤ A.radius) :
    A.chart (glue p (C.point i w hw)) = fan i w :=
  A.chart_exists.choose_spec.2.2 (i, ⟨w, hw, h⟩)

end Cycle.Cut

namespace Cycle

variable (C : Cycle p k)

/-- Holomorphic formula recovering the physical coordinate on side `i`. -/
def develop (i : Index k) (z : ℂ) : ℂ :=
  (C.c i).val * exp (-(Sectors.sign i * z ^ k))

variable [NeZero k]

theorem develop_fan (i : Index k) (w : ℂ) (hw : 0 ≤ w.re) :
    C.develop i (fan i w) = (C.point i w hw).val := by
  rw [develop, recover]
  rfl

theorem develop_deriv (i : Index k) (z : ℂ) (h : k = 1 ∨ z ≠ 0) :
    ∃ d : ℂ, HasDerivAt (C.develop i) d z ∧ d ≠ 0 := by
  have hs : Sectors.sign i ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have hz : z ^ (k - 1) ≠ 0 := by
    rcases h with h | h
    · simp [h]
    · exact pow_ne_zero _ h
  refine ⟨_, (((((hasDerivAt_id' z).pow k).const_mul (Sectors.sign i)).neg).cexp).const_mul
    (C.c i).val, ?_⟩
  exact mul_ne_zero (C.ne_zero i) (mul_ne_zero (exp_ne_zero _)
    (neg_ne_zero.mpr (mul_ne_zero hs (mul_ne_zero (mul_ne_zero hk hz) one_ne_zero))))

omit [NeZero k] in
theorem develop_mul {i j : Index k} (h : Sectors.sign i = - Sectors.sign j) (z : ℂ) :
    C.develop i z * C.develop j z = (C.c i).val * (C.c j).val := by
  rw [develop, develop, mul_mul_mul_comm, ← exp_add, h]
  simp

namespace Cut

variable [NeZero p] {C : Cycle p k} (A : C.Cut)

theorem develop_near (i : Index k) (w : ℂ) (hw : 0 ≤ w.re) (h : ‖w‖ < A.radius) :
    ∀ᶠ z in 𝓝 (C.point i w hw), C.develop i (A.chart (glue p z)) = z.val := by
  filter_upwards [A.point_nhds h i hw] with z hz
  obtain ⟨v, hv, hv', rfl⟩ := hz
  rw [A.chart_point i v hv hv'.le, C.develop_fan i v hv]

omit [NeZero p] [NeZero k] in
private theorem opposite {i j : Index k} {w v : ℂ}
    (h : fan i w = fan j v) (hij : i ≠ j) (h0 : k = 1 ∨ w ≠ 0) [NeZero k] :
    Sectors.sign i = - Sectors.sign j := by
  have hne : Sectors.sign i ≠ Sectors.sign j := by
    intro he
    rcases h0 with rfl | hw
    · fin_cases i <;> fin_cases j <;> first | exact hij rfl | norm_num [Sectors.sign] at he
    · have hv : w = v := by
        rw [← recover i w, ← recover j v, he, h]
      subst v
      exact hij (fan_inj hw h)
  rcases sign_cases i with hi | hi <;> rcases sign_cases j with hj | hj <;>
    simp [hi, hj] at hne ⊢

/-- On the two sides of a seam these developments agree after reflecting
one disc to its exterior by the corresponding reciprocal map. -/
theorem regular : Regular A.chart := by
  intro x hx hn
  obtain ⟨i, w, hw, hw', rfl⟩ := (A.mem_chart x).mp hx
  have h0 : k = 1 ∨ w ≠ 0 := by
    by_cases h : w = 0
    · subst w
      rw [point_zero] at hn
      exact .inl ((C.simple i).resolve_right hn)
    exact .inr h
  have hc := A.chart_point i w hw hw'.le
  obtain ⟨d, hd, hd'⟩ := C.develop_deriv i (A.chart (glue p (C.point i w hw))) (by
    rw [hc]
    exact h0.imp_right fun h e ↦ h (by rw [← recover i w, e, zero_pow (NeZero.ne _), mul_zero]))
  refine ⟨C.develop i, d, hd, hd', ?_⟩
  intro y hy
  by_cases h : y = C.point i w hw
  · subst y
    simpa only [unfoldAt, ite_true] using A.develop_near i w hw hw'
  obtain ⟨j, v, hv, rfl, hf⟩ := A.lift_fiber hw'.le y hy
  have hv' : ‖v‖ < A.radius := by rw [← norm_fan j, ← hf, norm_fan]; exact hw'
  have hij : i ≠ j := by
    rintro rfl
    have : w = v := by rw [← recover i w, ← recover i v, hf]
    subst v
    exact h rfl
  have hs := opposite hf hij h0
  have hp := C.develop_mul hs (fan i w)
  rw [C.develop_fan i w hw, hf, C.develop_fan j v hv] at hp
  have hnz : ∀ᶠ z in 𝓝 (C.point j v hv), z.val ≠ 0 :=
    (continuous_subtypeVal.continuousAt.eventually_ne (C.point_ne_zero j v hv))
  filter_upwards [A.develop_near j v hv hv', hnz] with z hz hz'
  rw [unfoldAt, ite_eq_right h, eq_div_iff hz', hp, ← hz, C.develop_mul hs]

end Cut
end Cycle
end Teichmuller.SurfaceModels.HandlePair
end
