module

public import Teichmuller.ReferenceEdges
public import Teichmuller.ReferenceSectors

/-!
# The cyclic neighborhoods of the polygon

A non-corner boundary fiber has two incident half-discs. The unique vertex
has `4*p`. We enumerate these half-discs in the order in which their boundary
rays meet, keeping the angular displacement in radians.
-/

@[expose] public noncomputable section
open Set Topology Complex
open scoped Real
namespace Teichmuller.SurfaceModels.HandlePair
open Sectors

variable {p k : ℕ}

def vertex (p : ℕ) := glue p (boundary 0)

theorem glue_corner_eq_vertex [NeZero p] (e : Edge p) : glue p (corner e) = vertex p := by
  rw [glue_corner e ((serial p).symm 0)]
  simp [vertex, corner, arc]

theorem reflect_vertex (p : ℕ) : reflect p (vertex p) = vertex p := by
  rw [vertex, reflect_glue, conjugate_boundary, sub_zero, boundary_one]

/-- Positive angular displacement on the boundary. -/
def rim (c : Disc) (a : ℝ) : Disc :=
  ⟨c.val * exp (a * I), by
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_exp_ofReal_mul_I, mul_one]
      using c.property⟩

def step (p : ℕ) : ℝ := 2 * π / (4 * p)

theorem step_pos (p : ℕ) [NeZero p] : 0 < step p := by
  have hp := NeZero.pos p
  unfold step
  positivity

theorem rim_arc (e : Edge p) (t a : ℝ) :
    rim (arc e t) a = arc e (t + a / step p) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt e.1.isLt
  apply Subtype.ext
  change (↑(Real.fourierChar _) : ℂ) * exp (a * I) = ↑(Real.fourierChar _)
  rw [Real.fourierChar_apply, Real.fourierChar_apply, ← exp_add, ← add_mul, ← ofReal_add]
  congr 3
  unfold step
  have hπ := Real.pi_pos
  field_simp
  ring

/-- Incidence data of the half-discs at a boundary fiber. -/
structure Cycle (p k : ℕ) where
  c : Index k → Disc
  injective : Function.Injective c
  norm (i) : ‖(c i).val‖ = 1
  simple (i) : k = 1 ∨ glue p (c i) = vertex p
  fiber (i) (y) : glue p (c i) = glue p y ↔ y ∈ range c
  limit : ℝ
  pos : 0 < limit
  seam {i j} (h : Next i j) {r : ℝ} (hr : 0 < r) (hr' : r < limit) (y : Disc) :
    glue p (rim (c i) r) = glue p y ↔ y = rim (c i) r ∨ y = rim (c j) (-r)

variable [NeZero p]

private theorem arc_seam (e : Edge p) {t r : ℝ} (h : t + r / step p ∈ Ioo 0 1) (y : Disc) :
    glue p (rim (arc e t) r) = glue p y ↔
      y = rim (arc e t) r ∨ y = rim (arc (mate e) (1 - t)) (-r) := by
  rw [rim_arc, rim_arc, edge_fiber e h, neg_div, ← sub_eq_add_neg, sub_add_eq_sub_sub]

/-- Cyclic data for a point along an open edge. -/
def edgeCycle (e : Edge p) (t : ℝ) (ht : t ∈ Ioo 0 1) : Cycle p 1 where
  c := ![arc e t, arc (mate e) (1 - t)]
  injective := by
    have h : arc e t ≠ arc (mate e) (1 - t) := by
      intro he
      exact mate_ne e (arc_inj (Ioo_subset_Ico_self ht)
        ⟨sub_nonneg.mpr ht.2.le, sub_lt_self _ ht.1⟩ he).1.symm
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h hij).elim
    · exact (h hij.symm).elim
    · rfl
  norm := by intro i; fin_cases i <;> exact arc_norm _ _
  simple := fun _ ↦ .inl rfl
  fiber := by
    intro i y
    have hr : y ∈ range ![arc e t, arc (mate e) (1 - t)] ↔
        y = arc e t ∨ y = arc (mate e) (1 - t) := by
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact .inl rfl
        · exact .inr rfl
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    fin_cases i
    · exact (edge_fiber e ht y).trans hr.symm
    · change glue p (arc (mate e) (1-t)) = glue p y ↔ _
      rw [← glue_mate e (Ioo_subset_Icc_self ht)]
      exact (edge_fiber e ht y).trans hr.symm
  limit := min t (1 - t) * step p
  pos := mul_pos (lt_min ht.1 (sub_pos.mpr ht.2)) (step_pos p)
  seam := by
    intro i j h r hr hr' y
    have h₁ := div_pos hr (step_pos p)
    have h₂ := (div_lt_iff₀ (step_pos p)).mpr hr'
    have h₃ := lt_min_iff.mp h₂
    fin_cases i <;> fin_cases j
    · exact False.elim ((by unfold Next; decide : ¬Next (0 : Index 1) 0) h)
    · exact arc_seam e (t := t) (r := r) ⟨by linarith [ht.1], by linarith [h₃.2]⟩ y
    · have h' := arc_seam (mate e) (t := 1-t) (r := r)
        ⟨by linarith [ht.2], by linarith [h₃.1]⟩ y
      rw [mate_mate, sub_sub_cancel] at h'
      exact h'
    · exact False.elim ((by unfold Next; decide : ¬Next (1 : Index 1) 1) h)

/-- Number the corners in their order around the unique vertex. -/
def cornerIndex (p : ℕ) : Edge p ≃ Index (2 * p) :=
  (sector p).trans (finCongr (by omega))

theorem cornerIndex_next (e : Edge p) :
    Next (cornerIndex p e) (cornerIndex p (following (mate e))) := by
  rcases sector_following_mate e with h | ⟨h₁, h₂⟩
  · exact .inl h.symm
  · exact .inr ⟨h₂.trans (by omega), h₁⟩

/-- Cyclic data at the common vertex. -/
def vertexCycle (p : ℕ) [NeZero p] : Cycle p (2*p) where
  c i := corner ((cornerIndex p).symm i)
  injective := by
    intro i j h
    exact (cornerIndex p).symm.injective
      (arc_inj (t := 0) (s := 0) ⟨le_rfl, zero_lt_one⟩ ⟨le_rfl, zero_lt_one⟩ h).1
  norm := fun _ ↦ arc_norm _ _
  simple := fun _ ↦ .inr (glue_corner_eq_vertex _)
  fiber := by
    intro i y
    rw [corner_fiber]
    exact ⟨fun ⟨e, h⟩ ↦ ⟨cornerIndex p e, by simpa using h⟩, fun ⟨j, h⟩ ↦ ⟨_, h⟩⟩
  limit := step p
  pos := step_pos p
  seam := by
    intro i j h r hr hr' y
    let e := (cornerIndex p).symm i
    have hj : (cornerIndex p).symm j = following (mate e) := by
      have h' := cornerIndex_next e
      rw [show cornerIndex p e = i from (cornerIndex p).apply_symm_apply i] at h'
      exact (cornerIndex p).symm_apply_eq.mpr (h.unique h')
    change glue p (rim (corner e) r) = glue p y ↔
      y = rim (corner e) r ∨ y = rim (corner ((cornerIndex p).symm j)) (-r)
    rw [hj, ← arc_endpoint]
    have h' := arc_seam e (t := 0) (r := r)
      (by rw [zero_add]; exact ⟨div_pos hr (step_pos p), (div_lt_one (step_pos p)).mpr hr'⟩) y
    rw [sub_zero] at h'
    exact h'

end Teichmuller.SurfaceModels.HandlePair
end
