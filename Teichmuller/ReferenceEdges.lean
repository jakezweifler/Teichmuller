module

public import Teichmuller.ReferencePolygon
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Fibers of the closed orientable polygon

Every open edge is identified with just its mate. The cyclic order of the
corners at the unique vertex runs through edges 0, 3, 2, 1 of each handle
in turn. The description of the fibers gives a closed equivalence relation.
-/

@[expose] public noncomputable section
open Set Topology Complex
namespace Teichmuller.SurfaceModels.HandlePair

variable {p : ℕ}

abbrev Edge (p : ℕ) := Fin p × Fin 4

/-- The index in the boundary traversal. -/
def serial (p : ℕ) : Edge p ≃ Fin (p * 4) := finProdFinEquiv

/-- The index in the cyclic order of sectors around the glued vertex. -/
def sector (p : ℕ) : Edge p ≃ Fin (p * 4) where
  toFun e := serial p (e.1, -e.2)
  invFun n := ((serial p).symm n |>.1, -((serial p).symm n).2)
  left_inv := by intro e; simp
  right_inv := by intro n; simp

theorem serial_val (e : Edge p) : (serial p e).val = e.2.val + 4 * e.1.val := rfl

theorem sector_val (e : Edge p) : (sector p e).val = (-e.2).val + 4 * e.1.val := rfl

def mate (e : Edge p) : Edge p := (e.1, e.2 + 2)

@[simp] theorem mate_mate (e : Edge p) : mate (mate e) = e := by
  have h : ∀ k : Fin 4, k + 2 + 2 = k := by decide
  exact Prod.ext rfl (h e.2)

theorem mate_ne (e : Edge p) : mate e ≠ e := by
  rcases e with ⟨i, j⟩
  have h : j + 2 ≠ j := by fin_cases j <;> decide
  exact fun eq ↦ h (congrArg Prod.snd eq)

/-- Positive parametrization of one edge. -/
def arc (e : Edge p) (t : ℝ) : Disc := boundary (((serial p e).val + t) / (4 * p))

def corner (e : Edge p) : Disc := arc e 0

theorem continuous_arc (e : Edge p) : Continuous (arc e) :=
  (Continuous.subtype_mk (continuous_subtypeVal.comp Real.continuous_fourierChar)
    _).comp ((continuous_const.add continuous_id).div_const _)

theorem arc_norm (e : Edge p) (t : ℝ) : ‖(arc e t).val‖ = 1 := Circle.norm_coe _

theorem arc_param (e : Edge p) {t : ℝ} (ht : t ∈ Ico 0 1) :
    ((serial p e).val + t) / (4 * (p : ℝ)) ∈ Ico 0 1 := by
  have h : (↑(serial p e).val : ℝ) + 1 ≤ (p : ℝ) * 4 := by
    exact_mod_cast (serial p e).isLt
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.zero_lt_of_lt e.1.isLt
  refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) ht.1) (by positivity), ?_⟩
  rw [div_lt_one (by positivity)]
  linarith [ht.2]

theorem arc_inj {e f : Edge p} {t s : ℝ} (ht : t ∈ Ico 0 1) (hs : s ∈ Ico 0 1)
    (he : arc e t = arc f s) : e = f ∧ t = s := by
  have h₁ := arc_param e ht
  have h₂ := arc_param f hs
  have h := boundary_parameter he (by linarith [h₁.1, h₂.2]) (by linarith [h₂.1, h₁.2])
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt e.1.isLt
  have heq := (div_left_inj₀ (by positivity : 4 * (p : ℝ) ≠ 0)).mp h
  have hle (a b : ℕ) (h : (a : ℝ) < b + 1) : a ≤ b := by
    have : a < b + 1 := by exact_mod_cast h
    omega
  have hk : e = f := (serial p).injective (Fin.ext
    (le_antisymm (hle _ _ (by linarith [ht.1, hs.2])) (hle _ _ (by linarith [hs.1, ht.2]))))
  subst f
  exact ⟨rfl, add_left_cancel heq⟩

theorem arc_block (i : Fin p) (j : Fin 4) (t : ℝ) :
    arc (i, j) t = boundary ((4 * i + j + t) / (4 * p)) := by
  unfold arc
  rw [serial_val]
  push_cast
  rw [add_comm (j.val : ℝ)]

theorem glue_mate (e : Edge p) {t : ℝ} (ht : t ∈ Icc 0 1) :
    glue p (arc e t) = glue p (arc (mate e) (1 - t)) := by
  rcases e with ⟨i, j⟩
  have ha (s : ℝ) (hs : s ∈ Icc 0 1) :
      glue p (arc (i, 0) s) = glue p (arc (i, 2) (1 - s)) := by
    rw [arc_block, arc_block]
    norm_num
    rw [show 4 * (i.val : ℝ) + 2 + (1 - s) = 4 * i + 3 - s by ring]
    exact Quot.sound (.a ⟨s, hs⟩ i)
  have hb (s : ℝ) (hs : s ∈ Icc 0 1) :
      glue p (arc (i, 1) s) = glue p (arc (i, 3) (1 - s)) := by
    rw [arc_block, arc_block]
    norm_num
    rw [show 4 * (i.val : ℝ) + 3 + (1 - s) = 4 * i + 4 - s by ring]
    exact Quot.sound (.b ⟨s, hs⟩ i)
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  fin_cases j
  · exact ha t ht
  · exact hb t ht
  · have h := (ha (1 - t) ht').symm
    rw [sub_sub_cancel] at h
    exact h
  · have h := (hb (1 - t) ht').symm
    rw [sub_sub_cancel] at h
    exact h

variable [NeZero p]

/-- The edge after `e` in the boundary traversal. -/
def following (e : Edge p) : Edge p :=
  if e.2 = 3 then (e.1 + 1, 0) else (e.1, e.2 + 1)

private theorem block_next (i : Fin p) :
    (i + 1).val = i.val + 1 ∨ (i + 1).val = 0 ∧ i.val + 1 = p := by
  have hp := NeZero.pos p
  rw [Fin.val_add, Fin.val_one']
  by_cases h : p = 1
  · subst p
    simp
  rw [Nat.mod_eq_of_lt (by omega : 1 < p)]
  by_cases h' : i.val + 1 = p
  · exact .inr ⟨by rw [h', Nat.mod_self], h'⟩
  exact .inl (Nat.mod_eq_of_lt (by omega))

theorem serial_following (e : Edge p) :
    (serial p (following e)).val = (serial p e).val + 1 ∨
      (serial p (following e)).val = 0 ∧ (serial p e).val + 1 = p * 4 := by
  rcases e with ⟨i, j⟩
  have h := block_next i
  fin_cases j <;> norm_num [following, serial_val] <;>
    (try simp only [Fin.ext_iff, Fin.val_zero]) <;> omega

theorem sector_following_mate (e : Edge p) :
    (sector p (following (mate e))).val = (sector p e).val + 1 ∨
      (sector p (following (mate e))).val = 0 ∧ (sector p e).val + 1 = p * 4 := by
  rcases e with ⟨i, j⟩
  have h := block_next i
  fin_cases j <;> norm_num [following, mate, sector_val, Fin.val_neg] <;>
    (try simp only [Fin.ext_iff, Fin.val_zero]) <;> omega

theorem boundary_one : boundary 1 = boundary 0 := by
  suffices Real.fourierChar 1 = Real.fourierChar 0 from
    Subtype.ext (congrArg (fun z : Circle ↦ (z : ℂ)) this)
  rw [Real.fourierChar_apply', Real.fourierChar_apply', Circle.exp_eq_exp]
  exact ⟨1, by push_cast; ring⟩

theorem arc_endpoint (e : Edge p) : arc e 1 = corner (following e) := by
  unfold corner arc
  rw [add_zero]
  rcases serial_following e with h | ⟨h₁, h₂⟩
  · rw [h, Nat.cast_add, Nat.cast_one]
  · have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
    have h₃ : ((serial p e).val : ℝ) + 1 = (p : ℝ) * 4 := by exact_mod_cast h₂
    rw [h₃, mul_comm (p : ℝ), div_self (by positivity), h₁, Nat.cast_zero, zero_div]
    exact boundary_one

theorem glue_corner_step (e : Edge p) :
    glue p (corner e) = glue p (corner (following (mate e))) := by
  simpa only [corner, sub_zero, arc_endpoint] using glue_mate e (left_mem_Icc.mpr zero_le_one)

theorem glue_corner (e f : Edge p) : glue p (corner e) = glue p (corner f) := by
  have aux (n : ℕ) (hn : n < p * 4) :
      glue p (corner ((sector p).symm ⟨n, hn⟩)) = glue p (corner ((sector p).symm 0)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let a := (sector p).symm ⟨n, by omega⟩
      have ha : (sector p a).val = n := by simp [a]
      have hb : (sector p).symm ⟨n+1, hn⟩ = following (mate a) := by
        apply (sector p).injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        have hs := sector_following_mate a
        simp only [ha] at hs
        exact (hs.resolve_right fun h ↦ hn.ne h.2).symm
      rw [hb, ← glue_corner_step]
      exact ih (by omega)
  simpa using (aux _ (sector p e).isLt).trans (aux _ (sector p f).isLt).symm

/-- The identified pairs consist of the diagonal, the full corner
relation and the two-point fibers on open edges. -/
def Same (p : ℕ) (x y : Disc) : Prop := x = y ∨
  (x ∈ range (corner (p := p)) ∧ y ∈ range (corner (p := p))) ∨
  ∃ (e : Edge p) (t : ℝ), t ∈ Ioo 0 1 ∧ x = arc e t ∧ y = arc (mate e) (1 - t)

private theorem rev_open {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩

omit [NeZero p] in
theorem arc_not_corner (e : Edge p) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    arc e t ∉ range (corner (p := p)) := by
  rintro ⟨f, h⟩
  have he := arc_inj (e := f) (t := 0) ⟨le_rfl, zero_lt_one⟩
    (Ioo_subset_Ico_self ht) h
  exact ht.1.ne he.2

private theorem same_equiv (p : ℕ) : Equivalence (Same p) := by
  refine ⟨fun x ↦ .inl rfl, ?_, ?_⟩
  · rintro x y (rfl | ⟨hx, hy⟩ | ⟨e, t, ht, rfl, rfl⟩)
    · exact .inl rfl
    · exact .inr (.inl ⟨hy, hx⟩)
    · exact .inr (.inr ⟨mate e, 1 - t, rev_open ht, rfl, by rw [mate_mate, sub_sub_cancel]⟩)
  · intro x y z hxy hyz
    rcases hxy with rfl | ⟨hx, hy⟩ | ⟨e, t, ht, rfl, rfl⟩
    · exact hyz
    · rcases hyz with rfl | ⟨_, hz⟩ | ⟨f, s, hs, rfl, _⟩
      · exact .inr (.inl ⟨hx, hy⟩)
      · exact .inr (.inl ⟨hx, hz⟩)
      · exact (arc_not_corner f hs hy).elim
    · rcases hyz with rfl | ⟨hy, _⟩ | ⟨f, s, hs, heq, rfl⟩
      · exact .inr (.inr ⟨e, t, ht, rfl, rfl⟩)
      · exact (arc_not_corner _ (rev_open ht) hy).elim
      · obtain ⟨rfl, rfl⟩ := arc_inj (Ioo_subset_Ico_self (rev_open ht))
          (Ioo_subset_Ico_self hs) heq
        exact .inl (by rw [mate_mate, sub_sub_cancel])

theorem same_mate (e : Edge p) {t : ℝ} (ht : t ∈ Icc 0 1) :
    Same p (arc e t) (arc (mate e) (1 - t)) := by
  rcases ht.1.eq_or_lt with h | h
  · subst t
    rw [sub_zero, arc_endpoint]
    exact .inr (.inl ⟨⟨e, rfl⟩, mem_range_self _⟩)
  rcases ht.2.eq_or_lt with h' | h'
  · subst t
    rw [sub_self, arc_endpoint]
    exact .inr (.inl ⟨mem_range_self _, ⟨mate e, rfl⟩⟩)
  exact .inr (.inr ⟨e, t, ⟨h, h'⟩, rfl, rfl⟩)

theorem same_of_handlePair {x y : Disc} (h : HandlePair p x y) : Same p x y := by
  cases h with
  | a t i =>
    have h := same_mate (i, 0) t.property
    change Same p (arc (i, 0) t) (arc (i, 2) (1 - t)) at h
    rw [arc_block, arc_block] at h
    norm_num at h
    rw [show 4 * (i.val : ℝ) + 2 + (1 - t) = 4 * i + 3 - t by ring] at h
    exact h
  | b t i =>
    have h := same_mate (i, 1) t.property
    change Same p (arc (i, 1) t) (arc (i, 3) (1 - t)) at h
    rw [arc_block, arc_block] at h
    norm_num at h
    rw [show 4 * (i.val : ℝ) + 3 + (1 - t) = 4 * i + 4 - t by ring] at h
    exact h

theorem glue_eq_iff {x y : Disc} : glue p x = glue p y ↔ Same p x y := by
  constructor
  · intro h
    exact (same_equiv p).eqvGen_iff.mp
      (Relation.EqvGen.mono (fun _ _ ↦ same_of_handlePair) _ _ (Quot.eqvGen_exact h))
  · rintro (rfl | ⟨⟨e, rfl⟩, ⟨f, rfl⟩⟩ | ⟨e, t, ht, rfl, rfl⟩)
    · rfl
    · exact glue_corner _ _
    · exact glue_mate _ (Ioo_subset_Icc_self ht)

theorem edge_fiber (e : Edge p) {t : ℝ} (ht : t ∈ Ioo 0 1) (y : Disc) :
    glue p (arc e t) = glue p y ↔ y = arc e t ∨ y = arc (mate e) (1 - t) := by
  constructor
  · intro h
    rcases glue_eq_iff.mp h with h | ⟨h, _⟩ | ⟨f, s, hs, heq, rfl⟩
    · exact .inl h.symm
    · exact (arc_not_corner e ht h).elim
    · obtain ⟨rfl, rfl⟩ := arc_inj (Ioo_subset_Ico_self ht) (Ioo_subset_Ico_self hs) heq
      exact .inr rfl
  · rintro (rfl | rfl)
    · rfl
    · exact glue_mate _ (Ioo_subset_Icc_self ht)

theorem corner_fiber (e : Edge p) (y : Disc) :
    glue p (corner e) = glue p y ↔ y ∈ range (corner (p := p)) := by
  constructor
  · intro h
    rcases glue_eq_iff.mp h with rfl | ⟨_, h⟩ | ⟨f, s, hs, heq, _⟩
    · exact mem_range_self e
    · exact h
    · exact (arc_not_corner f hs ⟨e, heq⟩).elim
  · rintro ⟨f, rfl⟩
    exact glue_corner _ _

theorem interior_fiber (x y : Disc) (hx : ‖x.val‖ < 1) : glue p x = glue p y ↔ x = y := by
  constructor
  · intro h
    rcases glue_eq_iff.mp h with h | ⟨⟨e, rfl⟩, _⟩ | ⟨e, t, ht, rfl, _⟩
    · exact h
    · exact (hx.ne (arc_norm e 0)).elim
    · exact (hx.ne (arc_norm e t)).elim
  · exact congrArg _

theorem gluing_closed (p : ℕ) [NeZero p] :
    IsClosed {q : Disc × Disc | glue p q.1 = glue p q.2} := by
  let P (e : Edge p) (t : ℝ) := (arc e t, arc (mate e) (1 - t))
  let V := range (corner (p := p))
  have hV : IsClosed V := (finite_range _).isClosed
  have hP (e : Edge p) : IsClosed (P e '' Icc 0 1) :=
    (isCompact_Icc.image ((continuous_arc e).prodMk
      ((continuous_arc (mate e)).comp (continuous_const.sub continuous_id)))).isClosed
  have h : {q : Disc × Disc | glue p q.1 = glue p q.2} =
      diagonal Disc ∪ (V ×ˢ V) ∪ ⋃ e, P e '' Icc 0 1 := by
    ext ⟨x, y⟩
    constructor
    · intro h
      rcases glue_eq_iff.mp h with h | h | ⟨e, t, ht, rfl, rfl⟩
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr (mem_iUnion.mpr ⟨e, t, Ioo_subset_Icc_self ht, rfl⟩)
    · rintro ((h | h) | h)
      · exact glue_eq_iff.mpr (.inl h)
      · exact glue_eq_iff.mpr (.inr (.inl h))
      · obtain ⟨e, t, ht, h⟩ := mem_iUnion.mp h
        change (arc e t, arc (mate e) (1 - t)) = (x, y) at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact glue_mate e ht
  rw [h]
  exact (isClosed_diagonal.union (hV.prod hV)).union (isClosed_iUnion_of_finite hP)

/-- A closed equivalence relation on a compact space has Hausdorff quotient. -/
theorem hausdorff_of_closed_relation {D X : Type*} [TopologicalSpace D] [CompactSpace D]
    [TopologicalSpace X] (q : D → X) (hq : IsQuotientMap q)
    (hr : IsClosed {z : D × D | q z.1 = q z.2}) : T2Space X := by
  have hc : IsClosedMap q := by
    intro s hs
    apply hq.isCoinducing.isClosed_preimage.mp
    have he : q ⁻¹' (q '' s) = Prod.snd '' ((Prod.fst ⁻¹' s) ∩
        {z : D × D | q z.1 = q z.2}) := by
      ext x
      exact ⟨fun ⟨y, hy, he⟩ ↦ ⟨(y, x), ⟨hy, he⟩, rfl⟩,
        fun ⟨⟨y, w⟩, ⟨hy, he⟩, hw⟩ ↦ ⟨y, hy, he.trans (congrArg q hw)⟩⟩
    rw [he]
    exact isClosedMap_snd_of_compactSpace _ ((hs.preimage continuous_fst).inter hr)
  have hproper : IsProperMap q := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hq.continuous, hc, ?_⟩
    intro x
    obtain ⟨d, rfl⟩ := hq.surjective x
    exact (hr.preimage (continuous_id.prodMk (continuous_const (y := d)))).isCompact
  have h : diagonal X = Prod.map q q '' {z : D × D | q z.1 = q z.2} :=
    ((hq.surjective.prodMap hq.surjective).image_preimage (diagonal X)).symm
  rw [t2_iff_isClosed_diagonal, h]
  exact (hproper.prodMap hproper).isClosedMap _ hr

theorem hausdorff (p : ℕ) [NeZero p] : T2Space (Quot (HandlePair p)) :=
  hausdorff_of_closed_relation (glue p) (isQuotientMap_glue p) (gluing_closed p)

/-- Every point of the circle has a unique edge and parameter in the
half-open interval, with a corner assigned to its outgoing edge. -/
theorem exists_arc (p : ℕ) [NeZero p] (z : Disc) (hz : ‖z.val‖ = 1) :
    ∃ (e : Edge p) (t : ℝ), t ∈ Ico 0 1 ∧ arc e t = z := by
  let c : Circle := ⟨z.val, mem_sphere_zero_iff_norm.mpr hz⟩
  have ha : ∃ a ∈ Ico (0 : ℝ) (2 * Real.pi), Circle.exp a = c := by
    by_cases h : 0 ≤ arg c
    · exact ⟨arg c, ⟨h, by linarith [arg_le_pi (c : ℂ), Real.pi_pos]⟩, Circle.exp_arg c⟩
    · exact ⟨arg c + 2 * Real.pi, ⟨by linarith [neg_pi_lt_arg (c : ℂ), Real.pi_pos],
        by linarith⟩, by rw [Circle.exp_add_two_pi, Circle.exp_arg]⟩
  obtain ⟨a, ha, he⟩ := ha
  let u := a / (2 * Real.pi) * (4 * p)
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hu : 0 ≤ u := mul_nonneg (div_nonneg ha.1 (by positivity)) (by positivity)
  have hu' : ⌊u⌋₊ < p * 4 := by
    rw [Nat.floor_lt hu]
    push_cast
    rw [mul_comm (p : ℝ)]
    exact mul_lt_of_lt_one_left (by positivity) ((div_lt_one (by positivity)).mpr ha.2)
  let e := (serial p).symm ⟨⌊u⌋₊, hu'⟩
  refine ⟨e, u - ⌊u⌋₊, ⟨sub_nonneg.mpr (Nat.floor_le hu), Nat.self_sub_floor_lt_one _⟩, ?_⟩
  have h : ((serial p e).val + (u - ⌊u⌋₊)) / (4 * p) = a / (2 * Real.pi) := by
    rw [show (serial p e).val = ⌊u⌋₊ by simp [e], add_sub_cancel]
    exact mul_div_cancel_right₀ _ (by positivity)
  unfold arc
  rw [h]
  apply Subtype.ext
  change (↑(Real.fourierChar (a / (2 * Real.pi))) : ℂ) = (c : ℂ)
  rw [Real.fourierChar_apply', mul_div_cancel₀ _ (by positivity), he]

theorem cases_disc (p : ℕ) [NeZero p] (z : Disc) : ‖z.val‖ < 1 ∨
    (∃ (e : Edge p) (t : ℝ), t ∈ Ioo 0 1 ∧ arc e t = z) ∨ z ∈ range (corner (p := p)) := by
  have h : ‖z.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
  rcases h.lt_or_eq with h | h
  · exact .inl h
  obtain ⟨e, t, ht, rfl⟩ := exists_arc p z h
  rcases ht.1.eq_or_lt with h | h
  · exact .inr (.inr ⟨e, by rw [← h]; rfl⟩)
  exact .inr (.inl ⟨e, t, ⟨h, ht.2⟩, rfl⟩)

end Teichmuller.SurfaceModels.HandlePair
end
