module

public import Teichmuller.ClassificationWinding
public import Teichmuller.ReferencePolygon

/-!
# The abelianized fundamental group of the closed handle polygon

Each pair of edges contributes a loop. Their independence is detected by
functions supported on a single four-edge block, extended over the disk and
then read modulo one.
-/

@[expose] public noncomputable section
open Set Topology
open scoped unitInterval
namespace Teichmuller.SurfaceModels.HandlePair

open Polygon

variable {p : ℕ}

local instance diskContractible : ContractibleSpace Disc :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩

local instance diskLocallyPathConnected : LocallyPathConnectedSpace Disc :=
  (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace

local instance modelPathConnected (p : ℕ) : PathConnectedSpace (Quot (HandlePair p)) :=
  (isQuotientMap_glue p).surjective.pathConnectedSpace (isQuotientMap_glue p).continuous

private def q (p : ℕ) : C(Disc, Quot (HandlePair p)) :=
  ⟨glue p, (isQuotientMap_glue p).continuous⟩

private def first (i : Fin p ⊕ Fin p) (x : I) : Disc :=
  match i with
  | .inl i => boundary ((4 * i + x) / (4 * p))
  | .inr i => boundary ((4 * i + 1 + x) / (4 * p))

private def second (i : Fin p ⊕ Fin p) (x : I) : Disc :=
  match i with
  | .inl i => boundary ((4 * i + 3 - x) / (4 * p))
  | .inr i => boundary ((4 * i + 4 - x) / (4 * p))

private theorem identify (i : Fin p ⊕ Fin p) (x : I) :
    q p (first i x) = q p (second i x) := by
  cases i with
  | inl i => exact Quot.sound (HandlePair.a x i)
  | inr i => exact Quot.sound (HandlePair.b x i)

private theorem factors {A : Type} {F : Disc → A}
    (h : ∀ i : Fin p ⊕ Fin p, ∀ t : I, F (first i t) = F (second i t)) :
    Function.FactorsThrough F (q p) := by
  have hh : ∀ x y, HandlePair p x y → F x = F y := by
    intro x y hxy
    cases hxy with
    | a t i => exact h (.inl i) t
    | b t i => exact h (.inr i) t
  intro x y hxy
  exact congrArg (Quot.lift F hh) hxy

private def generator (i : Fin p ⊕ Fin p) : LoopGroup (glue p centre) :=
  jump (q p) centre (first i 0) (second i 0) (identify i 0)

private theorem generator_eq (i : Fin p ⊕ Fin p) (t : I) :
    jump (q p) centre (first i t) (second i t) (identify i t) = generator i := by
  have hc : Continuous boundary := Continuous.subtype_mk
    (continuous_subtypeVal.comp Real.continuous_fourierChar) _
  apply jump_eq_along (q p) centre (first i) (second i) _ _ (identify i)
  · cases i <;> unfold first <;> fun_prop
  · cases i <;> unfold second <;> fun_prop

private theorem generator_ext [ChartedSpace ℂ (Quot (HandlePair p))]
    {A : Type} [AddCommGroup A] {φ ψ : LoopGroup (glue p centre) →+ A}
    (h : ∀ i, φ (generator i) = ψ (generator i)) : φ = ψ := by
  let a := PathConnectedSpace.somePath (q p centre)
  apply sub_eq_zero.mp
  apply character_zero a (φ - ψ) (q p) centre (isQuotientMap_glue p)
  apply factors
  intro i t
  apply sub_eq_zero.mp
  rw [← jump_eq (q p) centre a (φ - ψ) _ _ (identify i t), generator_eq]
  exact sub_eq_zero.mpr (h i)

/-- Piecewise linear, increasing on the first unit interval, constant on
the next, and decreasing on the last. -/
private def trapezoid (u : ℝ) := max 0 (min 1 (min u (3 - u)))

private theorem trapezoid_left {u : ℝ} (h : u ≤ 0) : trapezoid u = 0 :=
  max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans h))

private theorem trapezoid_right {u : ℝ} (h : 3 ≤ u) : trapezoid u = 0 :=
  max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))

private theorem trapezoid_rising {u : ℝ} (hl : 0 ≤ u) (hr : u ≤ 1) :
    trapezoid u = u := by
  unfold trapezoid
  rw [min_eq_left (show u ≤ 3 - u by linarith), min_eq_right hr, max_eq_right hl]

private theorem trapezoid_flat {u : ℝ} (hl : 1 ≤ u) (hr : u ≤ 2) :
    trapezoid u = 1 := by
  unfold trapezoid
  rw [min_eq_left (le_min hl (by linarith)), max_eq_right zero_le_one]

private theorem trapezoid_falling {u : ℝ} (hl : 2 ≤ u) (hr : u ≤ 3) :
    trapezoid u = 3 - u := by
  unfold trapezoid
  rw [min_eq_right (show 3 - u ≤ u by linarith), min_eq_right (by linarith),
    max_eq_right (by linarith)]

private def block (a b : ℝ) (u : ℝ) := b * trapezoid u - a * trapezoid (u - 1)

private theorem block_outside (a b : ℝ) {u : ℝ} (hu : u ≤ 0 ∨ 4 ≤ u) :
    block a b u = 0 := by
  unfold block
  rcases hu with h | h
  · rw [trapezoid_left h, trapezoid_left (by linarith), mul_zero, mul_zero, sub_self]
  · rw [trapezoid_right (show 3 ≤ u by linarith), trapezoid_right (by linarith),
      mul_zero, mul_zero, sub_self]

private theorem block_a (a b : ℝ) (x : I) : block a b x - block a b (3 - x) = a := by
  have ⟨hl, hr⟩ := x.property
  unfold block
  rw [trapezoid_rising hl hr, trapezoid_left (by linarith), trapezoid_falling (by linarith)
    (by linarith), trapezoid_flat (by linarith) (by linarith)]
  ring

private theorem block_b (a b : ℝ) (x : I) : block a b (1 + x) - block a b (4 - x) = b := by
  have ⟨hl, hr⟩ := x.property
  unfold block
  rw [trapezoid_flat (by linarith) (by linarith), add_sub_cancel_left, trapezoid_rising hl hr,
    trapezoid_right (by linarith), trapezoid_falling (by linarith) (by linarith)]
  ring

private theorem block_value (i j : Fin p) (a b : ℝ)
    (u : ℝ) (hl : 0 ≤ u) (hr : u ≤ 4) :
    block a b (4 * j + u - 4 * i) = if j = i then block a b u else 0 := by
  rcases lt_trichotomy j i with h | h | h
  · have hji : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    rw [ite_eq_right h.ne]
    exact block_outside _ _ (Or.inl (by linarith))
  · subst j
    simp
  · have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    rw [ite_eq_right h.ne']
    exact block_outside _ _ (Or.inr (by linarith))

private theorem block_extension (i : Fin p) (a b : ℤ) :
    ∃ F : C(Disc, ℝ), ∀ (j : Fin p) u, 0 ≤ u → u ≤ 4 →
      F (boundary ((4 * j + u) / (4 * p))) =
        if j = i then block a b u else 0 := by
  have hi : (i : ℝ) + 1 ≤ p := by exact_mod_cast i.isLt
  have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
  have hp : 0 < (4 : ℝ) * p := by linarith
  let f (t : ℝ) := block a b (4 * p * t - 4 * i)
  have hc : Continuous f := by unfold f block trapezoid; fun_prop
  have he : f 0 = f 1 := by
    unfold f
    rw [block_outside _ _ (Or.inl (by linarith)), block_outside _ _ (Or.inr (by linarith))]
  obtain ⟨F, hF⟩ := boundary_extension f hc he
  refine ⟨F, ?_⟩
  intro j u hl hr
  have hj : (j : ℝ) + 1 ≤ p := by exact_mod_cast j.isLt
  have hmem : (4 * (j : ℝ) + u) / (4 * p) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by positivity) hp.le, ?_⟩
    rw [div_le_one hp]
    linarith
  rw [hF _ hmem]
  unfold f
  rw [mul_div_cancel₀ _ hp.ne']
  exact block_value i j _ _ u hl hr

private theorem boundary_dual (i : Fin p) (a b : ℤ) :
    ∃ F : C(Disc, ℝ), ∀ (j : Fin p ⊕ Fin p) (t : I),
      F (first j t) - F (second j t) = (↑(Sum.elim
        (fun k => if k = i then a else 0) (fun k => if k = i then b else 0) j) : ℝ) := by
  obtain ⟨F, hF⟩ := block_extension i a b
  refine ⟨F, fun j t => ?_⟩
  have ⟨hl, hr⟩ := t.property
  cases j with
  | inl j =>
    simp only [first, second]
    rw [show 4 * (j : ℝ) + 3 - t = 4 * j + (3 - t) by ring,
      hF j t hl (by linarith), hF j (3 - t) (by linarith) (by linarith)]
    by_cases h : j = i <;> simp [h, block_a]
  | inr j =>
    simp only [first, second]
    rw [show 4 * (j : ℝ) + 1 + t = 4 * j + (1 + t) by ring,
      show 4 * (j : ℝ) + 4 - t = 4 * j + (4 - t) by ring,
      hF j (1 + t) (by linarith) (by linarith), hF j (4 - t) (by linarith) (by linarith)]
    by_cases h : j = i <;> simp [h, block_b]

private theorem dual (i : Fin p ⊕ Fin p) :
    ∃ φ : LoopGroup (glue p centre) →+ ℤ,
      ∀ j, φ (generator j) = if j = i then 1 else 0 := by
  have aux : ∃ F : C(Disc, ℝ), ∀ (j : Fin p ⊕ Fin p) (t : I),
      F (first j t) - F (second j t) = if j = i then 1 else 0 := by
    cases i with
    | inl i =>
      obtain ⟨F, hF⟩ := boundary_dual i 1 0
      exact ⟨F, fun j t => by rw [hF]; cases j <;> simp⟩
    | inr i =>
      obtain ⟨F, hF⟩ := boundary_dual i 0 1
      exact ⟨F, fun j t => by rw [hF]; cases j <;> simp⟩
  obtain ⟨F, hF⟩ := aux
  have hfac : Function.FactorsThrough (fun z => (F z : AddCircle (1 : ℝ))) (q p) := by
    apply factors
    intro j t
    apply sub_eq_zero.mp
    rw [← AddCircle.coe_sub, hF]
    split <;> simp [AddCircle.coe_period]
  obtain ⟨φ, hφ⟩ := winding_exists (q p) centre (isQuotientMap_glue p) F hfac
  refine ⟨φ, fun j => ?_⟩
  have hv := hφ (first j 0) (second j 0) (identify j 0)
  rw [hF] at hv
  change (φ (generator j) : ℝ) = _ at hv
  exact_mod_cast hv

/-- For a closed handle polygon with surface charts, the edge jumps
are a basis for the free abelian group of rank twice the number of handles.
The charts are only used to supply simply connected neighbourhoods. -/
theorem loopGroup (p : ℕ) [ChartedSpace ℂ (Quot (HandlePair p))] :
    Nonempty (LoopGroup (glue p centre) ≃+ (Fin (2 * p) → ℤ)) := by
  choose φ hφ using fun i : Fin p ⊕ Fin p => dual i
  let R : LoopGroup (glue p centre) →+ (Fin p ⊕ Fin p → ℤ) := AddMonoidHom.pi φ
  let L : (Fin p ⊕ Fin p → ℤ) →+ LoopGroup (glue p centre) :=
    { toFun := fun x => ∑ i, x i • generator i
      map_zero' := by simp
      map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib] }
  have hL : L.comp R = AddMonoidHom.id _ := by
    apply generator_ext
    intro i
    change (∑ j, φ j (generator i) • generator j) = generator i
    rw [Fintype.sum_eq_single i]
    · simp [hφ]
    · intro j hji
      simp [hφ, hji.symm]
  have hR (x : Fin p ⊕ Fin p → ℤ) : R (L x) = x := by
    funext i
    change φ i (∑ j, x j • generator j) = x i
    rw [map_sum, Fintype.sum_eq_single i]
    · simp [map_zsmul, hφ]
    · intro j hji
      simp [map_zsmul, hφ, hji]
  have hb : Function.Bijective R :=
    ⟨(show Function.LeftInverse L R from fun x => DFunLike.congr_fun hL x).injective,
      (show Function.RightInverse L R from hR).surjective⟩
  let e : Fin p ⊕ Fin p ≃ Fin (2 * p) := finSumFinEquiv.trans (finCongr (two_mul p).symm)
  let E : (Fin p ⊕ Fin p → ℤ) ≃+ (Fin (2 * p) → ℤ) :=
    { e.arrowCongr (Equiv.refl ℤ) with map_add' := fun _ _ => rfl }
  exact ⟨(AddEquiv.ofBijective R hb).trans E⟩

/-- A reference homeomorphic to the standard orientable polygon determines
its index, without assuming any classification statement. -/
theorem genus_eq {g : ℕ} (R : Reference g) (e : Quot (HandlePair p) ≃ₜ R.carrier) :
    p = g := by
  let : ChartedSpace ℂ (Quot (HandlePair p)) := e.symm.chartedSpace
  exact R.genus_eq_of_rank e ⟨glue p centre, loopGroup p⟩

end Teichmuller.SurfaceModels.HandlePair
end
