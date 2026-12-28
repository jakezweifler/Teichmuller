module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Subpath

/-!
# A two-set criterion for simple connectedness

Subdivide a path using the cover. When passing from one member of the cover
to the other, replace the initial path by a path in the intersection. This
is the simply connected case of the Seifert–van Kampen theorem.
-/

public section

namespace Teichmuller
open Set

variable {X : Type*} [TopologicalSpace X] {U V : Set X} {b x y : X}

/-- Two paths in a simply connected subspace are homotopic in the ambient space. -/
theorem homotopic_of_range_subset (hU : IsSimplyConnected U) {p q : Path b x}
    (hp : range p ⊆ U) (hq : range q ⊆ U) : p.Homotopic q := by
  have hb : b ∈ U := hp ⟨0, p.source⟩
  have hx : x ∈ U := hp ⟨1, p.target⟩
  let lift (r : Path b x) (hr : range r ⊆ U) : Path (⟨b, hb⟩ : U) ⟨x, hx⟩ :=
    { toFun := fun t ↦ ⟨r t, hr (mem_range_self _)⟩
      continuous_toFun := r.continuous.subtype_mk _
      source' := Subtype.ext r.source
      target' := Subtype.ext r.target }
  let := hU.simplyConnectedSpace
  exact (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    ⟨Subtype.val, continuous_subtypeVal⟩

private def Represented (U : Set X) (p : Path b x) : Prop :=
  ∃ q : Path b x, range q ⊆ U ∧ p.Homotopic q

private theorem extend_represented (hU : IsSimplyConnected U)
    (hUV : IsPathConnected (U ∩ V)) (hb : b ∈ U ∩ V) {p : Path b x} {r : Path x y}
    (hp : Represented U p ∨ Represented V p) (hr : range r ⊆ V) :
    Represented V (p.trans r) := by
  have hpV : Represented V p := by
    rcases hp with ⟨q, hq, hpq⟩ | h
    · have hx : x ∈ U ∩ V := ⟨hq ⟨1, q.target⟩, hr ⟨0, r.source⟩⟩
      obtain ⟨s, hs⟩ := hUV.joinedIn _ hb _ hx
      exact ⟨s, range_subset_iff.mpr fun t ↦ (hs t).2,
        hpq.trans (homotopic_of_range_subset hU hq
          (range_subset_iff.mpr fun t ↦ (hs t).1))⟩
    · exact h
  obtain ⟨q, hq, hpq⟩ := hpV
  exact ⟨q.trans r, by rw [Path.trans_range]; exact union_subset hq hr, hpq.hcomp (.refl _)⟩

private theorem loop_represented (oU : IsOpen U) (oV : IsOpen V) (cover : U ∪ V = univ)
    (hU : IsSimplyConnected U) (hV : IsSimplyConnected V)
    (hUV : IsPathConnected (U ∩ V)) (hb : b ∈ U ∩ V) (γ : Path b b) :
    γ.Homotopic (.refl b) := by
  let A : Bool → Set X := fun i ↦ if i then U else V
  have oA (i) : IsOpen (γ ⁻¹' A i) := by
    cases i
    · exact oV.preimage γ.continuous
    · exact oU.preimage γ.continuous
  have cA : univ ⊆ ⋃ i, γ ⁻¹' A i := by
    intro t _
    have : γ t ∈ U ∪ V := by rw [cover]; trivial
    rcases this with h | h
    · exact mem_iUnion.mpr ⟨true, h⟩
    · exact mem_iUnion.mpr ⟨false, h⟩
  obtain ⟨t, ht, hm, ⟨m, hstop⟩, hs⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval oA cA
  have h₀ : γ 0 ∈ U ∩ V := γ.source.symm ▸ hb
  have rep (n : ℕ) : Represented U (γ.subpath 0 (t n)) ∨
      Represented V (γ.subpath 0 (t n)) := by
    induction n with
    | zero =>
      rw [ht, Path.subpath_self]
      exact .inl ⟨_, range_subset_iff.mpr fun _ ↦ h₀.1, .refl _⟩
    | succ n ih =>
      obtain ⟨i, hi⟩ := hs n
      have hr : range (γ.subpath (t n) (t (n+1))) ⊆ A i := by
        rw [Path.range_subpath_of_le _ _ _ (hm (Nat.le_succ _))]
        exact image_subset_iff.mpr hi
      have hc := (Path.Homotopic.subpath_trans_subpath γ 0 (t n) (t (n+1))).symm
      cases i
      · obtain ⟨q, hq, h⟩ := extend_represented hU hUV h₀ ih hr
        exact .inr ⟨q, hq, hc.trans h⟩
      · obtain ⟨q, hq, h⟩ := extend_represented hV (by rw [inter_comm]; exact hUV)
          ⟨h₀.2, h₀.1⟩ ih.symm hr
        exact .inl ⟨q, hq, hc.trans h⟩
  have h := rep m
  rw [hstop m le_rfl, Path.subpath_zero_one] at h
  rcases h with ⟨q, hq, hpq⟩ | ⟨q, hq, hpq⟩
  · exact hpq.trans (homotopic_of_range_subset hU hq
      (q := (Path.refl b).cast γ.source γ.target) (range_subset_iff.mpr fun _ ↦ hb.1))
  · exact hpq.trans (homotopic_of_range_subset hV hq
      (q := (Path.refl b).cast γ.source γ.target) (range_subset_iff.mpr fun _ ↦ hb.2))

/-- A union of two simply connected opens with path-connected intersection
is simply connected. -/
theorem simplyConnectedSpace_of_two_opens (oU : IsOpen U) (oV : IsOpen V)
    (cover : U ∪ V = univ) (hU : IsSimplyConnected U) (hV : IsSimplyConnected V)
    (hUV : IsPathConnected (U ∩ V)) : SimplyConnectedSpace X := by
  have hpc := hU.isPathConnected.union hV.isPathConnected hUV.nonempty
  rw [cover] at hpc
  let : PathConnectedSpace X := pathConnectedSpace_iff_univ.mpr hpc
  obtain ⟨b, hb⟩ := hUV.nonempty
  have aux (g : FundamentalGroup X b) : g = 1 := by
    have he : g.asHom = Path.Homotopic.Quotient.refl b := by
      obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
      change FundamentalGroup.toPath g = _
      rw [← hγ]
      exact Path.Homotopic.Quotient.eq.mpr (loop_represented oU oV cover hU hV hUV hb γ)
    exact congrArg FundamentalGroup.fromPath he
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, fun x γ ↦ ?_⟩
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x b
  have he : (FundamentalGroup.fromPath (.mk γ) : FundamentalGroup X x) = 1 :=
    e.injective ((aux _).trans (map_one e).symm)
  exact Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath he)

end Teichmuller

