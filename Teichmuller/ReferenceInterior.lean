module

public import Teichmuller.ReferenceFanChart

/-!
# The atlas of a closed orientable polygon

There is one preferred chart for the interior. Use the root coordinates
at the glued boundary points, with two sectors on an open edge and all
`4*p` sectors at the vertex.
-/

@[expose] public noncomputable section
open Set Topology Complex Filter Metric
open scoped Classical
namespace Teichmuller.SurfaceModels.HandlePair

variable {p : ℕ}

/-- Choose one representative in the closed disc. -/
def representative (p : ℕ) (x : Quot (HandlePair p)) : Disc :=
  ((isQuotientMap_glue p).surjective x).choose

theorem glue_representative (p : ℕ) (x : Quot (HandlePair p)) :
    glue p (representative p x) = x :=
  ((isQuotientMap_glue p).surjective x).choose_spec

def asDisc (z : ℂ) : Disc :=
  if h : ‖z‖ < 1 then ⟨z, by rw [mem_closedBall, dist_zero_right]; exact h.le⟩
  else ⟨0, by simp⟩

theorem asDisc_val {z : ℂ} (h : ‖z‖ < 1) : (asDisc z).val = z := by simp [asDisc, h]

theorem continuousOn_asDisc : ContinuousOn asDisc (ball 0 1) := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  exact continuousOn_id.congr fun z hz ↦ asDisc_val (by simpa using hz)

def inside (p : ℕ) : Set (Quot (HandlePair p)) := {x | ‖(representative p x).val‖ < 1}

variable [NeZero p]

theorem representative_interior (p : ℕ) [NeZero p] {x : Disc} (h : ‖x.val‖ < 1) :
    representative p (glue p x) = x :=
  ((interior_fiber _ _ h).mp (glue_representative p _).symm).symm

theorem mem_inside {x : Disc} : glue p x ∈ inside p ↔ ‖x.val‖ < 1 := by
  change ‖(representative p (glue p x)).val‖ < 1 ↔ _
  constructor
  · intro h
    have he := (interior_fiber _ _ h).mp (glue_representative p (glue p x))
    exact he ▸ h
  · intro h
    rwa [representative_interior p h]

theorem isOpen_inside (p : ℕ) [NeZero p] : IsOpen (inside p) := by
  apply (isQuotientMap_glue p).isCoinducing.isOpen_preimage.mp
  have h : glue p ⁻¹' inside p = {x : Disc | ‖x.val‖ < 1} := Set.ext fun _ ↦ mem_inside
  rw [h]
  exact isOpen_lt continuous_subtypeVal.norm continuous_const

/-- Interior coordinate supplied by the original unit disc. -/
def interiorChart (p : ℕ) [NeZero p] : OpenPartialHomeomorph (Quot (HandlePair p)) ℂ where
  source := inside p
  target := ball 0 1
  toFun x := (representative p x).val
  invFun z := glue p (asDisc z)
  map_source' x hx := by rw [mem_ball, dist_zero_right]; exact hx
  map_target' z hz := by
    rw [mem_ball, dist_zero_right] at hz
    rwa [mem_inside, asDisc_val hz]
  left_inv' x hx := by
    have h : asDisc (representative p x).val = representative p x := Subtype.ext (asDisc_val hx)
    rw [h, glue_representative]
  right_inv' z hz := by
    rw [mem_ball, dist_zero_right] at hz
    rw [representative_interior p (show ‖(asDisc z).val‖ < 1 by rwa [asDisc_val hz]),
      asDisc_val hz]
  open_source := isOpen_inside p
  open_target := isOpen_ball
  continuousOn_toFun := by
    rw [(isQuotientMap_glue p).continuousOn_isOpen_iff (isOpen_inside p)]
    exact continuous_subtypeVal.continuousOn.congr fun z hz ↦
      congrArg Subtype.val (representative_interior p (mem_inside.mp hz))
  continuousOn_invFun :=
    (isQuotientMap_glue p).continuous.comp_continuousOn continuousOn_asDisc

theorem interiorChart_apply (p : ℕ) [NeZero p] {x : Disc} (hx : ‖x.val‖ < 1) :
    interiorChart p (glue p x) = x.val := congrArg Subtype.val (representative_interior p hx)

theorem regular_interior (p : ℕ) [NeZero p] : Regular (interiorChart p) := by
  intro x hx _
  refine ⟨id, 1, hasDerivAt_id _, one_ne_zero, ?_⟩
  intro y hy
  have hxy := (interior_fiber _ _ (mem_inside.mp hx)).mp hy
  subst y
  filter_upwards [(isOpen_lt continuous_subtypeVal.norm continuous_const).mem_nhds
    (mem_inside.mp hx)] with z hz
  simpa [unfoldAt] using interiorChart_apply p hz

theorem exists_regular (x : Quot (HandlePair p)) :
    ∃ e : OpenPartialHomeomorph (Quot (HandlePair p)) ℂ, x ∈ e.source ∧ Regular e := by
  obtain ⟨z, rfl⟩ := (isQuotientMap_glue p).surjective x
  rcases cases_disc p z with h | ⟨e, t, ht, rfl⟩ | ⟨e, rfl⟩
  · exact ⟨interiorChart p, mem_inside.mpr h, regular_interior p⟩
  · obtain ⟨A⟩ := (edgeCycle e t ht).exists_cut
    exact ⟨A.chart, A.center_mem 0, A.regular⟩
  · obtain ⟨A⟩ := (vertexCycle p).exists_cut
    have hm := A.center_mem (cornerIndex p e)
    have he : (vertexCycle p).c (cornerIndex p e) = corner e :=
      congrArg corner ((cornerIndex p).symm_apply_apply e)
    rw [he] at hm
    exact ⟨A.chart, hm, A.regular⟩

/-- Use a single preferred chart throughout the interior. -/
def preferred (x : Quot (HandlePair p)) :=
  if x ∈ inside p then interiorChart p else (exists_regular x).choose

theorem preferred_spec (x : Quot (HandlePair p)) : x ∈ (preferred x).source ∧
    Regular (preferred x) := by
  unfold preferred
  split
  · exact ⟨by assumption, regular_interior p⟩
  · exact (exists_regular x).choose_spec

/-- The atlas of charts with holomorphic changes to the unfolded disc. -/
abbrev charts (p : ℕ) [NeZero p] : ChartedSpace ℂ (Quot (HandlePair p)) where
  atlas := {e | Regular e}
  chartAt := preferred
  mem_chart_source x := (preferred_spec x).1
  chart_mem_atlas x := (preferred_spec x).2

end Teichmuller.SurfaceModels.HandlePair
end
