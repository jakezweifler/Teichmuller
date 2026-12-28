module

public import Teichmuller.Realized
public import Teichmuller.Paths

/-!
# Continuation along paths with algebraic endpoints

Only the chosen paths from one marked curve to the others need to be studied.
Closedness keeps a limit time in the realized locus. Local lifts make this locus
open, and reflection of isomorphisms identifies the values of overlapping lifts.
No topology on the set of curves is needed.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace Teichmuller

universe u v
variable {g n : ℕ} {C : Type u} {Y : Type v} [TopologicalSpace Y]
    (R : Reference g) (an : C → LabelledCurve g n) (j : C → Y)

/-- Times at which a presentation represents some curve. -/
def realizedTimes (γ : unitInterval → R.Data n) : Set unitInterval :=
  {t | ∃ c, Carries R an (R.mark n (γ t)) c}

/-- Two local conditions on a family of metrics and labels. Values of a local
lift outside a neighborhood of its center are immaterial. -/
structure Continuation (γ : unitInterval → R.Data n) : Prop where
  closed : IsClosed (realizedTimes R an γ)
  localLift : ∀ t ∈ realizedTimes R an γ, ∃ f : unitInterval → C,
    ContinuousAt (j ∘ f) t ∧ ∀ᶠ s in 𝓝 t, Carries R an (R.mark n (γ s)) (f s)

namespace Continuation

variable {R an j} {γ : unitInterval → R.Data n} (h : Continuation R an j γ)
include h

theorem isOpen : IsOpen (realizedTimes R an γ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  obtain ⟨f, _, hf⟩ := h.localLift t ht
  exact hf.mono fun s hs => ⟨f s, hs⟩

theorem eq_univ (h₀ : 0 ∈ realizedTimes R an γ) :
    realizedTimes R an γ = univ :=
  IsClopen.eq_univ ⟨h.closed, h.isOpen⟩ ⟨0, h₀⟩

/-- A pointwise choice agrees locally with each continuous lift, so its
composition with the comparison map is continuous everywhere. -/
theorem lift (reflect : ∀ c d, (an c).Bihol (an d) → c = d)
    (h₀ : 0 ∈ realizedTimes R an γ) :
    ∃ f : unitInterval → C, Continuous (j ∘ f) ∧
      ∀ t, Carries R an (R.mark n (γ t)) (f t) := by
  have hall : ∀ t, ∃ c, Carries R an (R.mark n (γ t)) c := by
    intro t
    change t ∈ realizedTimes R an γ
    rw [h.eq_univ h₀]
    exact mem_univ _
  choose f hf using hall
  refine ⟨f, continuous_iff_continuousAt.mpr ?_, hf⟩
  intro t
  obtain ⟨k, hk, hnear⟩ := h.localLift t ⟨f t, hf t⟩
  exact hk.congr (hnear.mono fun s hs => congrArg j (reflect _ _ (hs.bihol (hf s))))

omit h in
/-- The projected path has the prescribed endpoints and stays in the image. -/
theorem joinedIn {p q : R.Data n} {γ : Path p q} (hγ : Continuation R an j γ)
    (reflect : ∀ c d, (an c).Bihol (an d) → c = d) {c d : C}
    (hc : Carries R an (R.mark n p) c) (hd : Carries R an (R.mark n q) d) :
    JoinedIn (range j) (j c) (j d) := by
  have h₀ : Carries R an (R.mark n (γ 0)) c := γ.source.symm ▸ hc
  have h₁ : Carries R an (R.mark n (γ 1)) d := γ.target.symm ▸ hd
  obtain ⟨f, hf, hcarry⟩ := hγ.lift reflect ⟨c, h₀⟩
  refine ⟨⟨⟨j ∘ f, hf⟩, ?_, ?_⟩, fun t => ⟨f t, rfl⟩⟩
  · exact congrArg j (reflect _ _ ((hcarry 0).bihol h₀))
  · exact congrArg j (reflect _ _ ((hcarry 1).bihol h₁))

end Continuation

/-- It suffices to treat a single path from a fixed realized presentation to
each of the marked curves in the image. -/
theorem isPathConnected_range_of_continuation
    (reflect : ∀ c d, (an c).Bihol (an d) → c = d)
    (p : R.Data n) (hp : ∃ c, Carries R an (R.mark n p) c)
    (paths : ∀ d, ∃ (q : R.Data n) (γ : Path p q),
      Carries R an (R.mark n q) d ∧ Continuation R an j γ) :
    IsPathConnected (range j) := by
  obtain ⟨c, hc⟩ := hp
  refine ⟨j c, mem_range_self c, ?_⟩
  rintro _ ⟨d, rfl⟩
  obtain ⟨q, γ, hd, hγ⟩ := paths d
  exact hγ.joinedIn reflect hc hd

/-- Density suffices to pass from the path connected image of the curves
to connectedness of the ambient moduli space. -/
theorem connectedSpace_of_selected_paths (dense : DenseRange j)
    (reflect : ∀ c d, (an c).Bihol (an d) → c = d)
    (p : R.Data n) (hp : ∃ c, Carries R an (R.mark n p) c)
    (paths : ∀ d, ∃ (q : R.Data n) (γ : Path p q),
      Carries R an (R.mark n q) d ∧ Continuation R an j γ) :
    ConnectedSpace Y := by
  rw [connectedSpace_iff_univ, ← dense.closure_eq]
  exact (isPathConnected_range_of_continuation R an j reflect p hp paths).isConnected.closure

/-- A useful specialization when the continuation estimates are available
for arbitrary paths between realized presentations. Markings provide their
endpoints, and path connectedness of the metric and configuration space
provides the paths. Density passes connectedness to the target. -/
theorem connectedSpace_of_continuation [Nonempty C] (dense : DenseRange j)
    (hm : ∀ c, ∃ f : SurfaceEquiv R.carrier (an c).space, Positive f)
    (reflect : ∀ c d, (an c).Bihol (an d) → c = d)
    (along : ∀ (p q : R.Data n), (∃ c, Carries R an (R.mark n p) c) →
      (∃ d, Carries R an (R.mark n q) d) → ∀ γ : Path p q, Continuation R an j γ) :
    ConnectedSpace Y := by
  have marked : ∀ c, ∃ p : R.Data n, Carries R an (R.mark n p) c := by
    intro c
    obtain ⟨f, hf⟩ := hm c
    exact ⟨pullPresentation f (an c).data, _, f, rfl, matches_pullPresentation hf _⟩
  obtain ⟨c⟩ := ‹Nonempty C›
  obtain ⟨p, hp⟩ := marked c
  let := R.data_pathConnected n
  refine connectedSpace_of_selected_paths R an j dense reflect p ⟨c, hp⟩ ?_
  intro d
  obtain ⟨q, hq⟩ := marked d
  let γ := PathConnectedSpace.somePath p q
  exact ⟨q, γ, hq, along p q ⟨c, hp⟩ ⟨d, hq⟩ γ⟩

end Teichmuller
end
