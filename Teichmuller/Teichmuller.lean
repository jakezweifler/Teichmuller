module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Connected.PathConnected

/-!
# The marked and unmarked quotients

Fix a reference surface `S`. A curve in the indexing type `C` has an underlying
surface and a collection of admissible markings from `S`. For ordered pointed
curves one takes orientation-preserving homeomorphisms carrying each reference
point to the corresponding section. An isotopy is a path *through admissible
markings*, so it respects the points throughout.

The topology of the marked quotient is specified separately, via a solution
map from a parameter space. This avoids putting the disjoint union topology on
the set of all marked curves. The unmarked target can already carry a topology.
-/

@[expose] public section

namespace Teichmuller

universe u v w p q

/-- The topological data of the curves and the subgroupoid of allowed isomorphisms. -/
structure SurfaceFamily (S : Type u) [TopologicalSpace S] (C : Type v) where
  surface : C → Type w
  topology : ∀ c, TopologicalSpace (surface c)
  admissible : ∀ c, (S ≃ₜ surface c) → Prop
  bihol : ∀ {c d}, (surface c ≃ₜ surface d) → Prop
  bihol_id : ∀ c, bihol (Homeomorph.refl (surface c))
  bihol_symm : ∀ {c d} {e : surface c ≃ₜ surface d}, bihol e → bihol e.symm
  bihol_trans : ∀ {c d k} {e : surface c ≃ₜ surface d} {f : surface d ≃ₜ surface k},
    bihol e → bihol f → bihol (e.trans f)
  admissible_trans : ∀ {c d} {m : S ≃ₜ surface c} {e : surface c ≃ₜ surface d},
    admissible c m → bihol e → admissible d (m.trans e)

attribute [instance] SurfaceFamily.topology

namespace SurfaceFamily

variable {S : Type u} [TopologicalSpace S] {C : Type v} (F : SurfaceFamily.{u,v,w} S C)

/-- The space of admissible markings of one curve. -/
abbrev Marking (c : C) := { m : S ≃ₜ F.surface c // F.admissible c m }

/-- The compact-open topology as a subspace of the space of continuous maps.
For compact Hausdorff surfaces, paths in this space give isotopies. -/
instance markingTopology (c : C) : TopologicalSpace (F.Marking c) :=
  TopologicalSpace.induced
    (fun m : F.Marking c => (⟨m.val, m.val.continuous⟩ : ContinuousMap S (F.surface c)))
    inferInstance

/-- A curve with a choice of marking. -/
abbrev Marked := Σ c, F.Marking c

/-- Transport a marking by an isomorphism of curves. -/
def transport {c d : C} {e : F.surface c ≃ₜ F.surface d} (he : F.bihol e)
    (m : F.Marking c) : F.Marking d :=
  ⟨m.val.trans e, F.admissible_trans m.property he⟩

theorem continuous_transport {c d : C} {e : F.surface c ≃ₜ F.surface d} (he : F.bihol e) :
    Continuous (F.transport he) := by
  let f : ContinuousMap (F.surface c) (F.surface d) := ⟨e, e.continuous⟩
  let j : F.Marking c → ContinuousMap S (F.surface c) := fun m => ⟨m.val, m.val.continuous⟩
  have hj : Continuous j := continuous_induced_dom
  exact continuous_induced_rng.mpr (f.continuous_postcomp.comp hj)

/-- Markings agree up to isotopy after a biholomorphic change of target. -/
def Equivalent (x y : F.Marked) : Prop :=
  ∃ (e : F.surface x.1 ≃ₜ F.surface y.1) (he : F.bihol e), Joined (F.transport he x.2) y.2

theorem equivalent_of_commutes {x y : F.Marked} {e : F.surface x.1 ≃ₜ F.surface y.1}
    (he : F.bihol e) (h : x.2.val.trans e = y.2.val) : F.Equivalent x y := by
  have heq : F.transport he x.2 = y.2 := Subtype.ext h
  exact ⟨e, he, heq ▸ Joined.refl _⟩

theorem equivalent_refl (x : F.Marked) : F.Equivalent x x :=
  F.equivalent_of_commutes (F.bihol_id x.1) rfl

theorem equivalent_symm {x y : F.Marked} (h : F.Equivalent x y) : F.Equivalent y x := by
  obtain ⟨e, he, hxy⟩ := h
  refine ⟨e.symm, F.bihol_symm he, ?_⟩
  have hcancel : F.transport (F.bihol_symm he) (F.transport he x.2) = x.2 :=
    Subtype.ext (Homeomorph.ext fun s => e.symm_apply_apply (x.2.val s))
  exact hcancel ▸ hxy.symm.map (F.continuous_transport (F.bihol_symm he))

theorem equivalent_trans {x y z : F.Marked} (h : F.Equivalent x y) (k : F.Equivalent y z) :
    F.Equivalent x z := by
  obtain ⟨e, he, hxy⟩ := h
  obtain ⟨f, hf, hyz⟩ := k
  exact ⟨e.trans f, F.bihol_trans he hf, (hxy.map (F.continuous_transport hf)).trans hyz⟩

/-- Isomorphism of marked surfaces, with markings compared up to isotopy. -/
def markedSetoid : Setoid F.Marked where
  r := F.Equivalent
  iseqv := ⟨F.equivalent_refl, F.equivalent_symm, F.equivalent_trans⟩

/-- The underlying set of Teichmüller space. -/
def Teich := Quotient F.markedSetoid

/-- Pass to the marked isomorphism class. -/
def project : F.Marked → F.Teich := Quotient.mk F.markedSetoid

theorem project_surjective : Function.Surjective F.project := Quotient.mk_surjective

theorem project_eq_iff {x y : F.Marked} :
    F.project x = F.project y ↔ F.Equivalent x y :=
  ⟨Quotient.exact, @Quotient.sound _ F.markedSetoid x y⟩

/-- Isomorphism of the underlying curves. -/
def curveSetoid : Setoid C where
  r c d := ∃ e : F.surface c ≃ₜ F.surface d, F.bihol e
  iseqv := by
    refine ⟨fun c => ⟨_, F.bihol_id c⟩, ?_, ?_⟩
    · rintro c d ⟨e, he⟩
      exact ⟨e.symm, F.bihol_symm he⟩
    · rintro c d k ⟨e, he⟩ ⟨f, hf⟩
      exact ⟨e.trans f, F.bihol_trans he hf⟩

/-- The set of unmarked isomorphism classes. -/
def Moduli := Quotient F.curveSetoid

/-- Pass to the isomorphism class of a curve. -/
def classOf : C → F.Moduli := Quotient.mk F.curveSetoid

theorem classOf_surjective : Function.Surjective F.classOf := Quotient.mk_surjective

theorem classOf_eq_iff {c d : C} :
    F.classOf c = F.classOf d ↔ ∃ e : F.surface c ≃ₜ F.surface d, F.bihol e :=
  ⟨Quotient.exact, @Quotient.sound _ F.curveSetoid c d⟩

/-- Forgetting the marking descends to isomorphism classes. -/
def forget : F.Teich → F.Moduli :=
  Quotient.lift (s := F.markedSetoid) (fun x => F.classOf x.1) (by
    intro x y h
    obtain ⟨e, he, _⟩ := h
    exact F.classOf_eq_iff.mpr ⟨e, he⟩)

@[simp] theorem forget_project (x : F.Marked) : F.forget (F.project x) = F.classOf x.1 := rfl

/-- Surface classification supplies the existence of a marking on each curve. -/
theorem forget_surjective (h : ∀ c, Nonempty (F.Marking c)) :
    Function.Surjective F.forget := by
  intro y
  obtain ⟨c, rfl⟩ := F.classOf_surjective y
  obtain ⟨m⟩ := h c
  exact ⟨F.project ⟨c, m⟩, rfl⟩

section Parametrization

variable {B : Type p} (solve : B → F.Marked)

/-- The solution map modulo marked isomorphism. -/
def parametrize : B → F.Teich := F.project ∘ solve

/-- To cover Teichmüller space, it suffices to recover each marking up to
isotopy. The solution map need not hit every representative literally. -/
theorem parametrize_surjective (h : ∀ x, ∃ b, F.Equivalent (solve b) x) :
    Function.Surjective (F.parametrize solve) := by
  intro t
  obtain ⟨x, rfl⟩ := F.project_surjective t
  obtain ⟨b, hb⟩ := h x
  exact ⟨b, F.project_eq_iff.mpr hb⟩

variable [TopologicalSpace B]

/-- Final topology for the given solution map. When the solution map covers
the marked classes this is its quotient topology. -/
@[instance_reducible] def teichTopology : TopologicalSpace F.Teich :=
  TopologicalSpace.coinduced (F.parametrize solve) inferInstance

theorem continuous_parametrize :
    let := F.teichTopology solve
    Continuous (F.parametrize solve) :=
  continuous_coinduced_rng

theorem isQuotientMap_parametrize (h : ∀ x, ∃ b, F.Equivalent (solve b) x) :
    let := F.teichTopology solve
    Topology.IsQuotientMap (F.parametrize solve) := by
  let := F.teichTopology solve
  exact ⟨⟨rfl⟩, F.parametrize_surjective solve h⟩

theorem teich_pathConnectedSpace [PathConnectedSpace B]
    (h : ∀ x, ∃ b, F.Equivalent (solve b) x) :
    let := F.teichTopology solve
    PathConnectedSpace F.Teich := by
  let := F.teichTopology solve
  exact (F.parametrize_surjective solve h).pathConnectedSpace (F.continuous_parametrize solve)

/-- Continuity to an independently topologized target is checked on the
family of solutions, allowing a direct comparison to a stack's point space. -/
theorem continuous_from_teich_iff {M : Type q} [TopologicalSpace M] (f : F.Teich → M) :
    let := F.teichTopology solve
    Continuous f ↔ Continuous (fun b => f (F.project (solve b))) :=
  continuous_coinduced_dom

theorem continuous_forget [TopologicalSpace F.Moduli]
    (h : Continuous (fun b => F.classOf (solve b).1)) :
    let := F.teichTopology solve
    Continuous F.forget :=
  (F.continuous_from_teich_iff solve F.forget).mpr h

/-- The three inputs are existence of markings, recovery of marked curves
by solutions, and continuity of the underlying unmarked family. -/
theorem moduli_pathConnectedSpace [PathConnectedSpace B] [TopologicalSpace F.Moduli]
    (mark : ∀ c, Nonempty (F.Marking c))
    (recover : ∀ x, ∃ b, F.Equivalent (solve b) x)
    (continuous : Continuous (fun b => F.classOf (solve b).1)) :
    PathConnectedSpace F.Moduli := by
  let := F.teichTopology solve
  let := F.teich_pathConnectedSpace solve recover
  exact (F.forget_surjective mark).pathConnectedSpace (F.continuous_forget solve continuous)

end Parametrization

end SurfaceFamily
end Teichmuller

end
