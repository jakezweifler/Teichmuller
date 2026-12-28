module

public import Teichmuller.ClassificationHandles
public import Teichmuller.ClassificationCrosscaps
public import Teichmuller.ReferenceInterior

/-!
# Recognizing the closed surface in the polygon classification

A compact complex surface has no manifold boundary. Among the closed
models the sign character eliminates each nonorientable quotient. Winding
characters and generation by jumps identify the orientable index.
-/

@[expose] public noncomputable section
namespace Teichmuller.SurfaceModels
open LeanEval.Topology.ClassificationOfSurfaces

theorem polygonSupport : PairingSupport OrientableRel NonOrientableRel where
  oriented p n x y h := by
    cases h with
    | a t i => exact Paired.a p n t i
    | b t i => exact Paired.b p n t i
    | c t j =>
      have hc := Paired.c n t (4 * p) j
      push_cast at hc
      exact hc
  unoriented p n x y h := by
    cases h with
    | a t i => exact Paired.crosscap p n t i
    | c t j =>
      have hc := Paired.c n t (2 * p) j
      push_cast at hc
      exact hc

/-- The closed orientable constructor is the ordinary handle polygon. -/
theorem closed_orientable_rel (p : ℕ) : OrientableRel p 0 = HandlePair p := by
  funext x y
  apply propext
  constructor
  · intro h
    cases h with
    | a t i =>
      simpa only [Nat.cast_zero, mul_zero, add_zero, Complex.ClosedUnitDisc.bdyPtOfReal,
        boundary] using HandlePair.a t i
    | b t i =>
      simpa only [Nat.cast_zero, mul_zero, add_zero, Complex.ClosedUnitDisc.bdyPtOfReal,
        boundary] using HandlePair.b t i
    | c t j => exact Fin.elim0 j
  · intro h
    cases h with
    | a t i =>
      simpa only [Nat.cast_zero, mul_zero, add_zero, Complex.ClosedUnitDisc.bdyPtOfReal,
        boundary] using OrientableRel.a (n := 0) t i
    | b t i =>
      simpa only [Nat.cast_zero, mul_zero, add_zero, Complex.ClosedUnitDisc.bdyPtOfReal,
        boundary] using OrientableRel.b (n := 0) t i

/-- Fundamental group calculations for the actual representatives of
the topological classification, using the polygon atlas to supply local
simply connectedness on the closed orientable models. -/
theorem closedModelGroups : ClosedModelGroups OrientableRel NonOrientableRel where
  sphere := sphere_fundamentalGroup
  handles p hp := by
    rw [closed_orientable_rel]
    let : NeZero p := ⟨by omega⟩
    let : ChartedSpace ℂ (Quot (HandlePair p)) := HandlePair.charts p
    exact ⟨HandlePair.glue p centre, HandlePair.loopGroup p⟩
  crosscaps := Crosscaps.two_torsion

/-- The abelianization determines the index of the closed orientable model. -/
theorem orient_genus {k g : ℕ} (R : Reference g)
    (e : orient OrientableRel k ≃ₜ R.carrier) : k = g :=
  R.genus_eq_of_rank e (closedModelGroups.rank k)

/-- A topological surface satisfying the integral genus criterion has the
corresponding closed orientable model, independently of any smooth structure. -/
theorem Classification.orientable_of_genus
    (classify : Classification OrientableRel NonOrientableRel)
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] {g : ℕ} (h : HasGenus S g) :
    Nonempty (orient OrientableRel g ≃ₜ S) := by
  rcases classify.closed_charted planarInvariance polygonSupport S with
    ⟨k, ⟨e⟩⟩ | ⟨k, he⟩
  · have hk : k = g := h.genus_eq_of_rank e (closedModelGroups.rank k)
    subst k
    exact ⟨e⟩
  · exact (h.not_homeomorphic_of_two_torsion (closedModelGroups.crosscaps (k + 1) (by omega)) he).elim

theorem Classification.orientable
    (classify : Classification OrientableRel NonOrientableRel)
    {g : ℕ} (R : Reference g) :
    Nonempty (orient OrientableRel g ≃ₜ R.carrier) :=
  classify.orientable_of_genus R.hasGenus

theorem Classification.homeomorphic
    (classify : Classification OrientableRel NonOrientableRel)
    {g : ℕ} (R Q : Reference g) : Nonempty (R.carrier ≃ₜ Q.carrier) := by
  obtain ⟨e⟩ := classify.orientable R
  obtain ⟨f⟩ := classify.orientable Q
  exact ⟨e.symm.trans f⟩

end Teichmuller.SurfaceModels
end
