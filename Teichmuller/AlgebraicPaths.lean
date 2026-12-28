module

public import Teichmuller.AlgebraicTeich
public import Teichmuller.Segments

/-!
# Straight metric paths from one algebraic curve

Use the analytification of any one algebraic curve as the reference surface.
For each other class choose one marking and a path moving the labels.
Metric interpolation then specifies the whole path to test. In particular
there is no need to construct a standard reference surface separately.
-/

@[expose] public noncomputable section

namespace Teichmuller
universe u v
variable {g n : ℕ} {C : Type u} {Y : Type v} [TopologicalSpace Y]

namespace LabelledCurve

/-- A straight path of squared norms, with the given motion of the labels. -/
def segmentTo (X Z : LabelledCurve g n) (f : SurfaceEquiv X.space Z.space)
    (a : Path X.labels (pullPresentation f Z.data).2) :
    Path X.data (pullPresentation f Z.data) where
  toFun t := (metricSegment X.surface.metric (pullPresentation f Z.data).1 t, a t)
  continuous_toFun := (continuous_metricSegment _ _).prodMk a.continuous
  source' := Prod.ext (metricSegment_zero _ _) a.source
  target' := Prod.ext (metricSegment_one _ _) a.target

/-- For any marking there is a choice of motion without collisions. -/
theorem exists_label_path (X Z : LabelledCurve g n) (f : SurfaceEquiv X.space Z.space) :
    Nonempty (Path X.labels (pullPresentation f Z.data).2) := by
  let := configuration_pathConnected X.space n
  exact ⟨PathConnectedSpace.somePath _ _⟩

end LabelledCurve

variable (an : C → LabelledCurve g n) (j : C → Y) (c₀ : C)

/-- The continuation problem for an algebraic base curve. Only one choice of
marking and label motion for each destination is needed. -/
def AlgebraicSegments : Prop :=
  ∀ c, ∃ f : SurfaceEquiv (an c₀).space (an c).space, Positive f ∧
    ∃ a : Path (an c₀).labels (pullPresentation f (an c).data).2,
      Continuation (an c₀).surface.ref an j ((an c₀).segmentTo (an c) f a)

/-- Forgetting the marking, with an actual curve as the reference. -/
theorem algebraic_forget_surjective
    (hm : ∀ c, ∃ f : SurfaceEquiv (an c₀).space (an c).space, Positive f) :
    Function.Surjective
      (AlgebraicTeich.forget : AlgebraicTeich (an c₀).surface.ref an → C) :=
  AlgebraicTeich.forget_surjective hm

/-- The algebraic classes form a path connected image whenever these particular
segments admit continuation. This does not quantify over all complex structures. -/
theorem algebraic_range_pathConnected
    (reflect : ∀ c d, (an c).Bihol (an d) → c = d)
    (segments : AlgebraicSegments an j c₀) : IsPathConnected (Set.range j) := by
  refine isPathConnected_range_of_continuation (an c₀).surface.ref an j reflect
    (an c₀).data ⟨c₀, _, _, rfl, Matches.refl _⟩ ?_
  intro c
  obtain ⟨f, hf, a, h⟩ := segments c
  exact ⟨_, (an c₀).segmentTo (an c) f a, ⟨_, f, rfl, matches_pullPresentation hf _⟩, h⟩

theorem connected_of_algebraic_segments (hd : DenseRange j)
    (reflect : ∀ c d, (an c).Bihol (an d) → c = d)
    (segments : AlgebraicSegments an j c₀) : ConnectedSpace Y := by
  rw [connectedSpace_iff_univ, ← hd.closure_eq]
  exact (algebraic_range_pathConnected an j c₀ reflect segments).isConnected.closure

end Teichmuller
end
