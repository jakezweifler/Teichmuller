module

public import Teichmuller.Markings
public import Teichmuller.Teichmuller

/-!
# From the Beltrami equation to the two moduli spaces

The hypotheses below distinguish three geometric inputs.

* A model for the differentials of the admissible markings and a conformality
  test for their transition maps.
* Existence of solutions to the Beltrami equation on the reference surface.
* For an independently topologized target, continuous variation of the
  isomorphism class along each family with coefficients `t μ`.

The final hypothesis only requires one continuous family of classes on each
ray. The chosen solutions for different rays need not agree at the origin.
The uniqueness argument proves that their marked classes do agree.
-/

@[expose] public noncomputable section

namespace Teichmuller

universe v w u

namespace RegularBeltrami

variable {B : BeltramiBundle} {W : Submodule ℝ B.sections}

/-- The segment from the reference coefficient to a regular differential. -/
def ray (μ : RegularBeltrami W) (t : unitInterval) : RegularBeltrami W :=
  ⟨(t : ℝ) • μ.val, by
    have h := (convex_ball (0 : W) 1) μ.property (Metric.mem_ball_self zero_lt_one)
      t.property.1 (sub_nonneg.mpr t.property.2) (add_sub_cancel _ _)
    simpa only [smul_zero, add_zero] using h⟩

@[simp] theorem ray_zero (μ : RegularBeltrami W) : μ.ray 0 = 0 :=
  Subtype.ext (zero_smul ℝ μ.val)

@[simp] theorem ray_one (μ : RegularBeltrami W) : μ.ray 1 = μ :=
  Subtype.ext (one_smul ℝ μ.val)

@[simp] theorem ray_apply (μ : RegularBeltrami W) (t : unitInterval) (i : B.Frame) :
    (μ.ray t).toBeltrami i = (t : ℝ) • μ.toBeltrami i := rfl

theorem continuous_ray (μ : RegularBeltrami W) : Continuous μ.ray :=
  (continuous_subtypeVal.smul (continuous_const (y := μ.val))).subtype_mk _

/-- Continuity on the rays suffices to connect every image point to the
image of the zero differential. -/
theorem pathConnectedSpace_of_rays {Y : Type u} [TopologicalSpace Y]
    (f : RegularBeltrami W → Y) (hf : Function.Surjective f)
    (hc : ∀ μ : RegularBeltrami W, Continuous (fun t => f (μ.ray t))) :
    PathConnectedSpace Y := by
  have hj : ∀ y : Y, Joined (f 0) y := by
    intro y
    obtain ⟨μ, rfl⟩ := hf y
    refine ⟨⟨⟨fun t => f (μ.ray t), hc μ⟩, ?_, ?_⟩⟩
    · exact congrArg f μ.ray_zero
    · exact congrArg f μ.ray_one
  exact ⟨⟨f 0⟩, fun x y => (hj x).symm.trans (hj y)⟩

end RegularBeltrami

/-- Data identifying the local differentials of the markings. For smooth
markings, the last field expresses the chartwise conformality criterion for
the composite of one marking with the inverse of another. -/
structure DifferentialModel (B : BeltramiBundle) [TopologicalSpace B.Surface]
    {C : Type v} (F : SurfaceFamily.{0,v,w} B.Surface C)
    (W : Submodule ℝ B.sections) where
  derivative : F.Marked → MarkedDifferential B
  regular : ∀ x, (derivative x).toBeltrami.val ∈ W
  conformal : ∀ x y : F.Marked,
    (∀ i, ∃ a : ℂ, a ≠ 0 ∧ ∀ z : ℂ,
      (derivative y).linear i z = a * (derivative x).linear i z) →
    F.bihol (x.2.val.symm.trans y.2.val)

namespace DifferentialModel

variable {B : BeltramiBundle} [TopologicalSpace B.Surface] {C : Type v}
    {F : SurfaceFamily.{0,v,w} B.Surface C} {W : Submodule ℝ B.sections}
    (D : DifferentialModel B F W)

/-- The coefficient determined by a marked curve in the fixed reference frames. -/
def coefficient (x : F.Marked) : RegularBeltrami W :=
  RegularBeltrami.ofMem (D.derivative x).toBeltrami (D.regular x)

/-- The Beltrami equation for the marking, written in every source frame. -/
def Solves (μ : RegularBeltrami W) (x : F.Marked) : Prop :=
  ∀ i, Wirtinger.dbar ((D.derivative x).linear i) =
    μ.toBeltrami i * Wirtinger.dz ((D.derivative x).linear i)

theorem solves_iff (μ : RegularBeltrami W) (x : F.Marked) :
    D.Solves μ x ↔ (D.derivative x).toBeltrami = μ.toBeltrami := by
  constructor
  · intro h
    apply Beltrami.ext
    intro i
    exact (div_eq_iff (Wirtinger.dz_ne_zero _ ((D.derivative x).positive i))).mpr (h i)
  · intro h i
    rw [← h]
    exact (div_eq_iff (Wirtinger.dz_ne_zero _ ((D.derivative x).positive i))).mp rfl

theorem solves_coefficient (x : F.Marked) : D.Solves (D.coefficient x) x :=
  (D.solves_iff _ _).mpr rfl

/-- Two solutions of the same equation differ by a biholomorphism that
intertwines their markings exactly. In particular they agree up to isotopy. -/
theorem equivalent_of_solutions {μ : RegularBeltrami W} {x y : F.Marked}
    (hx : D.Solves μ x) (hy : D.Solves μ y) : F.Equivalent x y := by
  have heq := ((D.solves_iff μ x).mp hx).trans ((D.solves_iff μ y).mp hy).symm
  have hc := D.conformal x y ((MarkedDifferential.toBeltrami_eq_iff _ _).mp heq)
  apply F.equivalent_of_commutes hc
  exact Homeomorph.ext fun s => congrArg y.2.val (x.2.val.symm_apply_apply s)

/-- Global existence on the reference surface for the specified regularity.
This is the analytic input, including algebraization if `C` indexes algebraic curves. -/
def Integrable : Prop := ∀ μ, ∃ x, D.Solves μ x

/-- Choose a marked solution, without fixing coordinates on its target. -/
def solve (h : D.Integrable) (μ : RegularBeltrami W) : F.Marked :=
  Classical.choose (h μ)

theorem solve_spec (h : D.Integrable) (μ : RegularBeltrami W) :
    D.Solves μ (D.solve h μ) :=
  Classical.choose_spec (h μ)

theorem recover (h : D.Integrable) (x : F.Marked) :
    ∃ μ, F.Equivalent (D.solve h μ) x :=
  ⟨D.coefficient x, D.equivalent_of_solutions (D.solve_spec h _) (D.solves_coefficient x)⟩

/-- The regular coefficient ball covers the marked quotient. -/
theorem parametrize_surjective (h : D.Integrable) :
    Function.Surjective (F.parametrize (D.solve h)) :=
  F.parametrize_surjective _ (D.recover h)

/-- Teichmüller space with the quotient topology from the regular ball. -/
theorem teich_pathConnectedSpace (h : D.Integrable) :
    let := F.teichTopology (D.solve h)
    PathConnectedSpace F.Teich :=
  F.teich_pathConnectedSpace _ (D.recover h)

theorem teich_connectedSpace (h : D.Integrable) :
    let := F.teichTopology (D.solve h)
    ConnectedSpace F.Teich := by
  let := F.teichTopology (D.solve h)
  let := D.teich_pathConnectedSpace h
  infer_instance

variable {Y : Type u} [TopologicalSpace Y]

/-- A continuous family of classes on each ray in the regular ball.
The target can be the unmarked quotient with its analytic topology or a
space of algebraic points with a prescribed topology. -/
def HasRadialFamilies (p : F.Moduli → Y) : Prop :=
  ∀ μ : RegularBeltrami W, ∃ x : unitInterval → F.Marked,
    (∀ t, D.Solves (μ.ray t) (x t)) ∧ Continuous (fun t => p (F.classOf (x t).1))

theorem integrable_of_families {p : F.Moduli → Y} (fam : D.HasRadialFamilies p) :
    D.Integrable := by
  intro μ
  obtain ⟨x, hx, _⟩ := fam μ
  exact ⟨x 1, by simpa only [RegularBeltrami.ray_one] using hx 1⟩

/-- Existence of a continuous family on each ray implies continuity there
for *any* choice of solutions, after passage to isomorphism classes. -/
theorem continuous_on_ray {p : F.Moduli → Y} (fam : D.HasRadialFamilies p)
    (h : D.Integrable) (μ : RegularBeltrami W) :
    Continuous (fun t => p (F.forget (F.parametrize (D.solve h) (μ.ray t)))) := by
  obtain ⟨x, hx, hc⟩ := fam μ
  have heq : (fun t => p (F.forget (F.parametrize (D.solve h) (μ.ray t)))) =
      (fun t => p (F.classOf (x t).1)) := by
    funext t
    exact congrArg (fun a => p (F.forget a))
      (F.project_eq_iff.mpr (D.equivalent_of_solutions (D.solve_spec h _) (hx t)))
  rw [heq]
  exact hc

theorem pathConnectedSpace_of_families {p : F.Moduli → Y}
    (mark : ∀ c, Nonempty (F.Marking c)) (hp : Function.Surjective p)
    (fam : D.HasRadialFamilies p) : PathConnectedSpace Y := by
  let h := D.integrable_of_families fam
  exact RegularBeltrami.pathConnectedSpace_of_rays
    (p ∘ F.forget ∘ F.parametrize (D.solve h))
    (hp.comp ((F.forget_surjective mark).comp (D.parametrize_surjective h)))
    (D.continuous_on_ray fam h)

/-- In particular, connect the unmarked quotient in its given topology. -/
theorem moduli_pathConnectedSpace_of_families [TopologicalSpace F.Moduli]
    (mark : ∀ c, Nonempty (F.Marking c)) (fam : D.HasRadialFamilies (id : F.Moduli → F.Moduli)) :
    PathConnectedSpace F.Moduli :=
  D.pathConnectedSpace_of_families mark Function.surjective_id fam

/-- Dense image is enough for connectedness of the entire target. This is
useful for the map to Zariski points, which can miss generic points. -/
theorem connectedSpace_of_dense_families {p : F.Moduli → Y}
    (mark : ∀ c, Nonempty (F.Marking c)) (hd : DenseRange p)
    (fam : D.HasRadialFamilies p) : ConnectedSpace Y := by
  let : TopologicalSpace F.Moduli := TopologicalSpace.induced p inferInstance
  have hm : D.HasRadialFamilies (id : F.Moduli → F.Moduli) := by
    intro μ
    obtain ⟨x, hx, hc⟩ := fam μ
    exact ⟨x, hx, continuous_induced_rng.mpr hc⟩
  let := D.moduli_pathConnectedSpace_of_families mark hm
  exact { toPreconnectedSpace := hd.preconnectedSpace continuous_induced_dom
          toNonempty := Nonempty.map p inferInstance }

end DifferentialModel
end Teichmuller

end
