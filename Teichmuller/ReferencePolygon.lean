module

public import Teichmuller.TopologicalModels
public import Teichmuller.ReferenceSphere
public import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Closed orientable polygon models

We use the standard disc presentation, gluing opposite sides in each
four-edge block with reversed parameters. All vertices are identified.
-/

@[expose] public noncomputable section
open Set Topology Complex
open scoped ComplexConjugate
namespace Teichmuller.SurfaceModels

/-- The two-open argument for the Riemann sphere applies to the sphere
in the topological classification by stereographic projection. -/
theorem sphere_simplyConnected : SimplyConnectedSpace Sphere := by
  let e : OnePoint ℂ ≃ₜ Sphere := onePointEquivSphereOfFinrankEq (by simp)
  let := RiemannSphere.simplyConnected
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

/-- The sphere input to `ClosedModelGroups`. -/
theorem sphere_fundamentalGroup : ∃ x : Sphere, Subsingleton (FundamentalGroup Sphere x) := by
  let := sphere_simplyConnected
  exact ⟨Classical.arbitrary Sphere, inferInstance⟩

/-- The two reversed pairings in a handle block of a closed orientable
polygon, in the angular coordinates of `boundary`. -/
inductive HandlePair (p : ℕ) : Disc → Disc → Prop
  | a (x : Icc (0 : ℝ) 1) (i : Fin p) : HandlePair p
      (boundary ((4 * i + x) / (4 * p)))
      (boundary ((4 * i + 3 - x) / (4 * p)))
  | b (x : Icc (0 : ℝ) 1) (i : Fin p) : HandlePair p
      (boundary ((4 * i + 1 + x) / (4 * p)))
      (boundary ((4 * i + 4 - x) / (4 * p)))

namespace HandlePair

variable {p : ℕ}

/-- Gluing map for the closed orientable polygon. -/
abbrev glue (p : ℕ) : Disc → Quot (HandlePair p) := Quot.mk _

theorem isQuotientMap_glue (p : ℕ) : IsQuotientMap (glue p) := isQuotientMap_quot_mk

theorem connected (p : ℕ) : ConnectedSpace (Quot (HandlePair p)) := by
  let : PathConnectedSpace Disc := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  exact (isQuotientMap_glue p).surjective.connectedSpace (isQuotientMap_glue p).continuous

/-- Reversing angles on the disc. -/
def conjugate (z : Disc) : Disc := ⟨conj z.val, by
  simpa only [Metric.mem_closedBall, dist_zero_right, norm_conj] using z.property⟩

theorem conjugate_boundary (t : ℝ) : conjugate (boundary t) = boundary (1 - t) := by
  apply Subtype.ext
  change conj (↑(Real.fourierChar t) : ℂ) = ↑(Real.fourierChar (1 - t))
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
  apply congrArg (fun u : Circle ↦ (u : ℂ))
  rw [Real.fourierChar_apply', Real.fourierChar_apply', Circle.exp_eq_exp]
  exact ⟨-1, by push_cast; ring⟩

private theorem reverse (x : Icc (0 : ℝ) 1) (i : Fin p) :
    conjugate (boundary ((4 * i + x) / (4 * p))) =
      boundary ((4 * i.rev + 4 - x) / (4 * p)) ∧
    conjugate (boundary ((4 * i + 3 - x) / (4 * p))) =
      boundary ((4 * i.rev + 1 + x) / (4 * p)) ∧
    conjugate (boundary ((4 * i + 1 + x) / (4 * p))) =
      boundary ((4 * i.rev + 3 - x) / (4 * p)) ∧
    conjugate (boundary ((4 * i + 4 - x) / (4 * p))) =
      boundary ((4 * i.rev + x) / (4 * p)) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt i.isLt
  have hi : (i.rev.val : ℝ) + i.val + 1 = p := by
    exact_mod_cast (show i.rev.val + i.val + 1 = p by rw [Fin.val_rev]; omega)
  simp only [conjugate_boundary]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> field_simp <;> linarith

/-- Conjugation swaps the two types of handle edge and reverses block order. -/
theorem conjugate_pair {x y : Disc} (h : HandlePair p x y) :
    HandlePair p (conjugate y) (conjugate x) := by
  cases h with
  | a t i =>
    rw [(reverse t i).1, (reverse t i).2.1]
    exact .b t i.rev
  | b t i =>
    rw [(reverse t i).2.2.1, (reverse t i).2.2.2]
    exact .a t i.rev

def reflect (p : ℕ) : Quot (HandlePair p) → Quot (HandlePair p) :=
  Quot.lift (glue p ∘ conjugate) fun _ _ h ↦ (Quot.sound (conjugate_pair h)).symm

theorem reflect_glue (p : ℕ) (z : Disc) : reflect p (glue p z) = glue p (conjugate z) := rfl

theorem reflect_involutive (p : ℕ) : Function.Involutive (reflect p) := by
  intro x
  obtain ⟨z, rfl⟩ := (isQuotientMap_glue p).surjective x
  rw [reflect_glue, reflect_glue]
  exact congrArg (glue p) (Subtype.ext (starRingEnd_self_apply _))

theorem continuous_reflect (p : ℕ) : Continuous (reflect p) := by
  have hc : Continuous conjugate :=
    Continuous.subtype_mk (continuous_conj.comp continuous_subtypeVal) _
  exact (isQuotientMap_glue p).continuous_iff.mpr <|
    (isQuotientMap_glue p).continuous.comp hc

/-- Reflection of the polygon surface, as a homeomorphism. -/
def reflection (p : ℕ) : Quot (HandlePair p) ≃ₜ Quot (HandlePair p) where
  toEquiv := (reflect_involutive p).toPerm (reflect p)
  continuous_toFun := continuous_reflect p
  continuous_invFun := continuous_reflect p

end HandlePair

end Teichmuller.SurfaceModels
end
