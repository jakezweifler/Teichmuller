module

public import Teichmuller.ClassificationGenerators
public import Mathlib.Topology.Homotopy.Lifting

/-!
# A sign character from an antipodal quotient

A map to a quotient by a free, properly discontinuous action gives a
character of the abelianized fundamental group when the acting group is
abelian. It can be evaluated on polygon jumps directly from a lift to the
covering space. We apply this to the antipodal action on punctured 3-space.
-/

@[expose] public noncomputable section
open Set Topology
open scoped unitInterval
namespace Teichmuller.SurfaceModels.Polygon

variable {X D E Y G : Type} [TopologicalSpace X] [TopologicalSpace D]
  [TopologicalSpace E] [TopologicalSpace Y] [CommGroup G] [MulAction G E]

/-- Monodromy of a jump is the deck transformation identifying the values
of its two lifts. -/
theorem deck_character [SimplyConnectedSpace D]
    (q : C(D, X)) (d₀ : D) (hq : IsQuotientMap q)
    {π : E → Y} (hπ : IsQuotientCoveringMap π G) (F : C(D, E))
    (hF : Function.FactorsThrough (π ∘ F) q) :
    ∃ φ : LoopGroup (q d₀) →+ Additive Gᵐᵒᵖ,
      ∀ d e (h : q d = q e) (g : G), F d = g • F e →
        φ (jump q d₀ d e h) = Additive.ofMul (MulOpposite.op g) := by
  let f₀ : C(D, Y) := ⟨π ∘ F, hπ.continuous.comp F.continuous⟩
  let f := hq.lift f₀ hF
  have hf (z : D) : π (F z) = f (q z) :=
    congrArg (fun a : C(D, Y) => a z) (hq.lift_comp f₀ hF).symm
  let b : π ⁻¹' {f (q d₀)} := ⟨F d₀, hf _⟩
  let χ := (hπ.fundamentalGroupToMulOpposite b).comp (FundamentalGroup.map f (q d₀))
  refine ⟨MonoidHom.toAdditive (Group.Abelianization.lift χ), ?_⟩
  intro d e h g he
  let p := PathConnectedSpace.somePath d₀ d
  let s := PathConnectedSpace.somePath d₀ e
  let T (x : D) := g • F x
  have hT : Continuous T :=
    (hπ.toContinuousConstSMul.continuous_const_smul g).comp F.continuous
  let l : Path (F d₀) (T d₀) :=
    (p.map F.continuous).trans ((s.symm.map hT).cast he rfl)
  let γ : Path (q d₀) (q d₀) :=
    (p.map q.continuous).trans ((s.map q.continuous).symm.cast h rfl)
  have hl : π ∘ l.toContinuousMap = ⇑(γ.map f.continuous) := by
    funext t
    change π (l t) = f (γ t)
    unfold l γ
    rw [Path.trans_apply, Path.trans_apply]
    split
    · exact hf _
    · exact (hπ.map_smul g).trans (hf _)
  have hmon := hπ.fundamentalGroupToMulOpposite_apply_mk_eq
    (e := b) (g := g) (γ := γ.map f.continuous) hl l.source l.target
  exact congrArg Additive.ofMul
    ((Group.Abelianization.lift_apply_of χ (FundamentalGroup.fromPath (.mk γ))).trans hmon)

namespace Antipodal

/-- Delete the fixed point of the antipodal action. -/
abbrev Punctured := {z : ℂ × ℝ // z ≠ 0}

local instance action : MulAction ℤˣ Punctured where
  smul g x := ⟨(g : ℤ) • x.val, by
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp [x.property]⟩
  one_smul x := Subtype.ext (show ((1 : ℤˣ) : ℤ) • x.val = x.val by simp)
  mul_smul g h x := Subtype.ext
    (show ((g * h : ℤˣ) : ℤ) • x.val = (g : ℤ) • (h : ℤ) • x.val by simp [mul_smul])

local instance continuous : ContinuousConstSMul ℤˣ Punctured where
  continuous_const_smul g := Continuous.subtype_mk
    (continuous_const_smul (g : ℤ) |>.comp continuous_subtypeVal) _

local instance free : IsCancelSMul ℤˣ Punctured := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro g x hx
  rcases Int.units_eq_one_or g with h | rfl
  · exact h
  exfalso
  apply x.property
  have hh : -x.val = x.val := by
    simpa using (show ((-1 : ℤˣ) : ℤ) • x.val = x.val from congrArg Subtype.val hx)
  exact Prod.ext
    (CharZero.neg_eq_self_iff.mp (congrArg Prod.fst hh))
    (CharZero.neg_eq_self_iff.mp (congrArg Prod.snd hh))

private theorem cover :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel ℤˣ Punctured)) ℤˣ := by
  let : LocallyCompactSpace Punctured :=
    (isClosed_singleton (x := (0 : ℂ × ℝ))).isOpen_compl.locallyCompactSpace
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- The antipodal quotient detects a sign change of a lift to punctured
three-space. -/
theorem character [SimplyConnectedSpace D]
    (q : C(D, X)) (d₀ : D) (hq : IsQuotientMap q) (F : C(D, Punctured))
    (hF : ∀ d e, q d = q e → ∃ g : ℤˣ, (F d).val = (g : ℤ) • (F e).val) :
    ∃ φ : LoopGroup (q d₀) →+ Additive (ℤˣ)ᵐᵒᵖ,
      ∀ d e (h : q d = q e) (g : ℤˣ), (F d).val = (g : ℤ) • (F e).val →
        φ (jump q d₀ d e h) = Additive.ofMul (MulOpposite.op g) := by
  have hf : Function.FactorsThrough (Quotient.mk (MulAction.orbitRel ℤˣ Punctured) ∘ F) q := by
    intro d e h
    obtain ⟨g, hg⟩ := hF d e h
    exact Quotient.sound (show F d ∈ MulAction.orbit ℤˣ (F e) from
      ⟨g, Subtype.ext hg.symm⟩)
  obtain ⟨φ, hφ⟩ := deck_character q d₀ hq cover F hf
  exact ⟨φ, fun d e h g hg => hφ d e h g (Subtype.ext hg)⟩

end Antipodal
end Teichmuller.SurfaceModels.Polygon
end
