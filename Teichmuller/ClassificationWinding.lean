module

public import Teichmuller.ClassificationGenerators
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.TietzeExtension

/-!
# Winding characters of polygon quotients

A real-valued boundary function whose increments along identified pairs
are integers extends to the disk. Reduction modulo one then gives a circle
map on the quotient. It detects the jumps by winding number.
-/

@[expose] public noncomputable section
open Set Topology
open scoped unitInterval
namespace Teichmuller.SurfaceModels.Polygon

variable {X D : Type} [TopologicalSpace X] [TopologicalSpace D]

/-- Extend continuous boundary data in the angular parameter of the disk. -/
theorem boundary_extension {Y : Type} [TopologicalSpace Y] [TietzeExtension.{0, 0} Y]
    (f : ℝ → Y) (hc : Continuous f) (he : f 0 = f 1) :
    ∃ F : C(Disc, Y), ∀ t ∈ Icc (0 : ℝ) 1, F (boundary t) = f t := by
  let e := AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 by norm_num)
  let g : C(Circle, Y) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 f ∘ e.symm,
      (AddCircle.liftIco_zero_continuous he hc.continuousOn).comp e.symm.continuous⟩
  have hr : IsClosedEmbedding rim := by
    have hr : Continuous rim := Continuous.subtype_mk continuous_subtypeVal _
    apply hr.isClosedEmbedding
    intro x y h
    exact Subtype.ext (congrArg (fun z : Disc => z.val) h)
  obtain ⟨F, hF⟩ := g.exists_extension' hr
  refine ⟨F, fun t ht => ?_⟩
  have ht' : boundary t = rim (e t) := by
    unfold e
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
    rfl
  rw [ht']
  have hg : F (rim (e t)) = g (e t) := congrFun hF _
  rw [hg]
  change AddCircle.liftIco (1 : ℝ) 0 f (e.symm (e t)) = f t
  rw [e.symm_apply_apply]
  rcases ht.2.eq_or_lt with h | h
  · subst t
    rw [AddCircle.coe_period, ← AddCircle.coe_zero]
    exact (AddCircle.liftIco_zero_coe_apply (by exact ⟨le_rfl, zero_lt_one⟩)).trans he
  exact AddCircle.liftIco_zero_coe_apply ⟨ht.1, h⟩

/-- Winding around a circle induces a homomorphism on the abelianized group. -/
def winding (f : C(X, AddCircle (1 : ℝ))) (b : X) : LoopGroup b →+ ℤ :=
  MonoidHom.toAdditiveLeft (Group.Abelianization.lift
    ((AddCircle.windingNumberIso (f b)).toMonoidHom.comp (FundamentalGroup.map f b)))

theorem winding_loop (f : C(X, AddCircle (1 : ℝ))) {b : X}
    (p : Path b b) (l : C(I, ℝ)) (hl : (↑) ∘ l = ⇑(p.map f.continuous)) :
    (winding f b (loopClass p) : ℝ) = l 1 - l 0 := by
  unfold winding loopClass
  rw [MonoidHom.coe_toAdditiveLeft]
  have hm := Group.Abelianization.lift_apply_of
    ((AddCircle.windingNumberIso (f b)).toMonoidHom.comp (FundamentalGroup.map f b))
    (FundamentalGroup.fromPath (.mk p))
  have he := congrArg (fun z : Multiplicative ℤ => (z.toAdd : ℝ)) hm
  refine he.trans ?_
  rw [← div_one (l 1 - l 0)]
  exact AddCircle.windingNumber_eq_div (p.map f.continuous) l hl

variable [SimplyConnectedSpace D] (q : C(D, X)) (d₀ : D)

/-- A lift of a circle map on the polygon evaluates a jump by subtraction. -/
theorem winding_jump (f : C(X, AddCircle (1 : ℝ))) (F : C(D, ℝ))
    (hF : ∀ z, (F z : AddCircle (1 : ℝ)) = f (q z))
    (d e : D) (h : q d = q e) :
    (winding f (q d₀) (jump q d₀ d e h) : ℝ) = F d - F e := by
  let p := PathConnectedSpace.somePath d₀ d
  let s := PathConnectedSpace.somePath d₀ e
  let a := F d - F e
  let T (x : D) := F x + a
  have ha : (a : AddCircle (1 : ℝ)) = 0 := by
    unfold a
    rw [AddCircle.coe_sub, hF, hF, h, sub_self]
  have hT : Continuous T := F.continuous.add continuous_const
  have he : F d = T e := by unfold T a; abel
  let l : Path (F d₀) (T d₀) :=
    (p.map F.continuous).trans ((s.symm.map hT).cast he rfl)
  let γ : Path (q d₀) (q d₀) :=
    (p.map q.continuous).trans ((s.map q.continuous).symm.cast h rfl)
  have hl : (↑) ∘ l.toContinuousMap = ⇑(γ.map f.continuous) := by
    funext t
    change (l t : AddCircle (1 : ℝ)) = f (γ t)
    unfold l γ
    rw [Path.trans_apply, Path.trans_apply]
    split
    · exact hF _
    · change ((F (s.symm _) + a : ℝ) : AddCircle (1 : ℝ)) = f (q (s.symm _))
      rw [AddCircle.coe_add, ha, add_zero, hF]
  refine (winding_loop f γ l.toContinuousMap hl).trans ?_
  change l 1 - l 0 = _
  rw [l.target, l.source]
  unfold T a
  abel

theorem winding_exists (hq : IsQuotientMap q) (F : C(D, ℝ))
    (hF : Function.FactorsThrough (fun z => (F z : AddCircle (1 : ℝ))) q) :
    ∃ φ : LoopGroup (q d₀) →+ ℤ,
      ∀ d e (h : q d = q e), (φ (jump q d₀ d e h) : ℝ) = F d - F e := by
  let g : C(D, AddCircle (1 : ℝ)) := ⟨fun z => F z, by fun_prop⟩
  let f := hq.lift g hF
  exact ⟨winding f (q d₀), winding_jump q d₀ f F
    (fun z => congrArg (fun p : C(D, AddCircle (1 : ℝ)) => p z) (hq.lift_comp g hF).symm)⟩

end Teichmuller.SurfaceModels.Polygon
end
