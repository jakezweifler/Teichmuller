module

public import Teichmuller.ClassificationInvariance
public import Teichmuller.ReferenceCover
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Generators for the abelianized fundamental group of a polygon quotient

Suppose a surface is presented as a quotient of a simply connected space.
Join a fixed basepoint to each lift of a point in the quotient. Differences
of these paths give loops, and they generate the abelianized fundamental
group. This uses no path lifting property for the quotient map.

The proof uses additive path integrals with values in an arbitrary abelian
group. They have potentials on simply connected sets. If the potential
upstairs is constant on the fibres, it descends to a global potential.
-/

@[expose] public noncomputable section
open Set Filter Topology Metric
namespace Teichmuller.SurfaceModels

variable {X D A : Type} [TopologicalSpace X] [TopologicalSpace D] [AddCommGroup A]

/-- The group used in the genus condition on a reference surface. -/
abbrev LoopGroup (x : X) := Additive (Group.Abelianization (FundamentalGroup X x))

/-- The abelianized class of a based loop. -/
def loopClass {x : X} (p : Path x x) : LoopGroup x :=
  Additive.ofMul (Group.Abelianization.of (FundamentalGroup.fromPath (.mk p)))

theorem loopClass_surjective (x : X) : Function.Surjective (@loopClass X _ x) := by
  intro z
  obtain ⟨g, hg⟩ := Group.Abelianization.surjective_of _ z.toMul
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  refine ⟨p, ?_⟩
  unfold loopClass
  rw [hp]
  exact congrArg Additive.ofMul hg

namespace Polygon

variable {b x y z : X}

/-- Close a path using chosen paths to its endpoints. -/
def weight (r : ∀ x, Path b x) (χ : LoopGroup b →+ A) (p : Path x y) : A :=
  χ (loopClass (((r x).trans p).trans (r y).symm))

variable (r : ∀ x, Path b x) (χ : LoopGroup b →+ A)

theorem weight_homotopic {p q : Path x y} (h : p.Homotopic q) :
    weight r χ p = weight r χ q := by
  unfold weight loopClass
  rw [Path.Homotopic.Quotient.eq.mpr (((Path.Homotopic.refl _).hcomp h).hcomp
    (Path.Homotopic.refl _))]

theorem weight_cast {x' y' : X} (p : Path x y) (hx : x' = x) (hy : y' = y) :
    weight r χ (p.cast hx hy) = weight r χ p := by
  subst x' y'
  rfl

private theorem loopClass_trans (p q : Path b b) :
    loopClass (p.trans q) = loopClass p + loopClass q := by
  unfold loopClass
  rw [add_comm]
  change Additive.ofMul (Group.Abelianization.of
      (FundamentalGroup.fromPath (.mk q) * FundamentalGroup.fromPath (.mk p))) = _
  rw [map_mul]
  rfl

theorem weight_trans (p : Path x y) (q : Path y z) :
    weight r χ (p.trans q) = weight r χ p + weight r χ q := by
  unfold weight
  rw [← map_add, ← loopClass_trans]
  unfold loopClass
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  have hcancel {u v w : X} (a : Path.Homotopic.Quotient u v)
      (c : Path.Homotopic.Quotient v w) :
      a.symm.trans (a.trans c) = c := by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  rw [hcancel]

@[simp] theorem weight_refl (x : X) : weight r χ (Path.refl x) = 0 := by
  have h := weight_trans r χ (Path.refl x) (Path.refl x)
  rw [weight_homotopic r χ (Path.Homotopic.refl_trans _)] at h
  exact (left_eq_add.mp h)

theorem weight_loop (p : Path b b) : weight r χ p = χ (loopClass p) := by
  have hh : χ (loopClass ((r b).trans (r b).symm)) = 0 := by
    unfold loopClass
    rw [Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.trans_symm _)]
    change χ (Additive.ofMul (Group.Abelianization.of (1 : FundamentalGroup X b))) = 0
    rw [map_one]
    exact map_zero χ
  unfold weight
  rw [loopClass_trans, loopClass_trans, map_add, map_add]
  rw [loopClass_trans, map_add] at hh
  rw [add_right_comm, hh, zero_add]

theorem weight_potential {U : Set X} (hu : IsSimplyConnected U) :
    ∃ w : X → A, ∀ {x y : X} (p : Path x y), range p ⊆ U →
      weight r χ p = w y - w x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hu.nonempty
  choose a ha using fun y (hy : y ∈ U) => hu.isPathConnected.joinedIn x₀ hx₀ y hy
  refine ⟨fun y => if hy : y ∈ U then weight r χ (a y hy) else 0, ?_⟩
  intro x y p hp
  have hx := hp ⟨0, p.source⟩
  have hy := hp ⟨1, p.target⟩
  have heq : (a y hy).Homotopic ((a x hx).trans p) := by
    apply homotopic_of_range_subset hu (range_subset_iff.mpr (ha y hy))
    rw [Path.trans_range]
    exact union_subset (range_subset_iff.mpr (ha x hx)) hp
  simp only [dite_eq_left hx, dite_eq_left hy]
  rw [weight_homotopic r χ heq, weight_trans, add_sub_cancel_left]

theorem simplyConnected_nhds [ChartedSpace ℂ X] (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U := by
  let e := chartAt ℂ x
  have hx := mem_chart_source ℂ x
  obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
  let f := e.symm.restrOpen (ball (e x) ε) isOpen_ball
  have hf : f.source = ball (e x) ε := by
    unfold f
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.mpr hs
  refine ⟨f.target, f.open_target, ?_, ?_⟩
  · have h := f.map_source (show e x ∈ f.source by rw [hf]; exact mem_ball_self hε)
    change e.symm (e x) ∈ f.target at h
    rwa [e.left_inv hx] at h
  · let : SimplyConnectedSpace f.source := by
      rw [hf]
      let : ContractibleSpace (ball (e x) ε) :=
        (convex_ball (e x) ε).contractibleSpace ⟨_, mem_ball_self hε⟩
      infer_instance
    exact f.toHomeomorphSourceTarget.symm.toHomotopyEquiv.simplyConnectedSpace

/-- A potential on lifted paths controls all paths in a simply connected
open set. The difference with a local potential is locally constant on the
preimage of the set, hence constant on the set itself. -/
theorem potential_local [LocallyPathConnectedSpace D]
    (q : C(D, X)) (hq : IsQuotientMap q) (w : X → A)
    (hw : ∀ {d e : D} (p : Path d e), weight r χ (p.map q.continuous) = w (q e) - w (q d))
    {U : Set X} (ho : IsOpen U) (hu : IsSimplyConnected U)
    (p : Path x y) (hp : range p ⊆ U) : weight r χ p = w y - w x := by
  obtain ⟨v, hv⟩ := weight_potential r χ hu
  let f (u : X) := w u - v u
  let : TopologicalSpace A := ⊥
  have := discreteTopology_bot A
  have hc : ContinuousOn f U := by
    rw [hq.continuousOn_isOpen_iff ho]
    intro d hd
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := f (q d))).congr_of_eventuallyEq
    filter_upwards [pathComponentIn_mem_nhds ((ho.preimage q.continuous).mem_nhds hd)] with e he
    obtain ⟨s, hs⟩ := he
    have h := (hw s).symm.trans (hv (s.map q.continuous) (range_subset_iff.mpr hs))
    change w (q e) - v (q e) = w (q d) - v (q d)
    rw [sub_eq_sub_iff_add_eq_add, add_comm (w (q d))]
    exact sub_eq_sub_iff_add_eq_add.mp h
  let := hu.simplyConnectedSpace
  have h := (IsLocallyConstant.iff_continuous _).mpr hc.domRestrict
  have he : w y - v y = w x - v x :=
    h.apply_eq_of_preconnectedSpace ⟨y, hp ⟨1, p.target⟩⟩ ⟨x, hp ⟨0, p.source⟩⟩
  rw [hv p hp, eq_comm, sub_eq_sub_iff_add_eq_add, add_comm (v y)]
  exact sub_eq_sub_iff_add_eq_add.mp he

open scoped unitInterval in
private theorem eventually_subpath_range (p : Path x y) (t : I)
    {U : Set X} (hu : IsOpen U) (ht : p t ∈ U) :
    ∀ᶠ s in 𝓝 t, range (p.subpath t s) ⊆ U := by
  have hc : Continuous (fun z : I × I => p.subpath t z.1 z.2) :=
    p.subpath_continuous_family.comp (continuous_const.prodMk continuous_id)
  have h : ∀ᶠ s in 𝓝 t, ∀ u ∈ (univ : Set I), p.subpath t s u ∈ U := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro u _
    apply hc.continuousAt.eventually
    apply hu.mem_nhds
    simpa using ht
  exact h.mono fun _ hs => range_subset_iff.mpr (fun u => hs u trivial)

/-- A potential on the quotient that works along all paths in the source
works along arbitrary paths, even though the quotient need not lift paths. -/
theorem potential_global [LocallyPathConnectedSpace D] [ChartedSpace ℂ X]
    (q : C(D, X)) (hq : IsQuotientMap q) (w : X → A)
    (hw : ∀ {d e : D} (p : Path d e), weight r χ (p.map q.continuous) = w (q e) - w (q d))
    (p : Path x y) : weight r χ p = w y - w x := by
  let f (t : unitInterval) := weight r χ (p.subpath 0 t) - w (p t)
  have hf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro t
    obtain ⟨U, ho, ht, hu⟩ := simplyConnected_nhds (p t)
    filter_upwards [eventually_subpath_range p t ho ht] with s hs
    unfold f
    rw [← weight_homotopic r χ (Path.Homotopic.subpath_trans_subpath p 0 t s),
      weight_trans, potential_local r χ q hq w hw ho hu _ hs]
    abel
  have h := hf.apply_eq_of_preconnectedSpace 1 0
  unfold f at h
  rw [Path.subpath_zero_one, weight_cast, Path.subpath_self, weight_refl, p.source, p.target] at h
  exact sub_eq_iff_eq_add.mp h |>.trans (by abel)

variable [SimplyConnectedSpace D] (q : C(D, X)) (d₀ : D)

/-- Value of the potential upstairs, obtained by integration from `d₀`. -/
def potential (d : D) : A :=
  weight r χ ((PathConnectedSpace.somePath d₀ d).map q.continuous)

theorem potential_map {d e : D} (p : Path d e) :
    weight r χ (p.map q.continuous) = potential r χ q d₀ e - potential r χ q d₀ d := by
  have h := SimplyConnectedSpace.paths_homotopic (PathConnectedSpace.somePath d₀ e)
    ((PathConnectedSpace.somePath d₀ d).trans p)
  unfold potential
  rw [weight_homotopic r χ (h.map q), Path.map_trans, weight_trans, add_sub_cancel_left]

/-- The potential records the entire character of the loop group. -/
theorem character_zero [LocallyPathConnectedSpace D] [ChartedSpace ℂ X]
    (hq : IsQuotientMap q) (hw : Function.FactorsThrough (potential r χ q d₀) q) :
    χ = 0 := by
  obtain ⟨w, he⟩ := (Function.factorsThrough_iff _).mp hw
  have hh {d e : D} (p : Path d e) : weight r χ (p.map q.continuous) = w (q e) - w (q d) := by
    rw [potential_map r χ q d₀, he]
    rfl
  apply AddMonoidHom.ext
  intro a
  obtain ⟨p, rfl⟩ := loopClass_surjective b a
  rw [← weight_loop r χ, potential_global r χ q hq w hh, sub_self]
  rfl

theorem weight_symm (p : Path x y) : weight r χ p.symm = -weight r χ p := by
  apply eq_neg_of_add_eq_zero_right
  rw [← weight_trans, weight_homotopic r χ (Path.Homotopic.trans_symm _), weight_refl]

/-- Reach a point by one lift and return by another. -/
def jump (d e : D) (h : q d = q e) : LoopGroup (q d₀) :=
  loopClass (((PathConnectedSpace.somePath d₀ d).map q.continuous).trans
    (((PathConnectedSpace.somePath d₀ e).map q.continuous).symm.cast h rfl))

theorem jump_eq (a : ∀ x, Path (q d₀) x) (φ : LoopGroup (q d₀) →+ A)
    (d e : D) (h : q d = q e) :
    φ (jump q d₀ d e h) = potential a φ q d₀ d - potential a φ q d₀ e := by
  unfold jump
  rw [← weight_loop a φ, weight_trans, weight_cast, weight_symm, sub_eq_add_neg]
  rfl

/-- Moving both lifts along paths with the same projection preserves their loop class. -/
theorem jump_eq_of_paths [PathConnectedSpace X] {d e d' e' : D}
    (h : q d = q e) (h' : q d' = q e')
    (p : Path d d') (s : Path e e') (hs : ∀ t, q (p t) = q (s t)) :
    jump q d₀ d e h = jump q d₀ d' e' h' := by
  let a := PathConnectedSpace.somePath (q d₀)
  let φ := AddMonoidHom.id (LoopGroup (q d₀))
  change φ (jump q d₀ d e h) = φ (jump q d₀ d' e' h')
  have he : p.map q.continuous = (s.map q.continuous).cast h h' := by
    ext t
    exact hs t
  have hf := potential_map a φ q d₀ p
  rw [he, weight_cast, potential_map a φ q d₀] at hf
  rw [jump_eq q d₀ a φ, jump_eq q d₀ a φ, sub_eq_sub_iff_add_eq_add]
  rw [sub_eq_sub_iff_add_eq_add] at hf
  rw [add_comm, hf]

open scoped unitInterval in
/-- In particular a whole pair of identified edges contributes only one generator. -/
theorem jump_eq_along [PathConnectedSpace X] (u v : I → D)
    (hu : Continuous u) (hv : Continuous v) (h : ∀ t, q (u t) = q (v t)) (t : I) :
    jump q d₀ (u t) (v t) (h t) = jump q d₀ (u 0) (v 0) (h 0) := by
  let : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, left_mem_Icc.mpr zero_le_one⟩)
  let p := PathConnectedSpace.somePath t 0
  exact jump_eq_of_paths q d₀ (h t) (h 0) (p.map hu) (p.map hv) (fun x => h (p x))

/-- Characters are determined by the jumps. -/
theorem character_ext [PathConnectedSpace X] [LocallyPathConnectedSpace D] [ChartedSpace ℂ X]
    (hq : IsQuotientMap q) {φ ψ : LoopGroup (q d₀) →+ A}
    (h : ∀ d e (h : q d = q e), φ (jump q d₀ d e h) = ψ (jump q d₀ d e h)) : φ = ψ := by
  apply sub_eq_zero.mp
  let a := PathConnectedSpace.somePath (q d₀)
  apply character_zero a (φ - ψ) q d₀ hq
  intro d e he
  apply sub_eq_zero.mp
  rw [← jump_eq q d₀ a (φ - ψ) d e he, AddMonoidHom.sub_apply, h d e he, sub_self]

end Polygon
end Teichmuller.SurfaceModels
end
