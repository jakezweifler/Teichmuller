module

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Adding ordered marked points

On a connected Hausdorff surface, deleting a finite set preserves connectedness.
An ordered configuration with one extra mark is an open subspace of the product
of the old configuration space and the surface. Projection is open and its
fibres are punctured surfaces. These two facts give the induction on the marks.

Only topological charts into the complex plane are used here.
-/

@[expose] public section

open Set Function Metric Topology

namespace Teichmuller

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The connectedness step for forgetful maps. Nonempty fibres give surjectivity. -/
theorem connectedSpace_of_open_fibers [ConnectedSpace Y] (f : X → Y)
    (hc : Continuous f) (ho : IsOpenMap f) (hf : ∀ y, IsConnected (f ⁻¹' {y})) :
    ConnectedSpace X := by
  have hs : Surjective f := fun y ↦ (hf y).nonempty
  have hq := (ho.isQuotientMap hc hs).isCoinducing
  apply connectedSpace_iff_univ.mpr
  simpa only [preimage_univ] using
    hq.isConnected_preimage_of_isClosed hf isClosed_univ isConnected_univ

private theorem punctured_image {f : X → Y} {s : Set X} {x : X} (hx : x ∈ s)
    (hi : InjOn f s) (hc : ContinuousOn f s) (hs : IsConnected (s \ {x})) :
    IsConnected (f '' s \ {f x}) := by
  have he := hi.image_sdiff (t := {x})
  rw [inter_eq_right.mpr (singleton_subset_iff.mpr hx), image_singleton] at he
  rw [← he]
  exact hs.image _ (hc.mono sdiff_subset)

/-- Every punctured open disk in ℂ is connected. -/
theorem punctured_disk (z : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball z r \ {z}) := by
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall z r
  have hs : e.source = univ := by simp [e]
  have ht : e.target = ball z r := OpenPartialHomeomorph.univBall_target z hr
  have h : IsConnected (e.source \ {0}) := by
    have he : e.source \ {0} = ({0} : Set ℂ)ᶜ := by ext; simp [hs]
    rw [he]
    exact isConnected_compl_singleton_of_one_lt_rank (by simp) _
  have hp := punctured_image (x := 0) (by rw [hs]; trivial) e.injOn e.continuousOn h
  rw [e.image_source_eq_target, ht, show e 0 = z by simp [e]] at hp
  exact hp

/-- Shrink a chart about the point inside the specified open set. -/
theorem exists_punctured_neighborhood [ChartedSpace ℂ X] {s : Set X} {x : X}
    (hs : IsOpen s) (hx : x ∈ s) :
    ∃ v : Set X, IsOpen v ∧ x ∈ v ∧ v ⊆ s ∧ IsConnected (v \ {x}) := by
  let e := chartAt ℂ x
  have hex : x ∈ e.source := mem_chart_source ℂ x
  have hopen := e.isOpen_image_of_subset_source (e.open_source.inter hs) inter_subset_left
  obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.mp hopen (e x) ⟨x, ⟨hex, hx⟩, rfl⟩
  have ht : ball (e x) r ⊆ e.symm.source := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hr' hy
    exact e.map_source hz.1
  have hb : e x ∈ ball (e x) r := mem_ball_self hr
  refine ⟨e.symm '' ball (e x) r, e.symm.isOpen_image_of_subset_source isOpen_ball ht,
    ⟨e x, hb, e.left_inv hex⟩, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hr' hy
    rw [e.left_inv hz.1]
    exact hz.2
  · have hp := punctured_image hb (e.symm.injOn.mono ht) (e.symm.continuousOn.mono ht)
      (punctured_disk _ hr)
    rwa [e.left_inv hex] at hp

/-- Extend one side of an open separation over the missing point. -/
private theorem extend_side [T1Space X] {s v u w : Set X} {x : X}
    (hs : IsPreconnected s) (hv : IsOpen v) (hx : x ∈ v)
    (hu : IsOpen u) (hw : IsOpen w) (hcover : s \ {x} ⊆ u ∪ w)
    (hside : v \ {x} ⊆ u) (huw : s \ {x} ∩ (u ∩ w) = ∅) :
    s \ {x} ⊆ u ∨ s \ {x} ⊆ w := by
  have hc : s ⊆ (u ∪ v) ∪ (w \ {x}) := by
    intro y hy
    by_cases h : y = x
    · exact Or.inl (Or.inr (h ▸ hx))
    rcases hcover ⟨hy, h⟩ with h' | h'
    · exact Or.inl (Or.inl h')
    · exact Or.inr ⟨h', h⟩
  have hd : s ∩ ((u ∪ v) ∩ (w \ {x})) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro y ⟨hy, huv, hw', hne⟩
    have hyu := huv.elim id fun hyv ↦ hside ⟨hyv, hne⟩
    exact (not_nonempty_iff_eq_empty.mpr huw) ⟨y, ⟨hy, hne⟩, hyu, hw'⟩
  rcases isPreconnected_iff_subset_of_disjoint.mp hs _ _ (hu.union hv)
      (hw.sdiff isClosed_singleton) hc hd with h | h
  · exact Or.inl fun _ hy ↦ (h hy.1).elim id fun hyv ↦ hside ⟨hyv, hy.2⟩
  · exact Or.inr fun _ hy ↦ (h hy.1).1

/-- The punctured disk lies on one side of every putative separation. -/
theorem punctured_open_connected [T1Space X] [ChartedSpace ℂ X] {s : Set X} {x : X}
    (hs : IsOpen s) (hsc : IsPreconnected s) (hx : x ∈ s) : IsConnected (s \ {x}) := by
  obtain ⟨v, hv, hxv, hvs, hvc⟩ := exists_punctured_neighborhood hs hx
  have hsub : v \ {x} ⊆ s \ {x} := fun _ hy ↦ ⟨hvs hy.1, hy.2⟩
  refine ⟨hvc.nonempty.mono hsub, isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
  intro u w hu hw hcover hd
  have hdv : v \ {x} ∩ (u ∩ w) = ∅ :=
    subset_empty_iff.mp ((inter_subset_inter_left _ hsub).trans hd.subset)
  rcases isPreconnected_iff_subset_of_disjoint.mp hvc.2 _ _ hu hw
      (hsub.trans hcover) hdv with h | h
  · exact extend_side hsc hv hxv hu hw hcover h hd
  · rw [union_comm] at hcover
    rw [inter_comm u w] at hd
    exact (extend_side hsc hv hxv hw hu hcover h hd).symm

/-- A connected surface remains connected after removing finitely many points. -/
theorem surface_compl_finite_connected [T1Space X] [ChartedSpace ℂ X] [ConnectedSpace X]
    {s : Set X} (hs : s.Finite) : IsConnected sᶜ := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using (isConnected_univ (α := X))
  | @insert x s hx hs ih =>
    have he : (insert x s)ᶜ = sᶜ \ {x} := by ext; simp [and_comm]
    rw [he]
    exact punctured_open_connected hs.isClosed.isOpen_compl ih.2 hx

/-- Ordered distinct points, with the subspace topology of the finite product. -/
abbrev Configuration (X : Type*) (n : ℕ) := {p : Fin n → X // Injective p}

namespace Configuration

variable {n : ℕ}

/-- The extra point avoids each of the old marks. -/
def extra (X : Type*) (n : ℕ) : Set (Configuration X n × X) :=
  {p | p.2 ∉ range p.1.val}

theorem extra_open [T2Space X] : IsOpen (extra X n) := by
  have he : extra X n = ⋂ i : Fin n, {p : Configuration X n × X | p.1.val i ≠ p.2} := by
    ext p
    simp [extra]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_ne_fun ((continuous_apply i).comp
    (continuous_subtypeVal.comp continuous_fst)) continuous_snd

def forget (p : extra X n) : Configuration X n := p.val.1

theorem forget_continuous : Continuous (forget (X := X) (n := n)) :=
  continuous_fst.comp continuous_subtypeVal

theorem forget_open [T2Space X] : IsOpenMap (forget (X := X) (n := n)) :=
  isOpenMap_fst.comp extra_open.isOpenMap_subtypeVal

/-- A fibre consists of precisely the choices of a point off the marked set. -/
theorem forget_fiber [T1Space X] [ChartedSpace ℂ X] [ConnectedSpace X]
    (q : Configuration X n) : IsConnected (forget ⁻¹' {q}) := by
  let f : ↥((range q.val)ᶜ) → extra X n := fun x => ⟨(q, x.val), x.property⟩
  have hc : Continuous f :=
    (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
  have he : forget ⁻¹' {q} = range f := by
    ext p
    constructor
    · rintro (hp : forget p = q)
      subst q
      exact ⟨⟨p.val.2, p.property⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      rfl
  rw [he]
  have : ConnectedSpace (↥((range q.val)ᶜ)) :=
    isConnected_iff_connectedSpace.mp (surface_compl_finite_connected (finite_range q.val))
  exact isConnected_range hc

/-- Give the newly added point index zero. -/
def cons (p : extra X n) : Configuration X (n + 1) :=
  ⟨Fin.cons p.val.2 p.val.1.val, Fin.cons_injective_iff.mpr ⟨p.property, p.val.1.property⟩⟩

theorem cons_continuous : Continuous (cons (X := X) (n := n)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero]
    exact continuous_snd.comp continuous_subtypeVal
  | succ i =>
    simp only [Fin.cons_succ]
    exact (continuous_apply i).comp (continuous_subtypeVal.comp forget_continuous)

omit [TopologicalSpace X] in
theorem cons_surjective : Surjective (cons (X := X) (n := n)) := by
  intro p
  have h : Injective (Fin.cons (p.val 0) (Fin.tail p.val) : Fin (n+1) → X) := by
    rw [Fin.cons_self_tail]
    exact p.property
  obtain ⟨h0, ht⟩ := Fin.cons_injective_iff.mp h
  exact ⟨⟨(⟨Fin.tail p.val, ht⟩, p.val 0), h0⟩, Subtype.ext (Fin.cons_self_tail p.val)⟩

end Configuration

/-- The ordered configuration space of any connected Hausdorff surface is connected. -/
theorem configuration_connected (X : Type*) [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [ConnectedSpace X] (n : ℕ) : ConnectedSpace (Configuration X n) := by
  induction n with
  | zero =>
    have : Nonempty (Configuration X 0) := ⟨⟨Fin.elim0, injective_of_subsingleton _⟩⟩
    infer_instance
  | succ n ih =>
    have : ConnectedSpace (Configuration X n) := ih
    have : ConnectedSpace (Configuration.extra X n) :=
      connectedSpace_of_open_fibers Configuration.forget Configuration.forget_continuous
        Configuration.forget_open Configuration.forget_fiber
    exact Configuration.cons_surjective.connectedSpace Configuration.cons_continuous

/-- Apply the forgetful-map argument to isomorphism classes. Here `C y` is a
representative of the unmarked curve `y`. The map `mark y` may identify tuples
related by an automorphism of `C y`. -/
theorem pointed_connected_of_forget [ConnectedSpace Y] (n : ℕ)
    (forget : X → Y) (hc : Continuous forget) (ho : IsOpenMap forget)
    (C : Y → Type*) [∀ y, TopologicalSpace (C y)] [∀ y, T2Space (C y)]
    [∀ y, ChartedSpace ℂ (C y)] [∀ y, ConnectedSpace (C y)]
    (mark : ∀ y, Configuration (C y) n → X)
    (hmark : ∀ y, Continuous (mark y))
    (hf : ∀ y, range (mark y) = forget ⁻¹' {y}) : ConnectedSpace X := by
  apply connectedSpace_of_open_fibers forget hc ho
  intro y
  have := configuration_connected (C y) n
  rw [← hf y]
  exact isConnected_range (hmark y)

end Teichmuller

end
