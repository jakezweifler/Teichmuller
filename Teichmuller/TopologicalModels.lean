module

public import Teichmuller.SurfaceComparison
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Applying the topological classification of surfaces

The external theorem in `ClassificationOfSurfaces.EvalStatement` takes
half-space charts and includes surfaces with boundary. We construct the
charts and exclude the boundary cases by invariance of domain applied at
a point of an unpaired arc in the defining disc.
-/

@[expose] public noncomputable section
open scoped Manifold
open Topology Set
namespace Teichmuller.SurfaceModels

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Half := EuclideanHalfSpace 2
abbrev Disc := Metric.closedBall (0 : ℂ) 1
abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

local notation "H" => modelWithCornersEuclideanHalfSpace 2

/-- A chart on the interior of the half-space, with coordinates reversed. -/
def intoHalf : OpenPartialHomeomorph Plane Half where
  source := interior (range H)
  target := (H) ⁻¹' interior (range H)
  toFun := (H).symm
  invFun := H
  map_source' x hx := by
    change H ((H).symm x) ∈ interior (range H)
    rwa [(H).right_inv (interior_subset hx)]
  map_target' _ hx := hx
  left_inv' _ hx := (H).right_inv (interior_subset hx)
  right_inv' x _ := (H).left_inv x
  open_source := isOpen_interior
  open_target := isOpen_interior.preimage (H).continuous
  continuousOn_toFun := (H).continuous_symm.continuousOn
  continuousOn_invFun := (H).continuous.continuousOn

/-- Translate each point into the interior of the model before restricting
coordinates. This introduces no boundary points. -/
@[instance_reducible] def planeCharts : ChartedSpace Half ℂ := by
  let e : ℂ ≃ₜ Plane :=
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℂ) (F := Plane)
      (by simp [Plane])).toHomeomorph
  let y := (H).nonempty_interior.choose
  let f (z : ℂ) := (e.trans (Homeomorph.addRight (y - e z))).toOpenPartialHomeomorph
  refine ⟨univ, fun z => (f z).trans intoHalf, fun z => ?_, fun z => mem_univ _⟩
  refine ⟨mem_univ _, ?_⟩
  change e z + (y - e z) ∈ interior (range H)
  rw [add_sub_cancel]
  exact (H).nonempty_interior.choose_spec

/-- The chart type needed by the topological classification theorem. -/
@[instance_reducible] def halfCharts (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] : ChartedSpace Half S :=
  letI := planeCharts
  ChartedSpace.comp Half ℂ S

/-- This is the plane instance of
`InvarianceOfDomain.invariance_of_domain_open_map`. -/
def Invariance : Prop :=
  ∀ (f : Plane → Plane) (U : Set Plane), IsOpen U → ContinuousOn f U → InjOn f U → IsOpen (f '' U)

/-- The external Brouwer instance is on the Euclidean plane. Transfer its
open-map consequence to the complex plane used by the reference charts. -/
theorem Invariance.complex (inv : Invariance) (f : ℂ → ℂ) (U : Set ℂ) (ho : IsOpen U)
    (hc : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  let e : ℂ ≃ₜ Plane :=
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℂ) (F := Plane)
      (by simp [Plane])).toHomeomorph
  let V := e.symm ⁻¹' U
  let F := e ∘ f ∘ e.symm
  have hF : ContinuousOn F V := e.continuous.comp_continuousOn
    (hc.comp e.symm.continuous.continuousOn (mapsTo_preimage _ _))
  have hI : InjOn F V := fun _ hx _ hy he =>
    e.symm.injective (hi hx hy (e.injective he))
  have heq : e ⁻¹' (F '' V) = f '' U := by
    ext z
    constructor
    · rintro ⟨y, hy, hz⟩
      exact ⟨e.symm y, hy, e.injective hz⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨e y, ?_, ?_⟩
      · change e.symm (e y) ∈ U
        rwa [e.symm_apply_apply]
      · simp [F]
  rw [← heq]
  exact (inv _ V (ho.preimage e.symm.continuous) hF hI).preimage e.continuous

/-- A quotient by identifications supported on a closed subset is locally
unchanged away from that subset. -/
theorem free_chart {D : Type} [TopologicalSpace D] {r : D → D → Prop}
    {K : Set D} (hK : IsClosed K) (hr : ∀ x y, r x y → x ∈ K ∧ y ∈ K)
    {d : D} (hd : d ∉ K) :
    ∃ e : OpenPartialHomeomorph (Quot r) D,
      Quot.mk r d ∈ e.source ∧ e (Quot.mk r d) = d := by
  classical
  let q := Quot.mk r
  let l : Quot r → Option D := Quot.lift (fun x => if x ∈ K then none else some x)
    (by intro x y h; simp [(hr x y h).1, (hr x y h).2])
  let f : Quot r → D := fun y => (l y).getD d
  let V := {y | l y ≠ none}
  have hpre : q ⁻¹' V = Kᶜ := by
    ext x
    change (if x ∈ K then none else some x) ≠ none ↔ x ∉ K
    by_cases h : x ∈ K <;> simp [h]
  have hq : IsQuotientMap q := isQuotientMap_quot_mk
  have hv : IsOpen V := hq.isCoinducing.isOpen_preimage.mp (hpre ▸ hK.isOpen_compl)
  have hinv (x : D) (hx : x ∈ Kᶜ) : f (q x) = x := by
    change (if x ∈ K then none else some x).getD d = x
    simp [show x ∉ K from hx]
  have ht (x : D) (hx : x ∈ Kᶜ) : q x ∈ V := (Set.ext_iff.mp hpre x).mpr hx
  have hs (y : Quot r) (hy : y ∈ V) : f y ∈ Kᶜ ∧ q (f y) = y := by
    obtain ⟨x, rfl⟩ := hq.surjective y
    have hx := (Set.ext_iff.mp hpre x).mp hy
    rw [hinv x hx]
    exact ⟨hx, rfl⟩
  have hc : ContinuousOn f V := by
    rw [hq.continuousOn_isOpen_iff hv, hpre]
    exact continuousOn_id.congr hinv
  exact ⟨{ source := V, target := Kᶜ, toFun := f, invFun := q
           map_source' := fun y hy => (hs y hy).1
           map_target' := ht
           left_inv' := fun y hy => (hs y hy).2
           right_inv' := hinv
           open_source := hv
           open_target := hK.isOpen_compl
           continuousOn_toFun := hc
           continuousOn_invFun := hq.continuous.continuousOn },
    ht d hd, hinv d hd⟩

/-- A plane-charted surface cannot have an unpaired point on the circle
outside the support of the polygon identifications. -/
theorem no_free_boundary (inv : Invariance) {r : Disc → Disc → Prop}
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    (e : S ≃ₜ Quot r) {K : Set Disc} (hK : IsClosed K)
    (hr : ∀ x y, r x y → x ∈ K ∧ y ∈ K) (d : Disc) (hd : ‖d.val‖ = 1) :
    d ∈ K := by
  by_contra h
  obtain ⟨a, ha, had⟩ := free_chart hK hr h
  let s := e.symm (Quot.mk r d)
  let c := chartAt ℂ s
  let b := (c.symm.trans e.toOpenPartialHomeomorph).trans a
  have hs : s ∈ c.source := mem_chart_source ℂ s
  have he : e (c.symm (c s)) = Quot.mk r d := by rw [c.left_inv hs]; exact e.apply_symm_apply _
  have hsrc : c s ∈ b.source := by
    refine ⟨⟨c.map_source hs, mem_univ _⟩, ?_⟩
    change e (c.symm (c s)) ∈ a.source
    rwa [he]
  have hval : b (c s) = d := by
    change a (e (c.symm (c s))) = d
    rwa [he]
  let F := fun z => (b z).val
  have ho := inv.complex F _ b.open_source (continuous_subtypeVal.comp_continuousOn b.continuousOn)
    (fun _ hx _ hy heq => b.injOn hx hy (Subtype.ext heq))
  have hsub : F '' b.source ⊆ Metric.closedBall (0 : ℂ) 1 := by
    rintro _ ⟨z, _, rfl⟩
    exact (b z).property
  have hi : d.val ∈ interior (Metric.closedBall (0 : ℂ) 1) :=
    (interior_maximal hsub ho)
      ⟨c s, hsrc, congrArg Subtype.val hval⟩
  rw [interior_closedBall _ one_ne_zero, Metric.mem_ball, dist_zero_right, hd] at hi
  exact lt_irrefl _ hi

/-- Same parametrization as `Complex.ClosedUnitDisc.bdyPtOfReal`. -/
def boundary (t : ℝ) : Disc := ⟨t.fourierChar, t.fourierChar.2.le⟩

/-- The negative indices correspond to triples of edges for boundary
components. The middle edge of the first triple is left unpaired. -/
def pairedArcs (m n : ℕ) : Set Disc :=
  (fun t : ℝ => boundary (t / (m + 3 * n))) ''
    (Icc (-(3 * n)) (-2) ∪ Icc (-1) m)

theorem pairedArcs_closed (m n : ℕ) : IsClosed (pairedArcs m n) := by
  have hc : Continuous boundary := Continuous.subtype_mk
    (continuous_subtypeVal.comp Real.continuous_fourierChar) _
  exact ((isCompact_Icc.union isCompact_Icc).image
    (hc.comp (continuous_id.div_const ((m : ℝ) + 3 * n)))).isClosed

/-- No point whose parameter differs by strictly less than one turn and
is distinct from the midpoint represents that midpoint. -/
theorem boundary_parameter {r s : ℝ} (h : boundary r = boundary s)
    (hl : s - 1 < r) (hr : r < s + 1) : r = s := by
  have he : Real.fourierChar r = Real.fourierChar s :=
    Subtype.ext (congrArg (fun d : Disc => d.val) h)
  rw [Real.fourierChar_apply', Real.fourierChar_apply', Circle.exp_eq_exp] at he
  obtain ⟨k, hk⟩ := he
  have hπ : 0 < 2 * Real.pi := by positivity
  have hks : r = s + k := by
    apply mul_left_cancel₀ hπ.ne'
    rw [hk, mul_add, mul_comm (2 * Real.pi) (k : ℝ)]
  have hlo : (-1 : ℝ) < k := by linarith
  have hhi : (k : ℝ) < 1 := by linarith
  have hl' : -1 < k := by exact_mod_cast hlo
  have hr' : k < 1 := by exact_mod_cast hhi
  have hk0 : k = 0 := by omega
  simpa [hk0] using hks

theorem midpoint_free {m n : ℕ} (hn : 1 ≤ n) :
    boundary ((-3 / 2) / (m + 3 * n)) ∉ pairedArcs m n := by
  rintro ⟨t, ht, he⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hm : 0 ≤ (m : ℝ) := by positivity
  have hd : 0 < (m : ℝ) + 3 * n := by linarith
  have h1 : -3 * (n : ℝ) ≤ t := by rcases ht with ⟨a,b⟩ | ⟨a,b⟩ <;> linarith
  have h2 : t ≤ (m : ℝ) := by rcases ht with ⟨a,b⟩ | ⟨a,b⟩ <;> linarith
  have hh : t / (m + 3 * n) = (-3 / 2) / (m + 3 * n) := by
    apply boundary_parameter he
    · field_simp
      linarith
    · field_simp
      linarith
  have hp := (div_left_inj₀ hd.ne').mp hh
  rcases ht with ⟨a,b⟩ | ⟨a,b⟩ <;> linarith

/-- A homeomorphism to such a disc presentation forces zero boundary
components. The rank of the fundamental group is not used in this step. -/
theorem boundary_count_zero (inv : Invariance) {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] {m n : ℕ} {r : Disc → Disc → Prop} (e : S ≃ₜ Quot r)
    (hr : ∀ x y, r x y → x ∈ pairedArcs m n ∧ y ∈ pairedArcs m n) : n = 0 := by
  by_contra hne
  have hn := Nat.one_le_iff_ne_zero.mpr hne
  apply midpoint_free (m := m) hn
  apply no_free_boundary inv e (pairedArcs_closed m n) hr
  exact Circle.norm_coe _

/-- Both endpoints belong to the closed support of the pairings. -/
def Paired (m n : ℕ) (x y : Disc) : Prop :=
  x ∈ pairedArcs m n ∧ y ∈ pairedArcs m n

namespace Paired

variable (p n : ℕ) (x : Icc (0 : ℝ) 1) (i : Fin p)

/-- Pair of endpoints in the initial block of handles or crosscaps. -/
theorem initial (m : ℕ) (s t : ℝ) (hs : 0 ≤ s) (hs' : s ≤ m) (ht : 0 ≤ t) (ht' : t ≤ m) :
    Paired m n (boundary (s / (m + 3 * n))) (boundary (t / (m + 3 * n))) :=
  ⟨⟨s, Or.inr ⟨by linarith, hs'⟩, rfl⟩, ⟨t, Or.inr ⟨by linarith, ht'⟩, rfl⟩⟩

/-- First handle edge of `OrientableRel`. -/
theorem a :
    Paired (4 * p) n
      (boundary ((4 * i + x) / (4 * p + 3 * n)))
      (boundary ((4 * i + 3 - x) / (4 * p + 3 * n))) := by
  have hi : (i : ℝ) + 1 ≤ p := by exact_mod_cast i.isLt
  have hi' : (0 : ℝ) ≤ i := by positivity
  have hx := x.property
  have h := initial n (4 * p) (4 * (i : ℝ) + x) (4 * (i : ℝ) + 3 - x)
  push_cast at h
  apply h <;> linarith [hx.1, hx.2]

/-- Second handle edge of `OrientableRel`. -/
theorem b :
    Paired (4 * p) n
      (boundary ((4 * i + 1 + x) / (4 * p + 3 * n)))
      (boundary ((4 * i + 4 - x) / (4 * p + 3 * n))) := by
  have hi : (i : ℝ) + 1 ≤ p := by exact_mod_cast i.isLt
  have hi' : (0 : ℝ) ≤ i := by positivity
  have hx := x.property
  have h := initial n (4 * p) (4 * (i : ℝ) + 1 + x) (4 * (i : ℝ) + 4 - x)
  push_cast at h
  apply h <;> linarith [hx.1, hx.2]

/-- Crosscap edge of `NonOrientableRel`. -/
theorem crosscap :
    Paired (2 * p) n
      (boundary ((2 * i + x) / (2 * p + 3 * n)))
      (boundary ((2 * i + 1 + x) / (2 * p + 3 * n))) := by
  have hi : (i : ℝ) + 1 ≤ p := by exact_mod_cast i.isLt
  have hi' : (0 : ℝ) ≤ i := by positivity
  have hx := x.property
  have h := initial n (2 * p) (2 * (i : ℝ) + x) (2 * (i : ℝ) + 1 + x)
  push_cast at h
  apply h <;> linarith [hx.1, hx.2]

/-- Every boundary triple has a pair of glued edges and a free middle edge. -/
theorem c (m : ℕ) (j : Fin n) :
    Paired m n
      (boundary (-(3 * j + x) / (m + 3 * n)))
      (boundary (-(3 * j + 3 - x) / (m + 3 * n))) := by
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hj' : (0 : ℝ) ≤ j := by positivity
  have hx := x.property
  refine ⟨⟨-(3 * (j : ℝ) + x), ?_, rfl⟩,
    ⟨-(3 * (j : ℝ) + 3 - x), Or.inl ?_, rfl⟩⟩
  · by_cases h : j.val = 0
    · right
      simp only [h, Nat.cast_zero, mul_zero, zero_add]
      constructor <;> linarith [hx.1, hx.2, Nat.cast_nonneg (α := ℝ) m]
    · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      left
      constructor <;> linarith [hx.1, hx.2]
  · constructor <;> linarith [hx.1, hx.2]

end Paired

abbrev Family := ℕ → ℕ → Disc → Disc → Prop

/-- The signature of `classification_of_surfaces` specialized to small
spaces, with the two inductive relations left as parameters. -/
def Classification (O N : Family) : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [ChartedSpace Half S] [IsManifold H 0 S],
    Nonempty (S ≃ₜ Sphere) ∨
      ∃ p n, ((1 ≤ p ∨ 1 ≤ n) ∧ Nonempty (S ≃ₜ Quot (O p n))) ∨
        (1 ≤ p ∧ Nonempty (S ≃ₜ Quot (N p n)))

/-- The closed orientable family starts with the actual sphere.
The unused quotient with `p = n = 0` is a disc. -/
def orient (O : Family) : ℕ → Type
  | 0 => Sphere
  | p + 1 => Quot (O (p + 1) 0)

instance (O : Family) (k : ℕ) : TopologicalSpace (orient O k) := by
  cases k <;> simp only [orient] <;> infer_instance

/-- The nonorientable family starts with one crosscap. -/
abbrev nonorient (N : Family) (k : ℕ) := Quot (N (k + 1) 0)

/-- Check the constructors of the two relations using `Paired.a`,
`Paired.b`, `Paired.crosscap`, and `Paired.c`. Only this one-way
support information is used. -/
structure PairingSupport (O N : Family) : Prop where
  oriented : ∀ p n x y, O p n x y → Paired (4 * p) n x y
  unoriented : ∀ p n x y, N p n x y → Paired (2 * p) n x y

variable {O N : Family} {g : ℕ}

/-- An unpaired boundary arc in a polygon is incompatible with plane charts. -/
theorem Classification.closed_charted (classify : Classification O N) (inv : Invariance)
    (pairs : PairingSupport O N) (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] [ChartedSpace ℂ S] :
    (∃ k, Nonempty (orient O k ≃ₜ S)) ∨
      (∃ k, Nonempty (nonorient N k ≃ₜ S)) := by
  let := halfCharts S
  rcases classify S with hs | ⟨p, n, h⟩
  · obtain ⟨e⟩ := hs
    left
    exact ⟨0, ⟨e.symm⟩⟩
  rcases h with ⟨hp, ⟨e⟩⟩ | ⟨hp, ⟨e⟩⟩
  · have hn := boundary_count_zero (m := 4 * p) inv e (pairs.oriented p n)
    subst n
    cases p with
    | zero => omega
    | succ k => exact Or.inl ⟨k + 1, ⟨e.symm⟩⟩
  · have hn := boundary_count_zero (m := 2 * p) inv e (pairs.unoriented p n)
    subst n
    cases p with
    | zero => omega
    | succ k => exact Or.inr ⟨k, ⟨e.symm⟩⟩

/-- All hypotheses of the half-space classification are supplied by
`Reference`. The omitted midpoint eliminates both open-boundary branches. -/
theorem Classification.closed (classify : Classification O N) (inv : Invariance)
    (pairs : PairingSupport O N) (R : Reference g) :
    (∃ k, Nonempty (orient O k ≃ₜ R.carrier)) ∨
      (∃ k, Nonempty (nonorient N k ≃ₜ R.carrier)) :=
  classify.closed_charted inv pairs R.carrier

/-- The three topological computations concern only the
closed standard models, independently of all choices of Riemann surfaces. -/
structure ClosedModelGroups (O N : Family) : Prop where
  sphere : ∃ x : Sphere, Subsingleton (FundamentalGroup Sphere x)
  handles : ∀ p, 1 ≤ p → ∃ x : Quot (O p 0), Nonempty
    (Additive (Group.Abelianization (FundamentalGroup (Quot (O p 0)) x)) ≃+ (Fin (2 * p) → ℤ))
  crosscaps : ∀ p, 1 ≤ p → ∃ (x : Quot (N p 0))
    (z : Additive (Group.Abelianization (FundamentalGroup (Quot (N p 0)) x))), z ≠ 0 ∧ z + z = 0

theorem ClosedModelGroups.rank (groups : ClosedModelGroups O N) (k : ℕ) :
    ∃ x : orient O k, Nonempty
      (Additive (Group.Abelianization (FundamentalGroup (orient O k) x)) ≃+ (Fin (2 * k) → ℤ)) := by
  cases k with
  | succ p => exact groups.handles (p + 1) (by omega)
  | zero =>
    obtain ⟨x, hx⟩ := groups.sphere
    let G := FundamentalGroup Sphere x
    let : Subsingleton G := hx
    have hsource : Subsingleton (Additive (Group.Abelianization G)) :=
      ⟨by
        intro a b
        change (a.toMul : Group.Abelianization G) = b.toMul
        induction a.toMul using Quotient.inductionOn with
        | _ s =>
          induction b.toMul using Quotient.inductionOn with
          | _ t => rw [Subsingleton.elim s t]⟩
    let f : Additive (Group.Abelianization G) →+ (Fin (2 * 0) → ℤ) := 0
    have he : Function.Bijective f :=
      ⟨fun a b _ => hsource.elim a b, fun _ => ⟨0, funext fun i => Fin.elim0 i⟩⟩
    exact ⟨x, ⟨AddEquiv.ofBijective f he⟩⟩

/-- The remaining smooth inputs are independent of the polygonal models. -/
theorem Classification.hasMarkings (classify : Classification O N) (inv : Invariance)
    (pairs : PairingSupport O N) (groups : ClosedModelGroups O N) (R : Reference g)
    (smooth : ∀ X : RiemannSurface g, Nonempty (R.carrier ≃ₜ X.ref.carrier) →
      Nonempty (SurfaceEquiv R.carrier X.ref.carrier))
    (reflection : ∃ (r : SurfaceDiff R.carrier) (x : R.carrier),
      LinearMap.det (surfaceDifferential r x) < 0) : HasMarkings R :=
  hasMarkings_of_topological_models R (orient O) (nonorient N) groups.rank
    (fun k => groups.crosscaps (k + 1) (by omega))
    (classify.closed inv pairs) smooth reflection

end Teichmuller.SurfaceModels
end
