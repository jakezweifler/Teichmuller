module

public import Teichmuller.Riemann
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Connected.Clopen

/-!
# From smooth surface classification to oriented markings

A diffeomorphism between connected Riemann surfaces has a single orientation
sign. The chosen chart at a point may jump, so continuity of the determinant
in those varying charts cannot be assumed. We fix charts near one point and
compare determinants by the chain rule. Holomorphic coordinate changes have
nonnegative real determinant, which suffices to transfer a strict sign.
-/

@[expose] public noncomputable section
open scoped ContDiff Manifold Topology
open Complex
namespace Teichmuller

local notation "J" => 𝓘(ℝ, ℂ)
local notation "K" => 𝓘(ℂ, ℂ)
variable {S T U : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [TopologicalSpace U] [ChartedSpace ℂ U]

namespace SurfaceSign

/-- Real differential of a map in the preferred charts. -/
def matrix (f : S → T) (x : S) : ℂ →ₗ[ℝ] ℂ :=
  ((tangentSpaceCastModel J (f x)).toLinearEquiv.toLinearMap).comp
    ((mfderiv J J f x).toLinearMap.comp
      (tangentSpaceCastModel J x).symm.toLinearEquiv.toLinearMap)

theorem matrix_comp {f : S → T} {g : T → U} {x : S}
    (hg : MDifferentiableAt J J g (f x)) (hf : MDifferentiableAt J J f x) :
    matrix (g ∘ f) x = (matrix g (f x)).comp (matrix f x) := by
  unfold matrix
  rw [mfderiv_comp x hg hf]
  rfl

theorem matrix_plane (h : ℂ → ℂ) (z : ℂ) :
    matrix h z = (fderiv ℝ h z).toLinearMap := by
  unfold matrix
  rw [mfderiv_eq_fderiv]
  rfl

theorem matrix_chart {f : S → T} {x : S} (hf : MDifferentiableAt J J f x) :
    matrix f x =
      (fderiv ℝ (chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)).toLinearMap := by
  unfold matrix
  rw [hf.mfderiv, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  rfl

/-- A holomorphic change of complex coordinates preserves the weak sign. -/
theorem det_nonneg {f : S → T} {x : S} (hf : MDifferentiableAt J J f x)
    (hh : MDifferentiableAt K K f x) : 0 ≤ LinearMap.det (matrix f x) := by
  let d : ℂ →L[ℂ] ℂ := (tangentSpaceCastModel K (f x)) ∘L
    (mfderiv K K f x) ∘L (tangentSpaceCastModel K x).symm
  have hc : HasFDerivWithinAt (writtenInExtChartAt J J x f) d
      (Set.range J) ((extChartAt J x) x) := hh.hasMFDerivAt.2
  have hu : UniqueDiffWithinAt ℝ (Set.range J) ((extChartAt J x) x) :=
    (J).uniqueDiffOn _ (Set.mem_range_self ((chartAt ℂ x) x))
  have he : LinearMap.toContinuousLinearMap (matrix f x) = d.restrictScalars ℝ :=
    hu.eq hf.hasMFDerivAt.2 (hc.restrictScalars ℝ)
  have hi : d I = I * d 1 := by simpa only [smul_eq_mul, mul_one] using d.map_smul I (1 : ℂ)
  rw [det_eq_jacobian, he, Wirtinger.jacobian]
  change 0 ≤ (d 1).re * (d I).im - (d 1).im * (d I).re
  rw [hi, I_mul_im, I_mul_re, mul_neg, sub_neg_eq_add]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

end SurfaceSign

/-- The preferred real coordinate charts induce a common orientation. -/
def OrientedCharts (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] : Prop :=
  ∀ x y z : S, z ∈ (chartAt ℂ x).source → z ∈ (chartAt ℂ y).source →
    0 < LinearMap.det (fderiv ℝ (chartAt ℂ y ∘ (chartAt ℂ x).symm)
      (chartAt ℂ x z)).toLinearMap

namespace SurfaceSign

private theorem mdiff_transition (𝕜 : Type) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ]
    [IsManifold 𝓘(𝕜, ℂ) ∞ S] {x y z : S}
    (hx : z ∈ (chartAt ℂ x).source) (hy : z ∈ (chartAt ℂ y).source) :
    MDifferentiableAt 𝓘(𝕜, ℂ) 𝓘(𝕜, ℂ) (chartAt ℂ y ∘ (chartAt ℂ x).symm)
      (chartAt ℂ x z) := by
  let a := chartAt ℂ x
  let b := chartAt ℂ y
  have hu : a.symm (a z) ∈ b.source := by rwa [a.left_inv hx]
  exact (((contMDiffOn_chart (x := y) (I := 𝓘(𝕜, ℂ)) (n := ∞)).contMDiffAt
    (b.open_source.mem_nhds hu)).mdifferentiableAt (by simp)).comp _
    (((contMDiffOn_chart_symm (x := x) (I := 𝓘(𝕜, ℂ)) (n := ∞)).contMDiffAt
      (a.open_target.mem_nhds (a.map_source hx))).mdifferentiableAt (by simp))

/-- Holomorphic transition functions have positive real Jacobian. -/
theorem oriented_of_complex (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold J ∞ S] [IsManifold K ∞ S] : OrientedCharts S := by
  intro x y z hx hy
  let a := chartAt ℂ x
  let b := chartAt ℂ y
  let e := a.symm.trans b
  have hf := mdiff_transition ℝ hx hy
  have hg : MDifferentiableAt J J e.symm (e (a z)) := by
    rw [OpenPartialHomeomorph.trans_apply, a.left_inv hx]
    exact mdiff_transition ℝ hy hx
  have h := det_nonneg hf (mdiff_transition ℂ hx hy)
  rw [matrix_plane] at h
  refine lt_of_le_of_ne h ?_
  intro hn
  have he : a z ∈ e.source := ⟨a.map_source hx, by
    change a.symm (a z) ∈ b.source
    rwa [a.left_inv hx]⟩
  have hi : (e.symm ∘ e) =ᶠ[𝓝 (a z)] id := e.eventually_left_inverse he
  have hc := matrix_comp (f := e) (g := e.symm) hg hf
  rw [matrix_plane, hi.fderiv_eq, fderiv_id] at hc
  have hd := congrArg LinearMap.det hc
  change LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ) = _ at hd
  change 0 = LinearMap.det (fderiv ℝ e (a z)).toLinearMap at hn
  rw [LinearMap.det_id, LinearMap.det_comp, matrix_plane e, ← hn, mul_zero] at hd
  exact one_ne_zero hd

section
variable [IsManifold J ∞ S] [IsManifold J ∞ T]

/-- In a *fixed* pair of charts the determinant is continuous. Its sign
controls the sign in the charts chosen separately at each nearby point. -/
theorem sign_in_oriented_chart (hS : OrientedCharts S) (hT : OrientedCharts T)
    (f : SurfaceEquiv S T) (k : ℝ) (x y : S)
    (hy : y ∈ (chartAt ℂ x).source) (hz : f y ∈ (chartAt ℂ (f x)).source)
    (hp : 0 < k * (fderiv ℝ (chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm) (chartAt ℂ x y)).det) :
    0 < k * LinearMap.det (surfaceDifferential f y) := by
  let a := chartAt ℂ x
  let b := chartAt ℂ (f x)
  have hey : a.symm (a y) = y := a.left_inv hy
  have hc : f (a.symm (a y)) ∈ b.source := by rwa [hey]
  have ha : MDifferentiableAt J J a.symm (a y) :=
    ((show ContMDiffOn J J ∞ a.symm a.target from contMDiffOn_chart_symm).contMDiffAt
      (a.open_target.mem_nhds (a.map_source hy))).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt J J b (f (a.symm (a y))) :=
    ((show ContMDiffOn J J ∞ b b.source from contMDiffOn_chart).contMDiffAt
      (b.open_source.mem_nhds hc)).mdifferentiableAt (by simp)
  have da : 0 ≤ LinearMap.det (matrix a.symm (a y)) := by
    rw [matrix_chart ha, hey]
    exact (hS x y y hy (mem_chart_source _ _)).le
  have db : 0 ≤ LinearMap.det (matrix b (f (a.symm (a y)))) := by
    rw [matrix_chart hb, hey]
    exact (hT (f y) (f x) (f y) (mem_chart_source _ _) hz).le
  have hf := f.mdifferentiable (by simp) (a.symm (a y))
  change 0 < k * LinearMap.det (fderiv ℝ (b ∘ f ∘ a.symm) (a y)).toLinearMap at hp
  rw [← matrix_plane, matrix_comp (f := f ∘ a.symm) hb (hf.comp _ ha), matrix_comp hf ha,
    LinearMap.det_comp, LinearMap.det_comp, mul_left_comm k, ← mul_assoc k] at hp
  have h := pos_of_mul_pos_right hp db
  have ht := pos_of_mul_pos_left h da
  rw [hey] at ht
  exact ht

theorem sign_open_of_oriented (hS : OrientedCharts S) (hT : OrientedCharts T)
    (f : SurfaceEquiv S T) (k : ℝ) :
    IsOpen {y | 0 < k * LinearMap.det (surfaceDifferential f y)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let a := chartAt ℂ x
  let b := chartAt ℂ (f x)
  let h : ℂ → ℂ := b ∘ f ∘ a.symm
  have hc : ContDiffAt ℝ ∞ h (a x) := by
    have he := (contMDiffAt_iff.mp (f.contMDiff x)).2
    rw [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at he
    exact he
  have hp : 0 < k * (fderiv ℝ h (a x)).det := by
    change 0 < k * LinearMap.det (matrix f x) at hx
    rw [matrix_chart (f.mdifferentiable (by simp) x)] at hx
    exact hx
  have ha := a.continuousAt (mem_chart_source ℂ x)
  have hg : ContinuousAt (fun y => k * (fderiv ℝ h (a y)).det) x :=
    continuousAt_const.mul (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hc.continuousAt_fderiv (by simp)).comp ha))
  filter_upwards [a.open_source.mem_nhds (mem_chart_source ℂ x),
    f.continuous.continuousAt.preimage_mem_nhds (b.open_source.mem_nhds (mem_chart_source ℂ _)),
    continuousAt_const.eventually_lt hg hp] with y hy hz hs
  exact sign_in_oriented_chart hS hT f k x y hy hz hs

end

variable [IsManifold J ∞ S] [IsManifold K ∞ S] [IsManifold J ∞ T] [IsManifold K ∞ T]

theorem sign_in_chart (f : SurfaceEquiv S T) (k : ℝ) (x y : S)
    (hy : y ∈ (chartAt ℂ x).source) (hz : f y ∈ (chartAt ℂ (f x)).source)
    (hp : 0 < k * (fderiv ℝ (chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm) (chartAt ℂ x y)).det) :
    0 < k * LinearMap.det (surfaceDifferential f y) :=
  sign_in_oriented_chart (oriented_of_complex S) (oriented_of_complex T) f k x y hy hz hp

theorem sign_open (f : SurfaceEquiv S T) (k : ℝ) :
    IsOpen {y | 0 < k * LinearMap.det (surfaceDifferential f y)} :=
  sign_open_of_oriented (oriented_of_complex S) (oriented_of_complex T) f k

end SurfaceSign

theorem surface_det_ne_zero (f : SurfaceEquiv S T) (x : S) :
    LinearMap.det (surfaceDifferential f x) ≠ 0 := by
  have h := surfaceDifferential_trans f f.symm x
  rw [Diffeomorph.self_trans_symm, surfaceDifferential_refl] at h
  have hi := congrArg (fun A : ℂ →ₗ[ℝ] ℂ => LinearMap.det A) h
  rw [LinearMap.det_id, LinearMap.det_comp] at hi
  intro hz
  rw [hz, mul_zero] at hi
  exact one_ne_zero hi

section
variable [IsManifold J ∞ S] [IsManifold J ∞ T]

theorem OrientedCharts.dichotomy [ConnectedSpace S] (hS : OrientedCharts S) (hT : OrientedCharts T)
    (f : SurfaceEquiv S T) :
    Positive f ∨ ∀ x, LinearMap.det (surfaceDifferential f x) < 0 := by
  let V := {x | 0 < LinearMap.det (surfaceDifferential f x)}
  have ho : IsOpen V := by simpa [V] using SurfaceSign.sign_open_of_oriented hS hT f 1
  have hc : IsClosed V := by
    apply isOpen_compl_iff.mp
    have he : Vᶜ = {x | 0 < (-1 : ℝ) * LinearMap.det (surfaceDifferential f x)} := by
      ext x
      simp only [V, Set.mem_compl_iff, Set.mem_ofPred, not_lt, neg_one_mul, neg_pos]
      exact ⟨fun h => lt_of_le_of_ne h (surface_det_ne_zero f x), le_of_lt⟩
    rw [he]
    exact SurfaceSign.sign_open_of_oriented hS hT f (-1)
  rcases isClopen_iff.mp ⟨hc, ho⟩ with he | he
  · right
    intro x
    refine lt_of_le_of_ne (le_of_not_gt ?_) (surface_det_ne_zero f x)
    intro hp
    exact Set.notMem_empty x (he ▸ (show x ∈ V from hp))
  · left
    intro x
    exact (show x ∈ V from he.symm ▸ Set.mem_univ x)

end

variable [IsManifold J ∞ S] [IsManifold K ∞ S] [IsManifold J ∞ T] [IsManifold K ∞ T]

theorem surface_orientation_dichotomy [ConnectedSpace S] (f : SurfaceEquiv S T) :
    Positive f ∨ ∀ x, LinearMap.det (surfaceDifferential f x) < 0 :=
  (SurfaceSign.oriented_of_complex S).dichotomy (SurfaceSign.oriented_of_complex T) f

/-- Smooth classification without an orientation choice suffices as soon
as the reference surface admits a reflection, detected at just one point. -/
theorem hasMarkings_of_unoriented {g : ℕ} (R : Reference g)
    (classify : ∀ X : RiemannSurface g, Nonempty (SurfaceEquiv R.carrier X.ref.carrier))
    (reflection : ∃ (r : SurfaceDiff R.carrier) (x : R.carrier),
      LinearMap.det (surfaceDifferential r x) < 0) : HasMarkings R := by
  obtain ⟨r, x, hr⟩ := reflection
  have hn := (surface_orientation_dichotomy r).resolve_left (fun h => (h x).not_gt hr)
  intro X
  obtain ⟨f⟩ := classify X
  rcases surface_orientation_dichotomy f with hp | hf
  · exact ⟨f, hp⟩
  · refine ⟨r.trans f, fun y => ?_⟩
    rw [surfaceDifferential_trans, LinearMap.det_comp]
    exact mul_pos_of_neg_of_neg (hf _) (hn _)

section Genus

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

/-- A homeomorphism acts on based loops, with inverse given by its inverse
on loops after adjusting the endpoints. -/
def fundamentalGroupEquiv (e : A ≃ₜ B) (x : A) :
    FundamentalGroup A x ≃* FundamentalGroup B (e x) := by
  let u : C(A, B) := ⟨e, e.continuous⟩
  let v : C(B, A) := ⟨e.symm, e.symm.continuous⟩
  have h : x = v (u x) := (e.symm_apply_apply x).symm
  refine
    { toFun := FundamentalGroup.map u x
      invFun := fun p => FundamentalGroup.fromPath ((p.toPath.map v).cast h h)
      map_mul' := map_mul _
      left_inv := ?_
      right_inv := ?_ }
  · intro p
    apply CategoryTheory.End.ext
    change ((p.toPath.map u).map v).cast h h = p.toPath
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective p.toPath
    rw [← hγ, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    exact e.symm_apply_apply (γ t)
  · intro p
    apply CategoryTheory.End.ext
    change ((p.toPath.map v).cast h h).map u = p.toPath
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective p.toPath
    rw [← hγ, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
      ← Path.Homotopic.Quotient.mk_map]
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    exact e.apply_symm_apply (γ t)

/-- The integral genus criterion used by `Reference`, for a space with no
specified complex structure. In particular it detects torsion. -/
def HasGenus (S : Type) [TopologicalSpace S] (g : ℕ) : Prop :=
  ∃ x : S, Nonempty
    (Additive (Group.Abelianization (FundamentalGroup S x)) ≃+ (Fin (2 * g) → ℤ))

theorem Reference.hasGenus {g : ℕ} (R : Reference g) : HasGenus R.carrier g := R.genus

section
variable [ConnectedSpace B] [ChartedSpace ℂ B]

/-- The abelianization description transports to any basepoint
on any homeomorphic space, without a manifold structure on that space. -/
theorem HasGenus.abelianization_of_homeomorph {g : ℕ} (h : HasGenus B g)
    (e : A ≃ₜ B) (x : A) : Nonempty
    (Additive (Group.Abelianization (FundamentalGroup A x)) ≃+ (Fin (2 * g) → ℤ)) := by
  obtain ⟨y, ⟨v⟩⟩ := h
  let : LocallyPathConnectedSpace B := ChartedSpace.locallyPathConnectedSpace ℂ _
  let : PathConnectedSpace B := PathConnectedSpace.of_locallyPathConnectedSpace
  let w := (fundamentalGroupEquiv e x).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (e x) y)
  exact ⟨(MulEquiv.toAdditive w.abelianizationCongr).trans v⟩

/-- Identify a purely topological model by the free rank of its abelianization. -/
theorem HasGenus.genus_eq_of_rank {g k : ℕ} (h : HasGenus B g) (e : A ≃ₜ B)
    (rank : HasGenus A k) :
    k = g := by
  obtain ⟨x, ⟨u⟩⟩ := rank
  obtain ⟨v⟩ := h.abelianization_of_homeomorph e x
  have ht : 2 * k = 2 * g := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using
      (u.symm.trans v).toIntLinearEquiv.finrank_eq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ht

/-- A witness of two-torsion in a model's abelianization excludes that model.
This is the obstruction needed for the nonorientable branch of classification. -/
theorem HasGenus.not_homeomorphic_of_two_torsion {g : ℕ} (h : HasGenus B g)
    (torsion : ∃ (x : A) (z : Additive (Group.Abelianization (FundamentalGroup A x))),
      z ≠ 0 ∧ z + z = 0) : ¬ Nonempty (A ≃ₜ B) := by
  obtain ⟨x, z, hz, he⟩ := torsion
  rintro ⟨e⟩
  obtain ⟨u⟩ := h.abelianization_of_homeomorph e x
  apply hz
  apply u.injective
  rw [map_zero]
  have hu : u z + u z = 0 := by rw [← map_add, he, map_zero]
  funext i
  have hi := congrFun hu i
  change u z i + u z i = 0 at hi
  change u z i = 0
  omega

end

/-- The reference's abelianization description transports to any basepoint
on any homeomorphic space, without a manifold structure on that space. -/
theorem Reference.abelianization_of_homeomorph {g : ℕ} (R : Reference g)
    (e : A ≃ₜ R.carrier) (x : A) : Nonempty
    (Additive (Group.Abelianization (FundamentalGroup A x)) ≃+ (Fin (2 * g) → ℤ)) :=
  R.hasGenus.abelianization_of_homeomorph e x

/-- Identify a purely topological model by the free rank of its abelianization. -/
theorem Reference.genus_eq_of_rank {g k : ℕ} (R : Reference g) (e : A ≃ₜ R.carrier)
    (rank : ∃ x : A, Nonempty
      (Additive (Group.Abelianization (FundamentalGroup A x)) ≃+ (Fin (2 * k) → ℤ))) :
    k = g :=
  R.hasGenus.genus_eq_of_rank e rank

/-- The index used by `Reference` is forced by the topology. -/
theorem Reference.genus_eq_of_homeomorph {g k : ℕ} (R : Reference g) (Q : Reference k)
    (e : R.carrier ≃ₜ Q.carrier) : g = k :=
  Q.genus_eq_of_rank e R.genus

/-- A witness of two-torsion in a model's abelianization excludes that model.
This is the obstruction needed for the nonorientable branch of classification. -/
theorem Reference.not_homeomorphic_of_two_torsion {g : ℕ} (R : Reference g)
    (torsion : ∃ (x : A) (z : Additive (Group.Abelianization (FundamentalGroup A x))),
      z ≠ 0 ∧ z + z = 0) : ¬ Nonempty (A ≃ₜ R.carrier) :=
  R.hasGenus.not_homeomorphic_of_two_torsion torsion

/-- A classification theorem may return a standard model with an unknown
index. The abelianization calculation identifies the index uniquely. -/
theorem hasMarkings_of_models (model : ∀ k, Reference k) (g : ℕ)
    (classify : ∀ X : RiemannSurface g,
      ∃ k, Nonempty (SurfaceEquiv (model k).carrier X.ref.carrier))
    (reflection : ∃ (r : SurfaceDiff (model g).carrier) (x : (model g).carrier),
      LinearMap.det (surfaceDifferential r x) < 0) : HasMarkings (model g) := by
  apply hasMarkings_of_unoriented _ _ reflection
  intro X
  obtain ⟨k, ⟨f⟩⟩ := classify X
  have he := Reference.genus_eq_of_homeomorph (model k) X.ref f.toHomeomorph
  subst k
  exact ⟨f⟩

/-- Reduce oriented markings to an unindexed topological classification,
the abelianization calculations on its two families of models, smooth
uniqueness, and one reflection. Use the sphere as model zero. Neither
family of topological models needs smooth charts. -/
theorem hasMarkings_of_topological_models {g : ℕ} (R : Reference g)
    (orient nonorient : ℕ → Type)
    [∀ k, TopologicalSpace (orient k)] [∀ k, TopologicalSpace (nonorient k)]
    (rank : ∀ k, ∃ x : orient k, Nonempty
      (Additive (Group.Abelianization (FundamentalGroup (orient k) x)) ≃+ (Fin (2 * k) → ℤ)))
    (torsion : ∀ k, ∃ (x : nonorient k)
      (z : Additive (Group.Abelianization (FundamentalGroup (nonorient k) x))), z ≠ 0 ∧ z + z = 0)
    (classify : ∀ Q : Reference g, (∃ k, Nonempty (orient k ≃ₜ Q.carrier)) ∨
      (∃ k, Nonempty (nonorient k ≃ₜ Q.carrier)))
    (smooth : ∀ X : RiemannSurface g, Nonempty (R.carrier ≃ₜ X.ref.carrier) →
      Nonempty (SurfaceEquiv R.carrier X.ref.carrier))
    (reflection : ∃ (r : SurfaceDiff R.carrier) (x : R.carrier),
      LinearMap.det (surfaceDifferential r x) < 0) : HasMarkings R := by
  have toModel (Q : Reference g) : Nonempty (orient g ≃ₜ Q.carrier) := by
    rcases classify Q with ⟨k, ⟨f⟩⟩ | ⟨k, hf⟩
    · exact Q.genus_eq_of_rank f (rank k) ▸ (show Nonempty (orient k ≃ₜ Q.carrier) from ⟨f⟩)
    · exact (Q.not_homeomorphic_of_two_torsion (torsion k) hf).elim
  apply hasMarkings_of_unoriented _ _ reflection
  intro X
  obtain ⟨a⟩ := toModel R
  obtain ⟨b⟩ := toModel X.ref
  exact smooth X ⟨a.symm.trans b⟩

end Genus
end Teichmuller
end
