module

public import Teichmuller.ReferenceInterior
public import Teichmuller.ClassificationHandles
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Compact reference Riemann surfaces with reflection in every genus

On the closed handle polygons, regular local developments give holomorphic
transitions across each seam. At the common vertex use removability of a
single point. Conjugation respects the unfolded coordinates and yields
a smooth orientation-reversing diffeomorphism. The handle computation of
the abelianized fundamental group supplies the genus.
-/

@[expose] public noncomputable section
open Set Topology Complex Filter Metric
open scoped Manifold ContDiff ComplexConjugate Classical
namespace Teichmuller
namespace SurfaceModels.HandlePair

local notation "J" => 𝓘(ℝ, ℂ)

variable {p : ℕ} {e f : OpenPartialHomeomorph (Quot (HandlePair p)) ℂ}

/-- Conjugate both the parameter and the value of a chart. -/
def reflected (e : OpenPartialHomeomorph (Quot (HandlePair p)) ℂ) :=
  ((reflection p).toOpenPartialHomeomorph.trans e).trans
    conjCLE.toHomeomorph.toOpenPartialHomeomorph

theorem conjugate_involutive : Function.Involutive conjugate :=
  fun _ ↦ Subtype.ext (starRingEnd_self_apply _)

theorem conjugate_unfoldAt (x y z : Disc) :
    conj (unfoldAt (conjugate x) (conjugate y) (conjugate z)) = unfoldAt x y z := by
  simp only [unfoldAt, conjugate_involutive.injective.eq_iff]
  split <;> simp [conjugate]

theorem Regular.reflected (he : Regular e) : Regular (HandlePair.reflected e) := by
  intro x hx hn
  have hx' : glue p (conjugate x) ∈ e.source := hx.1.2
  have hn' : glue p (conjugate x) ≠ vertex p := by
    intro h
    apply hn
    exact (reflect_involutive p).injective (h.trans (reflect_vertex p).symm)
  obtain ⟨F, d, hd, hd', hF⟩ := he (conjugate x) hx' hn'
  refine ⟨conj ∘ F ∘ conj, conj d, hd.conj_conj, by simpa, ?_⟩
  intro y hy
  have hy' : glue p (conjugate x) = glue p (conjugate y) := congrArg (reflect p) hy
  have hc : Continuous conjugate :=
    Continuous.subtype_mk (continuous_conj.comp continuous_subtypeVal) _
  filter_upwards [hc.continuousAt.eventually (hF _ hy')] with z hz
  change conj (F (conj (conj (e (glue p (conjugate z)))))) = _
  rw [starRingEnd_self_apply, hz, conjugate_unfoldAt]

variable [NeZero p]

/-- Regular coordinate developments agree on an entire neighborhood when
based at the same representative, including both sides of a seam. -/
theorem differentiable_transition (he : Regular e) (hf : Regular f)
    {z : ℂ} (hz : z ∈ (e.symm.trans f).source) (hn : e.symm z ≠ vertex p) :
    DifferentiableAt ℂ (f ∘ e.symm) z := by
  obtain ⟨x, hx⟩ := (isQuotientMap_glue p).surjective (e.symm z)
  have he' : glue p x ∈ e.source := hx.symm ▸ e.map_target hz.1
  have hf' : glue p x ∈ f.source := hx.symm ▸ hz.2
  have hn' : glue p x ≠ vertex p := hx.trans_ne hn
  obtain ⟨F, d, hd, _, hF⟩ := he x he' hn'
  obtain ⟨G, a, ha, ha', hG⟩ := hf x hf' hn'
  have hfg : ∀ᶠ u in 𝓝 (e.symm z), F (e u) = G (f u) := by
    let := hausdorff p
    have hq := (isQuotientMap_glue p).continuous.isClosedMap
    have hh : ∀ y ∈ glue p ⁻¹' {e.symm z},
        ∀ᶠ w in 𝓝 y, F (e (glue p w)) = G (f (glue p w)) := by
      intro y hy
      have hxy : glue p x = glue p y := hx.trans (Eq.symm hy)
      filter_upwards [hF y hxy, hG y hxy] with w hw hw'
      exact hw.trans hw'.symm
    filter_upwards [hq.eventually_nhds_fiber _ hh] with u hu
    obtain ⟨y, rfl⟩ := (isQuotientMap_glue p).surjective u
    exact hu y rfl
  rw [hx, e.right_inv hz.1] at hd
  rw [hx] at ha
  have hcomp : G ∘ (f ∘ e.symm) =ᶠ[𝓝 z] F := by
    filter_upwards [(e.symm.continuousAt hz.1).eventually hfg, e.eventually_right_inverse hz.1]
      with w hw hw'
    exact hw.symm.trans (congrArg F hw')
  have hc : ContinuousAt (f ∘ e.symm) z := (e.symm.trans f).continuousAt hz
  exact (HasDerivAt.of_comp_left hc ha hd ha' hcomp).differentiableAt

/-- Holomorphic transitions, with the exceptional vertex filled by
continuity and the complex removable singularity theorem. -/
theorem transition (he : Regular e) (hf : Regular f) :
    ContDiffOn ℂ ∞ (f ∘ e.symm) (e.symm.trans f).source := by
  apply DifferentiableOn.contDiffOn _ (e.symm.trans f).open_source
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  by_cases h : e.symm z = vertex p
  · apply AnalyticAt.differentiableAt
    apply analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
      ((e.symm.trans f).continuousAt hz)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [(e.symm.trans f).open_source.mem_nhds hz] with w hw hw'
    exact differentiable_transition he hf hw
      (fun h' ↦ hw' (e.symm.injOn hw.1 hz.1 (h'.trans h.symm)))
  exact differentiable_transition he hf hz h

attribute [local instance] charts

theorem complexAtlas (p : ℕ) [NeZero p] : IsManifold 𝓘(ℂ, ℂ) ∞ (Quot (HandlePair p)) := by
  apply isManifold_of_contDiffOn
  exact fun _ _ he hf ↦ (transition he hf).mono fun _ hz ↦ hz.1

theorem realAtlas (p : ℕ) [NeZero p] : IsManifold J ∞ (Quot (HandlePair p)) := by
  apply isManifold_of_contDiffOn
  exact fun _ _ he hf ↦ ((transition he hf).restrict_scalars ℝ).mono fun _ hz ↦ hz.1

theorem contMDiff_reflect (p : ℕ) [NeZero p] : ContMDiff J J ∞ (reflect p) := by
  intro x
  apply contMDiffAt_iff.mpr
  refine ⟨(continuous_reflect p).continuousAt, ?_⟩
  let a := preferred x
  let b := preferred (reflect p x)
  have ha := (preferred_spec x).1
  have htr := transition (preferred_spec x).2 (preferred_spec (reflect p x)).2.reflected
  have hz : a x ∈ (a.symm.trans (reflected b)).source := by
    refine ⟨a.map_source ha, ?_⟩
    change a.symm (a x) ∈ (reflected b).source
    rw [a.left_inv ha]
    exact ⟨⟨trivial, (preferred_spec _).1⟩, trivial⟩
  have h := (htr.restrict_scalars ℝ).contDiffAt
    ((a.symm.trans (reflected b)).open_source.mem_nhds hz)
  have he : (conj : ℂ → ℂ) ∘ (reflected b ∘ a.symm) = b ∘ reflect p ∘ a.symm := by
    funext z
    exact starRingEnd_self_apply _
  change ContDiffWithinAt ℝ ∞ (b ∘ reflect p ∘ a.symm) (range J) (a x)
  rw [← he]
  exact (conjCLE.contDiff.contDiffAt.comp _ h).contDiffWithinAt

/-- Conjugation, now with smoothness across all seams and the vertex. -/
def mirror (p : ℕ) [NeZero p] : SurfaceDiff (Quot (HandlePair p)) where
  toEquiv := (reflection p).toEquiv
  contMDiff_toFun := contMDiff_reflect p
  contMDiff_invFun := contMDiff_reflect p

theorem mirror_det (p : ℕ) [NeZero p] :
    LinearMap.det (surfaceDifferential (mirror p) (glue p centre)) = -1 := by
  let x := glue p centre
  have hx : x ∈ inside p := mem_inside.mpr (by simp [centre])
  have hfix : reflect p x = x := congrArg (glue p)
    (show conjugate centre = centre from Subtype.ext (map_zero _))
  have he : chartAt ℂ x = interiorChart p := by
    change preferred x = _
    simp [preferred, hx]
  have h : chartAt ℂ (reflect p x) ∘ reflect p ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)] conj := by
    rw [hfix, he]
    filter_upwards [(interiorChart p).open_target.mem_nhds ((interiorChart p).map_source hx)]
      with z hz
    have h₁ : ‖z‖ < 1 := by simpa using (show z ∈ ball (0 : ℂ) 1 from hz)
    have h₂ : ‖(conjugate (asDisc z)).val‖ < 1 := by
      change ‖conj (asDisc z).val‖ < 1
      rwa [norm_conj, asDisc_val h₁]
    change interiorChart p (glue p (conjugate (asDisc z))) = conj z
    rw [interiorChart_apply p h₂]
    exact congrArg conj (asDisc_val h₁)
  have hf := (mirror p).mdifferentiable (by simp) x
  change LinearMap.det (surfaceDifferential (mirror p) x) = -1
  unfold surfaceDifferential
  rw [hf.mfderiv, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  change LinearMap.det (fderiv ℝ (chartAt ℂ (reflect p x) ∘ reflect p ∘ (chartAt ℂ x).symm)
    (chartAt ℂ x x)).toLinearMap = -1
  rw [h.fderiv_eq, show (conj : ℂ → ℂ) = ⇑conjCLE by rfl, conjCLE.hasFDerivAt.fderiv]
  exact det_conjLIE

/-- The reference polygon with its Riemann surface structure. -/
def reference (p : ℕ) [NeZero p] : Reference p where
  carrier := Quot (HandlePair p)
  hausdorff := hausdorff p
  connected := connected p
  charts := charts p
  complex := complexAtlas p
  smooth := realAtlas p
  genus := ⟨glue p centre, loopGroup p⟩

end SurfaceModels.HandlePair

/-- Use the Riemann sphere in genus zero and the handle polygon in positive genus. -/
def standardReference : (g : ℕ) → Reference g
  | 0 => RiemannSphere.reference
  | p + 1 => SurfaceModels.HandlePair.reference (p + 1)

/-- Conjugation in the disc or sphere model gives a reflection. -/
theorem standardReference_reflection (g : ℕ) :
    ∃ (r : SurfaceDiff (standardReference g).carrier) (x : (standardReference g).carrier),
      LinearMap.det (surfaceDifferential r x) = -1 := by
  cases g with
  | zero =>
    exact ⟨RiemannSphere.reflection, OnePoint.infty, RiemannSphere.det_reflection _⟩
  | succ p =>
    open SurfaceModels.HandlePair in
    exact ⟨mirror (p + 1), glue (p + 1) SurfaceModels.centre, mirror_det _⟩

/-- Reference surfaces in every genus with the explicit orientation-reversing
diffeomorphism required to correct unoriented smooth markings. -/
theorem reference_exists (g : ℕ) :
    ∃ R : Reference g, ∃ (r : SurfaceDiff R.carrier) (x : R.carrier),
      LinearMap.det (surfaceDifferential r x) < 0 := by
  obtain ⟨r, x, h⟩ := standardReference_reflection g
  exact ⟨standardReference g, r, x, h.trans_lt neg_one_lt_zero⟩

end Teichmuller
end
