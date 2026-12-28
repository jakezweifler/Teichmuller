module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Homotopy.Basic

/-!
# Two conditions on changes of marking

Use an oriented atlas on the reference surface. In the chosen charts the real
Jacobian of a change of marking must have positive determinant at every point.
Separately, a change preserving the unpointed marking must be homotopic to
the identity. Both conditions are stable under composition and inversion.
-/

@[expose] public section
noncomputable section

open scoped Manifold ContDiff

namespace Teichmuller

/-- Smooth real diffeomorphisms between surfaces with charts in the complex plane. -/
abbrev SurfaceEquiv (S T : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace T] [ChartedSpace ℂ T] :=
  Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) S T ∞

/-- Smooth real self-diffeomorphisms of a surface with charts in the complex plane. -/
abbrev SurfaceDiff (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] :=
  SurfaceEquiv S S

variable {S T U : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [TopologicalSpace U] [ChartedSpace ℂ U]

/-- The real differential in the chosen charts at the source and target.
The tangent space identifications here are the ones used by `mfderiv`. -/
def surfaceDifferential (f : SurfaceEquiv S T) (x : S) : ℂ →ₗ[ℝ] ℂ :=
  ((tangentSpaceCastModel 𝓘(ℝ, ℂ) (f x)).toLinearEquiv.toLinearMap).comp
    ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x).toLinearMap.comp
      (tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm.toLinearEquiv.toLinearMap)

theorem surfaceDifferential_refl (x : S) :
    surfaceDifferential (Diffeomorph.refl 𝓘(ℝ, ℂ) S ∞) x = LinearMap.id := by
  unfold surfaceDifferential
  rw [Diffeomorph.coe_refl, mfderiv_id]
  rfl

theorem surfaceDifferential_trans (f : SurfaceEquiv S T) (g : SurfaceEquiv T U) (x : S) :
    surfaceDifferential (f.trans g) x =
      (surfaceDifferential g (f x)).comp (surfaceDifferential f x) := by
  have hf := f.mdifferentiable (by simp) x
  have hg := g.mdifferentiable (by simp) (f x)
  unfold surfaceDifferential
  rw [Diffeomorph.coe_trans, mfderiv_comp x hg hf]
  rfl

/-- Orientation preservation in the fixed oriented atlas. -/
def Positive (f : SurfaceEquiv S T) : Prop := ∀ x, 0 < LinearMap.det (surfaceDifferential f x)

theorem Positive.refl (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] :
    Positive (Diffeomorph.refl 𝓘(ℝ, ℂ) S ∞) := by
  intro x
  rw [surfaceDifferential_refl, LinearMap.det_id]
  exact zero_lt_one

theorem Positive.trans {f : SurfaceEquiv S T} {g : SurfaceEquiv T U} (hf : Positive f) (hg : Positive g) :
    Positive (f.trans g) := by
  intro x
  rw [surfaceDifferential_trans, LinearMap.det_comp]
  exact mul_pos (hg (f x)) (hf x)

theorem Positive.symm {f : SurfaceEquiv S T} (hf : Positive f) : Positive f.symm := by
  intro x
  have h : Positive (f.symm.trans f) := by
    rw [Diffeomorph.symm_trans_self]
    exact Positive.refl _
  specialize h x
  rw [surfaceDifferential_trans, LinearMap.det_comp] at h
  exact pos_of_mul_pos_right h (hf (f.symm x)).le

/-- The change of marking is homotopic to the identity on the unpointed surface. -/
def TrivialMarking (f : SurfaceDiff S) : Prop :=
  ContinuousMap.Homotopic (⟨f, f.continuous⟩ : C(S, S)) (ContinuousMap.id S)

theorem TrivialMarking.refl (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] :
    TrivialMarking (Diffeomorph.refl 𝓘(ℝ, ℂ) S ∞) :=
  ContinuousMap.Homotopic.refl (ContinuousMap.id S)

theorem TrivialMarking.trans {f g : SurfaceDiff S} (hf : TrivialMarking f)
    (hg : TrivialMarking g) : TrivialMarking (f.trans g) :=
  ContinuousMap.Homotopic.comp hg hf

theorem TrivialMarking.symm {f : SurfaceDiff S} (hf : TrivialMarking f) :
    TrivialMarking f.symm := by
  let g : C(S, S) := ⟨f.symm, f.symm.continuous⟩
  have h := (ContinuousMap.Homotopic.refl g).comp hf
  have hc : g.comp (⟨f, f.continuous⟩ : C(S, S)) = ContinuousMap.id S :=
    ContinuousMap.ext fun x => f.symm_apply_apply x
  rw [hc] at h
  exact h.symm

end Teichmuller
end
end
