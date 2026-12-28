module

public import Teichmuller.Orientation
public import Mathlib.Analysis.Complex.Conformal

/-!
# The Cauchy–Riemann criterion in surface charts

The real and complex models on the plane use the same coordinate changes in
the given charts. Complex linearity of the real differential therefore gives
complex differentiability directly. For a diffeomorphism it suffices to test
the forward differential, since its inverse commutes with multiplication by
the imaginary unit as well.
-/

@[expose] public section
open scoped Manifold ContDiff

namespace Teichmuller

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

/-- The Cauchy–Riemann criterion at one point in chosen surface charts. -/
theorem holomorphicAt_of_CR (f : SurfaceEquiv S T) (x : S)
    (h : surfaceDifferential f x Complex.I = Complex.I * surfaceDifferential f x 1) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x := by
  have hr := (f.mdifferentiable (by simp) x).hasMFDerivAt
  refine (mdifferentiableAt_iff _ _).mpr ⟨hr.1, ?_⟩
  exact (hr.2.complexOfReal h).differentiableWithinAt

/-- A smooth map satisfying the Cauchy–Riemann equations is holomorphic. -/
theorem holomorphic_of_CR (f : SurfaceEquiv S T)
    (h : ∀ x z, surfaceDifferential f x (Complex.I * z) =
      Complex.I * surfaceDifferential f x z) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f := by
  intro x
  apply holomorphicAt_of_CR
  simpa only [mul_one] using h x 1

theorem surfaceDifferential_symm_apply (f : SurfaceEquiv S T) (x : S) (z : ℂ) :
    surfaceDifferential f.symm (f x) (surfaceDifferential f x z) = z := by
  rw [← LinearMap.comp_apply, ← surfaceDifferential_trans, Diffeomorph.self_trans_symm,
    surfaceDifferential_refl, LinearMap.id_apply]

/-- The inverse differential satisfies the same Cauchy–Riemann equations. -/
theorem CR_symm (f : SurfaceEquiv S T)
    (h : ∀ x z, surfaceDifferential f x (Complex.I * z) =
      Complex.I * surfaceDifferential f x z) (y : T) (z : ℂ) :
    surfaceDifferential f.symm y (Complex.I * z) =
      Complex.I * surfaceDifferential f.symm y z := by
  have h₁ := surfaceDifferential_symm_apply f.symm y z
  change surfaceDifferential f (f.symm y) (surfaceDifferential f.symm y z) = z at h₁
  have h₂ := surfaceDifferential_symm_apply f (f.symm y)
    (Complex.I * surfaceDifferential f.symm y z)
  rw [Diffeomorph.apply_symm_apply, h, h₁] at h₂
  exact h₂

/-- A real diffeomorphism satisfying the forward criterion is biholomorphic. -/
theorem biholomorphic_of_CR (f : SurfaceEquiv S T)
    (h : ∀ x z, surfaceDifferential f x (Complex.I * z) =
      Complex.I * surfaceDifferential f x z) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f ∧ MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f.symm :=
  ⟨holomorphic_of_CR f h, holomorphic_of_CR f.symm (CR_symm f h)⟩

end Teichmuller
end
