module

public import Teichmuller.Markings
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Oriented similarities of the complex plane

A similarity sends the basis `1, I` to two orthogonal vectors of the same
length. A positive determinant selects the orientation in which the second
vector is `I` times the first. Equivalently the Wirtinger anti-linear part
vanishes. This gives the chartwise Cauchy–Riemann test for a conformal
orientation-preserving change of marking.
-/

@[expose] public noncomputable section

namespace Teichmuller

open Complex

/-- The signed area formula in the real basis `1, I`. -/
theorem det_eq_jacobian (L : ℂ →ₗ[ℝ] ℂ) :
    LinearMap.det L = Wirtinger.jacobian (LinearMap.toContinuousLinearMap L) := by
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Wirtinger.jacobian, mul_comm]

private theorem oriented_orthogonal_pair (x y : ℂ) (a : ℝ) (ha : 0 < a)
    (h : 0 < x.re * y.im - x.im * y.re) (hx : normSq x = a)
    (hy : normSq y = a) (hp : normSq (x + y) = a * normSq (1 + I)) :
    x + I * y = 0 := by
  simp only [normSq_apply, add_re, add_im, one_re, one_im, I_re, I_im] at hx hy hp
  have orth : x.re * y.re + x.im * y.im = 0 := by
    linear_combination (hp - hx - hy) / 2
  have hd : x.re * y.im - x.im * y.re = a := by
    apply (sq_eq_sq₀ h.le ha.le).mp
    calc
      _ = (x.re * x.re + x.im * x.im) * (y.re * y.re + y.im * y.im) -
            (x.re * y.re + x.im * y.im) ^ 2 := by ring
      _ = a ^ 2 := by rw [hx, hy, orth]; ring
  apply normSq_eq_zero.mp
  simp only [normSq_apply, add_re, add_im, I_mul_re, I_mul_im]
  linear_combination hx + hy - 2 * hd

/-- An orientation-preserving similarity has zero anti-linear part. -/
theorem dbar_eq_zero_of_similarity (L : ℂ →ₗ[ℝ] ℂ) (h : 0 < LinearMap.det L)
    (hs : ∃ a : ℝ, 0 < a ∧ ∀ z : ℂ, ‖L z‖^2 = a * ‖z‖^2) :
    Wirtinger.dbar (LinearMap.toContinuousLinearMap L) = 0 := by
  obtain ⟨a, ha, hn⟩ := hs
  have he : ∀ z : ℂ, normSq (L z) = a * normSq z := by
    intro z
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq, hn]
  rw [det_eq_jacobian] at h
  have hp := he (1 + I)
  rw [map_add L] at hp
  have hz := oriented_orthogonal_pair (L 1) (L I) a ha h
    (by simpa only [normSq_one, mul_one] using he 1)
    (by simpa only [normSq_I, mul_one] using he I) hp
  change (L 1 + I * L I) / 2 = 0
  rw [hz, zero_div]

/-- The Cauchy–Riemann equation for an oriented similarity of a tangent plane. -/
theorem complex_linear_of_similarity (L : ℂ →ₗ[ℝ] ℂ) (h : 0 < LinearMap.det L)
    (hs : ∃ a : ℝ, 0 < a ∧ ∀ z : ℂ, ‖L z‖^2 = a * ‖z‖^2) :
    ∀ z : ℂ, L (I * z) = I * L z := by
  have hm : ∀ z : ℂ, L z = Wirtinger.dz (LinearMap.toContinuousLinearMap L) * z := by
    intro z
    simpa only [dbar_eq_zero_of_similarity L h hs, zero_mul, add_zero, LinearMap.coe_toContinuousLinearMap']
      using Wirtinger.decompose (LinearMap.toContinuousLinearMap L) z
  intro z
  rw [hm, hm z, mul_left_comm]

end Teichmuller

end
