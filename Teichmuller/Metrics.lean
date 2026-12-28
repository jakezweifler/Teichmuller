module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Smooth metrics on a surface

Represent a Riemannian metric by its squared norm on the total tangent bundle.
The diagonal of a bilinear form determines its symmetric part by polarization.
We use the compact-open topology on the resulting real-valued functions.
-/

@[expose] public noncomputable section

open scoped Manifold ContDiff
namespace Teichmuller

local notation "J" => 𝓘(ℝ, ℂ)

variable (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold J ∞ S]

/-- Smooth, fibrewise quadratic, positive definite functions. -/
def metrics : Set C(TangentBundle J S, ℝ) :=
  {q | ContMDiff ((J).prod J) 𝓘(ℝ, ℝ) ∞ q ∧
    (∀ x : S, ∃ b : TangentSpace J x →ₗ[ℝ] TangentSpace J x →ₗ[ℝ] ℝ,
      ∀ v, q ⟨x, v⟩ = b v v) ∧
    ∀ (x : S) (v : TangentSpace J x), v ≠ 0 → 0 < q ⟨x, v⟩}

/-- Convex interpolation of squared norms stays positive on every nonzero tangent. -/
theorem convex_metrics : Convex ℝ (metrics S) := by
  intro p hp q hq a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · have scale (c : ℝ) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => c * x) :=
      (contDiff_const.mul contDiff_id).contMDiff
    exact ((scale a).comp hp.1).add ((scale b).comp hq.1)
  · intro x
    obtain ⟨P, hP⟩ := hp.2.1 x
    obtain ⟨Q, hQ⟩ := hq.2.1 x
    refine ⟨a • P + b • Q, fun v => ?_⟩
    change a * p ⟨x, v⟩ + b * q ⟨x, v⟩ = a * P v v + b * Q v v
    rw [hP, hQ]
  · intro x v hv
    change 0 < a * p ⟨x, v⟩ + b * q ⟨x, v⟩
    have h₁ := hp.2.2 x v hv
    have h₂ := hq.2.2 x v hv
    rcases ha.eq_or_lt with he | h
    · subst a
      rw [zero_add] at hab
      simpa only [hab, zero_mul, zero_add, one_mul] using h₂
    · exact add_pos_of_pos_of_nonneg (mul_pos h h₁) (mul_nonneg hb h₂.le)

abbrev SmoothMetric := ↥(metrics S)

theorem metrics_contractible (h : (metrics S).Nonempty) :
    ContractibleSpace (SmoothMetric S) :=
  (convex_metrics S).contractibleSpace h

theorem metrics_pathConnected (h : (metrics S).Nonempty) :
    PathConnectedSpace (SmoothMetric S) :=
  isPathConnected_iff_pathConnectedSpace.mp ((convex_metrics S).isPathConnected h)

end Teichmuller
end
