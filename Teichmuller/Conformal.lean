module

public import Teichmuller.Metrics
public import Teichmuller.Orientation
public import Teichmuller.Pointed

/-!
# Conformal diffeomorphisms

The same scale factor must work for all tangent vectors at a given base point.
We work on total tangent bundles so that the chain rule handles dependent fibres.
-/

@[expose] public noncomputable section
open scoped Manifold ContDiff
namespace Teichmuller

local notation "J" => 𝓘(ℝ, ℂ)
variable {S T U : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold J ∞ S]
    [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold J ∞ T]
    [TopologicalSpace U] [ChartedSpace ℂ U] [IsManifold J ∞ U]

/-- Pulling the second metric back multiplies the first by a positive function. -/
def Scales (f : SurfaceEquiv S T) (p : SmoothMetric S) (q : SmoothMetric T) : Prop :=
  ∃ a : S → ℝ, (∀ x, 0 < a x) ∧
    ∀ v : TangentBundle J S, q.val (tangentMap J J f v) = a v.1 * p.val v

variable {f : SurfaceEquiv S T} {k : SurfaceEquiv T U}
    {p : SmoothMetric S} {q : SmoothMetric T} {r : SmoothMetric U}

theorem Scales.refl (p : SmoothMetric S) :
    Scales (Diffeomorph.refl J S ∞) p p := by
  refine ⟨fun _ => 1, fun _ => zero_lt_one, fun v => ?_⟩
  rw [Diffeomorph.coe_refl, tangentMap_id, one_mul]
  rfl

theorem Scales.trans (hf : Scales f p q) (hk : Scales k q r) :
    Scales (f.trans k) p r := by
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨b, hb, eb⟩ := hk
  refine ⟨fun x => b (f x) * a x, fun x => mul_pos (hb _) (ha x), fun v => ?_⟩
  rw [Diffeomorph.coe_trans, tangentMap_comp (k.mdifferentiable (by simp))
    (f.mdifferentiable (by simp)), Function.comp_apply, eb, ea, mul_assoc]
  rfl

theorem Scales.symm (hf : Scales f p q) : Scales f.symm q p := by
  obtain ⟨a, ha, ea⟩ := hf
  refine ⟨fun x => (a (f.symm x))⁻¹, fun _ => inv_pos.mpr (ha _), fun v => ?_⟩
  have aux := ea (tangentMap J J f.symm v)
  have inv : (f : S → T) ∘ (f.symm : T → S) = id := funext f.apply_symm_apply
  rw [← tangentMap_comp_at v (f.mdifferentiable (by simp) _) (f.symm.mdifferentiable (by simp) _),
      inv, tangentMap_id, id_eq] at aux
  rw [aux]
  exact (inv_mul_cancel_left₀ (ha (f.symm v.1)).ne' _).symm

/-- Smooth presentation of a conformal structure with ordered distinct points. -/
abbrev Presentation (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold J ∞ S] (n : ℕ) := SmoothMetric S × Configuration S n

/-- A direct conformal diffeomorphism matching all labels. -/
structure Matches {n : ℕ} (f : SurfaceEquiv S T) (x : Presentation S n)
    (y : Presentation T n) : Prop where
  positive : Positive f
  scales : Scales f x.1 y.1
  labels : ∀ i, f (x.2.val i) = y.2.val i

variable {n : ℕ} {x : Presentation S n} {y : Presentation T n} {z : Presentation U n}

theorem Matches.refl (x : Presentation S n) : Matches (Diffeomorph.refl J S ∞) x x :=
  ⟨Positive.refl _, Scales.refl _, fun _ => rfl⟩

theorem Matches.trans (hf : Matches f x y) (hk : Matches k y z) :
    Matches (f.trans k) x z :=
  ⟨hf.positive.trans hk.positive, hf.scales.trans hk.scales,
    fun i => (congrArg k (hf.labels i)).trans (hk.labels i)⟩

theorem Matches.symm (hf : Matches f x y) : Matches f.symm y x :=
  ⟨hf.positive.symm, hf.scales.symm, fun i => by rw [← hf.labels i, f.symm_apply_apply]⟩

end Teichmuller
end
