module

public import Teichmuller.MetricQuotient

/-! # Path connectedness with ordered marks -/

@[expose] public section
open Set
namespace Teichmuller

/-- Pairwise inequalities are open conditions in a Hausdorff space. -/
theorem configuration_open (S : Type*) [TopologicalSpace S] [T2Space S] (n : ℕ) :
    IsOpen {x : Fin n → S | Function.Injective x} := by
  let P := {ij : Fin n × Fin n // ij.1 ≠ ij.2}
  have he : {x : Fin n → S | Function.Injective x} =
      ⋂ i : P, {x : Fin n → S | x i.val.1 ≠ x i.val.2} := by
    ext x
    rw [mem_iInter]
    constructor
    · exact fun h i => (show Function.Injective x from h).ne i.property
    · intro h i j hij
      by_contra hne
      exact (h ⟨(i, j), hne⟩) hij
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun (continuous_apply i.val.1) (continuous_apply i.val.2)

theorem configuration_pathConnected (S : Type*) [TopologicalSpace S] [T2Space S]
    [ChartedSpace ℂ S] [ConnectedSpace S] (n : ℕ) :
    PathConnectedSpace (Configuration S n) := by
  let : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  exact isPathConnected_iff_pathConnectedSpace.mp
    ((configuration_open S n).isConnected_iff_isPathConnected.mp
      (isConnected_iff_connectedSpace.mpr (configuration_connected S n)))

namespace Reference
variable {g : ℕ} (R : Reference g) (n : ℕ)

theorem data_pathConnected : PathConnectedSpace (R.Data n) := by
  let := compact_metrics_pathConnected R.carrier
  let := configuration_pathConnected R.carrier n
  infer_instance

theorem marked_pathConnected : PathConnectedSpace (R.Marked n) := by
  let := R.data_pathConnected n
  exact (R.mark_surjective n).pathConnectedSpace (R.mark_continuous n)

theorem Mgn_pathConnected : PathConnectedSpace (R.ConformalModuli n) := by
  let := R.marked_pathConnected n
  exact (R.forget_surjective n).pathConnectedSpace (R.forget_continuous n)

end Reference
end Teichmuller
end
