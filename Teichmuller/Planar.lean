module

public import Teichmuller.Isothermal
import TauCeti.Analysis.Complex.Beltrami.Isothermal

/-!
# Integrating smooth metrics on surfaces

The smooth planar existence theorem is applied before passing from scalar
Beltrami solutions to the atlas of the metric. No choice of orientation for
the input planar field is needed.
-/

@[expose] public noncomputable section
namespace Teichmuller

/-- Smooth local integrability in real dimension two. -/
theorem planar : PlaneIntegrability := by
  intro J U c hJ hU hc hsq
  exact TauCeti.Beltrami.exists_centered_smooth_isothermal_chart hJ hU hc hsq

theorem planeSolve : PlaneSolve := plane_solve_of_integrability planar

namespace Reference
variable {g : ℕ} (R : Reference g)

/-- Every smooth metric has local oriented conformal coordinates. -/
theorem localIsothermal (q : SmoothMetric R.carrier) : LocalIsothermal q :=
  local_isothermal_of_planar R planar q

/-- A choice of isothermal coordinates around each point of the surface. -/
def chartForMetric (q : SmoothMetric R.carrier) (x : R.carrier) :
    OpenPartialHomeomorph R.carrier ℂ := isothermalChartAt R planar q x

theorem chartForMetric_spec (q : SmoothMetric R.carrier) (x : R.carrier) :
    x ∈ (R.chartForMetric q x).source ∧ IsothermalChart q (R.chartForMetric q x) :=
  isothermalChartAt_spec R planar q x

/-- A metric integrates globally to a Riemann surface with the original genus. -/
theorem isothermal : Isothermal R := isothermal_of_planar R planar

end Reference
end Teichmuller
end
