module

public import Teichmuller.MetricEquation
public import Teichmuller.LocalChart
public import Teichmuller.IsothermalAtlas

/-!
# Isothermal coordinates for a smooth metric

The only external analysis theorem is smooth integrability of a field of
complex structures on an open subset of the plane. The reduction takes care
of the choice of orientation, the three metric coefficients, the passage back
to a surface, and the construction of a complex atlas.
-/

@[expose] public noncomputable section
namespace Teichmuller
variable {g : ℕ} (R : Reference g)

/-- Local coordinates as open partial homeomorphisms, with smooth inverses. -/
theorem local_isothermal_of_planar (solve : PlaneIntegrability) (q : SmoothMetric R.carrier) :
    LocalIsothermal q :=
  LocalSolutions.localIsothermal (PlaneSolve.localSolutions (plane_solve_of_integrability solve) q)

/-- Construct a complex curve of genus g and an oriented conformal diffeomorphism. -/
theorem isothermal_of_planar (solve : PlaneIntegrability) : Isothermal R :=
  isothermal_of_local R (local_isothermal_of_planar R solve)

/-- The construction also yields a concrete chart at any requested point. -/
def isothermalChartAt (solve : PlaneIntegrability) (q : SmoothMetric R.carrier)
    (x : R.carrier) : OpenPartialHomeomorph R.carrier ℂ :=
  (local_isothermal_of_planar R solve q x).choose

theorem isothermalChartAt_spec (solve : PlaneIntegrability) (q : SmoothMetric R.carrier)
    (x : R.carrier) :
    x ∈ (isothermalChartAt R solve q x).source ∧ IsothermalChart q (isothermalChartAt R solve q x) :=
  (local_isothermal_of_planar R solve q x).choose_spec

end Teichmuller
end
