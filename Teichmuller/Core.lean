module

public import Teichmuller.Paths
public import Teichmuller.AlgebraicPaths
public import Teichmuller.HermitianMetric
public import Teichmuller.Isothermal
public import Teichmuller.IsothermalPullback
public import Teichmuller.IntegratingFactor
public import Teichmuller.Separated
public import Teichmuller.ChartConvergence
public import Teichmuller.ChartFamily
public import Teichmuller.TopologicalModels
public import Teichmuller.ReferenceTorus
public import Teichmuller.Connectedness
public import Teichmuller.ForgetLabels
public import Teichmuller.Transfer
public import Teichmuller.RiemannCharts

/-!
# The metric and analytic models of Teichmüller space

The main result is `marked_pathConnected_and_surjective`. In each genus
`standardReference` works for every number of ordered points, including zero.
The equivalent statement for any supplied reference is
`Reference.marked_pathConnected_and_surjective`.

For the geometric inputs see `reference_exists`, `oriented_classification`,
`smooth_classification`, `planar` and `planeChartConvergence`. The local
family result for straight metric segments is `metricSegment_charts_converge`.

The conditional comparison statements include
`Reference.Tg_to_analytic_surjective`, `Algebraization.Tg_surjects` and
`Algebraization.connected_of_atlas`. The independent differential approach
starts at `DifferentialModel.ofRiemannSurfaces` and
`DifferentialModel.teich_pathConnectedSpace`.
-/
