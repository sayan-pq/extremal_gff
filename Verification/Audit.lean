module

import all ZeroAverageGFF
import all ZeroAverageGFF.Boundary
import all ZeroAverageGFF.BoundaryGeometry
import all ZeroAverageGFF.BoundaryPairs
import all ZeroAverageGFF.BoundaryVarianceRate
import all ZeroAverageGFF.BoxExit
import all ZeroAverageGFF.BoxProjection
import all ZeroAverageGFF.Comparison
import all ZeroAverageGFF.ConditionalTail
import all ZeroAverageGFF.CountMeasurable
import all ZeroAverageGFF.CountMoments
import all ZeroAverageGFF.Coupling
import all ZeroAverageGFF.CouplingEstimate
import all ZeroAverageGFF.DiagonalComparison
import all ZeroAverageGFF.DiagonalRate
import all ZeroAverageGFF.Estimates
import all ZeroAverageGFF.ExitBoundary
import all ZeroAverageGFF.ExitDecay
import all ZeroAverageGFF.ExitWeights
import all ZeroAverageGFF.FiniteExit
import all ZeroAverageGFF.FiniteGaussian
import all ZeroAverageGFF.FinitePoissonProcess
import all ZeroAverageGFF.GaussianExtension
import all ZeroAverageGFF.GaussianTail
import all ZeroAverageGFF.GreenEquation
import all ZeroAverageGFF.GreenEstimates
import all ZeroAverageGFF.GridDensity
import all ZeroAverageGFF.HeatEvolution
import all ZeroAverageGFF.HeatPositive
import all ZeroAverageGFF.HeatSemigroup
import all ZeroAverageGFF.HeightCutoff
import all ZeroAverageGFF.LaplaceWeak
import all ZeroAverageGFF.LatticeConditional
import all ZeroAverageGFF.LatticeCovariance
import all ZeroAverageGFF.LatticeDecay
import all ZeroAverageGFF.LatticeExit
import all ZeroAverageGFF.LatticeFourier
import all ZeroAverageGFF.LatticeGreenExpansion
import all ZeroAverageGFF.LatticeVoid
import all ZeroAverageGFF.LazyLattice
import all ZeroAverageGFF.Main
import all ZeroAverageGFF.Maxima
import all ZeroAverageGFF.MeshIntegration
import all ZeroAverageGFF.MidpointEstimate
import all ZeroAverageGFF.MillsRatio
import all ZeroAverageGFF.Model
import all ZeroAverageGFF.Normalization
import all ZeroAverageGFF.PaperReduction
import all ZeroAverageGFF.PartitionLaplace
import all ZeroAverageGFF.PointMeasures
import all ZeroAverageGFF.PointProcessOccupancy
import all ZeroAverageGFF.PoissonCountLimit
import all ZeroAverageGFF.PoissonCounts
import all ZeroAverageGFF.PoissonSlabLaplace
import all ZeroAverageGFF.PoissonSlabs
import all ZeroAverageGFF.ProjectPoisson
import all ZeroAverageGFF.Projection
import all ZeroAverageGFF.RectangleMesh
import all ZeroAverageGFF.Reductions
import all ZeroAverageGFF.Slutsky
import all ZeroAverageGFF.SpatialMarkov
import all ZeroAverageGFF.SteinChenBounds
import all ZeroAverageGFF.SteinChenVoid
import all ZeroAverageGFF.TestDensity
import all ZeroAverageGFF.TestEstimate
import all ZeroAverageGFF.TorusCovariance
import all ZeroAverageGFF.TorusDecay
import all ZeroAverageGFF.TorusExitTime
import all ZeroAverageGFF.TorusLiftBounds
import all ZeroAverageGFF.TorusPeriodization
import all ZeroAverageGFF.TorusPoissonExit
import all ZeroAverageGFF.TorusShortTime
import all ZeroAverageGFF.TorusSpectral
import all ZeroAverageGFF.Transience
import all ZeroAverageGFF.TransitionQuadratic
import all ZeroAverageGFF.VagueApproximation
import all ZeroAverageGFF.VagueExt
import all ZeroAverageGFF.VagueMetric
import all ZeroAverageGFF.VagueSeries
import all ZeroAverageGFF.Void
import Lean.Util.Sorry

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if (`ZeroAverageGFF).isPrefixOf (env.header.moduleNames[idx.toNat]!) then
        checked := checked + 1
        if let .axiomInfo entry := info then
          unless entry.isUnsafe do
            throwError "Unexpected axiom: {name}"
        if info.type.hasSorry || (info.value? (allowOpaque := true)).any Expr.hasSorry then
          throwError "Proof placeholder in {name}"
  if checked == 0 then
    throwError "No project declarations audited"
  logInfo m!"Audited {checked} project declarations for axioms and proof placeholders"
