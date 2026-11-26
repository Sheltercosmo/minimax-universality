# Proof index

The general project develops the fluctuations of support and value on the same random payoff matrix. The second project supplies the Bernoulli singularity theorem needed for the sharp fair-sign tie rate and uses it to study a transcendental four-point family. The table gives starting points for following either argument. [Repository overview](../README.md) · [Mathematical argument](equilibrium-fluctuations-and-ties.md) · [Reproduction guide](reproducing-the-proofs.md)

| Mathematical question | Start here |
| --- | --- |
| What do the fluctuations, moment constants and uniqueness bounds say for the original game? | [Joint limit](../proofs/matrix-games/Extensions/FluctuationsAboutTheSymmetryCenter.lean) · [Unified theorem](../proofs/matrix-games/Extensions/RandomGameUniversality.lean) |
| How does one recover a fixed-size game from random board sizes? | [Poissonized and fixed-size scores](../proofs/matrix-games/MatrixGames/FixedBoardScoreCLT.lean) |
| How can the proof test a fresh row independently of strategy selection? | [Candidate strategies after deleting one row](../proofs/matrix-games/MatrixGames/RowDeletedCandidatePools.lean) |
| Why does an exact game tie reflect singularity of random submatrices? | [Finite rank identity](../proofs/matrix-games/MatrixGames/RectangularTieRankFormula.lean) · [Sharp rate equivalence](../proofs/matrix-games/Extensions/TieAndSingularityRateEquivalence.lean) |
| Where are the numerical tie rates proved? | [Fair signs](../proofs/bernoulli-tie-rates/RademacherTieRate.lean) · [Transcendental four-point law](../proofs/bernoulli-tie-rates/FourPointTieAndSingularityRates.lean) |
| Which steps can transfer to other optimization problems? | [Transform cancellation, convexity and deleted constraints](../proofs/matrix-games/Extensions/RandomConstraintLemmas.lean) |

## Source files by topic

Each link below opens one first-party Lean source file. The proof audits include the project's axiom check for the bundled Bernoulli singularity proof. The Git blob manifest identifies the upstream sources in that proof. The concordance gives the previous release path for each renamed file. [Upstream source hashes](../proofs/bernoulli-tie-rates/provenance/upstream-git-blobs.json) · [Filename concordance](file-name-concordance.tsv)

- [Main theorems and payoff laws](#main-theorems-and-payoff-laws)
- [Finite games and support geometry](#finite-games-and-support-geometry)
- [Poissonization and score inversion](#poissonization-and-score-inversion)
- [Strategy shape and Gaussian comparison](#strategy-shape-and-gaussian-comparison)
- [Projection and concentration estimates](#projection-and-concentration-estimates)
- [Atomic supports and exact optimal strategies](#atomic-supports-and-exact-optimal-strategies)
- [Ties and random matrix singularity](#ties-and-random-matrix-singularity)
- [Value moments and tail bounds](#value-moments-and-tail-bounds)
- [Rectangular games and varying payoff laws](#rectangular-games-and-varying-payoff-laws)
- [Atomic examples and sharp rates](#atomic-examples-and-sharp-rates)
- [Transfer principles and examples](#transfer-principles-and-examples)
- [Fair signs and four-point payoffs](#fair-signs-and-four-point-payoffs)
- [Imports and proof audits](#imports-and-proof-audits)

## Main theorems and payoff laws

| Lean source | Subject |
| --- | --- |
| [AtomicValueCLT.lean](../proofs/matrix-games/MatrixGames/AtomicValueCLT.lean) | The value central limit theorem for arbitrary atomic mass |
| [CenteredMatrixGames.lean](../proofs/matrix-games/MatrixGames/CenteredMatrixGames.lean) | Translation of the game value and preservation of both optimal faces |
| [FiniteAndAsymptoticGameLaws.lean](../proofs/matrix-games/MatrixGames/FiniteAndAsymptoticGameLaws.lean) | Combining finite-game laws with conditional asymptotic conclusions |
| [FiniteGameLaws.lean](../proofs/matrix-games/MatrixGames/FiniteGameLaws.lean) | Joint finite-game laws and equivalent atomlessness criteria |
| [FluctuationConstants.lean](../proofs/matrix-games/MatrixGames/FluctuationConstants.lean) | The support variance and game-value standard deviation constants |
| [FluctuationsAboutTheSymmetryCenter.lean](../proofs/matrix-games/Extensions/FluctuationsAboutTheSymmetryCenter.lean) | Joint fluctuations and tie probabilities on the original, uncentered game |
| [GameFluctuations.lean](../proofs/matrix-games/MatrixGames/GameFluctuations.lean) | Joint fluctuations, variance constants and all fixed positive value moments |
| [GaussianValueMomentLimit.lean](../proofs/matrix-games/MatrixGames/GaussianValueMomentLimit.lean) | Moment convergence to the absolute moments of the limiting Gaussian value |
| [JointLimitFromStrategyShape.lean](../proofs/matrix-games/MatrixGames/JointLimitFromStrategyShape.lean) | Joint convergence of support size and value from optimal strategy shape |
| [JointOptimalSupportSelections.lean](../proofs/matrix-games/MatrixGames/JointOptimalSupportSelections.lean) | Joint fluctuations for two measurable selections of attained supports |
| [PayoffVarianceNormalization.lean](../proofs/matrix-games/MatrixGames/PayoffVarianceNormalization.lean) | Scaling exclusion and fluctuation results from unit variance |
| [RandomGameUniversality.lean](../proofs/matrix-games/Extensions/RandomGameUniversality.lean) | Joint fluctuation, exact uniqueness and atomic tie-rate theorems |
| [SubgaussianPayoffBounds.lean](../proofs/matrix-games/MatrixGames/SubgaussianPayoffBounds.lean) | Moment proxies for bounded and Gaussian-smoothed payoff laws |
| [SymmetricMatrixGameTheorem.lean](../proofs/matrix-games/MatrixGames/SymmetricMatrixGameTheorem.lean) | The main theorem for unperturbed symmetric finite-variance iid matrix games |
| [VarianceNormalizedGameLimits.lean](../proofs/matrix-games/MatrixGames/VarianceNormalizedGameLimits.lean) | Game fluctuation laws in units of the entry standard deviation |

## Finite games and support geometry

| Lean source | Subject |
| --- | --- |
| [AffineGameValue.lean](../proofs/matrix-games/MatrixGames/AffineGameValue.lean) | Affine equivariance, monotonicity and perturbation bounds for the game value |
| [AtomlessGeneralPosition.lean](../proofs/matrix-games/MatrixGames/AtomlessGeneralPosition.lean) | Almost-sure general position and saddle uniqueness for atomless payoffs |
| [CentralHyperplaneArrangements.lean](../proofs/matrix-games/MatrixGames/CentralHyperplaneArrangements.lean) | Strict sign patterns and nullity in central hyperplane arrangements |
| [CollisionGraph.lean](../proofs/matrix-games/MatrixGames/CollisionGraph.lean) | Probability of an injective graph under independent identically distributed draws |
| [ConvexBandCounting.lean](../proofs/matrix-games/MatrixGames/ConvexBandCounting.lean) | Equality between strict sign counts and counts of feasible bands |
| [ConvexHullBandLaw.lean](../proofs/matrix-games/MatrixGames/ConvexHullBandLaw.lean) | Sign-invariant band probabilities and the distance to a retained convex hull |
| [FiniteMatrixMinimax.lean](../proofs/matrix-games/MatrixGames/FiniteMatrixMinimax.lean) | Existence of a saddle in a finite real zero-sum game |
| [LeastEnergyStrategyLaw.lean](../proofs/matrix-games/MatrixGames/LeastEnergyStrategyLaw.lean) | Row deletion and the joint law of the value and least-energy strategy |
| [MeasurableBasisCandidate.lean](../proofs/matrix-games/MatrixGames/MeasurableBasisCandidate.lean) | Borel reconstruction of a candidate strategy from a square basis |
| [MeasurableSaddleSelectors.lean](../proofs/matrix-games/MatrixGames/MeasurableSaddleSelectors.lean) | Borel selection of saddle strategies for games with ties |
| [OptimalVertexBasis.lean](../proofs/matrix-games/MatrixGames/OptimalVertexBasis.lean) | Extraction of a square determining basis of binding payoff rows |
| [PositiveWeightsAndHullDistance.lean](../proofs/matrix-games/MatrixGames/PositiveWeightsAndHullDistance.lean) | Positive optimal weights and the conditional law of convex-hull distance |
| [ResidualMatrixNormBounds.lean](../proofs/matrix-games/MatrixGames/ResidualMatrixNormBounds.lean) | Symmetrization and norm bounds for the residual matrix |
| [SaddleUniquenessGeometry.lean](../proofs/matrix-games/MatrixGames/SaddleUniquenessGeometry.lean) | Saddle uniqueness and active constraints under affine general position |
| [StrictValueFeasibility.lean](../proofs/matrix-games/MatrixGames/StrictValueFeasibility.lean) | Strict game-value inequalities expressed by feasible signed vectors |
| [TightConstraintsOnOptimalFaces.lean](../proofs/matrix-games/MatrixGames/TightConstraintsOnOptimalFaces.lean) | Persistence of binding constraints under limits and passage to vertices |
| [WinningSupportLowerBound.lean](../proofs/matrix-games/MatrixGames/WinningSupportLowerBound.lean) | Exponential exclusion of winning strategies with small support |

## Poissonization and score inversion

| Lean source | Subject |
| --- | --- |
| [AtomicSmallSupportWitness.lean](../proofs/matrix-games/MatrixGames/AtomicSmallSupportWitness.lean) | A common small-support saddle on boards with atomic entries |
| [BinomialMaskWindow.lean](../proofs/matrix-games/MatrixGames/BinomialMaskWindow.lean) | Binomial counts for row and column masks of almost equal size |
| [BivariateLaplaceContinuity.lean](../proofs/matrix-games/MatrixGames/BivariateLaplaceContinuity.lean) | A bivariate continuity theorem for Laplace transforms |
| [CharacteristicFunctionsFromLaplace.lean](../proofs/matrix-games/MatrixGames/CharacteristicFunctionsFromLaplace.lean) | Convergence of characteristic functions from Laplace-polynomial estimates |
| [CriticalRectangleNormalization.lean](../proofs/matrix-games/MatrixGames/CriticalRectangleNormalization.lean) | Changing the reference side in a nearly square rectangular game |
| [FixedBoardLaplaceRecovery.lean](../proofs/matrix-games/MatrixGames/FixedBoardLaplaceRecovery.lean) | Recovering a fixed-board law from Laplace transforms of the mixture |
| [FixedBoardScoreCLT.lean](../proofs/matrix-games/MatrixGames/FixedBoardScoreCLT.lean) | Joint support and fresh-constraint score limits on a fixed square board |
| [FixedBoardSupportStrata.lean](../proofs/matrix-games/MatrixGames/FixedBoardSupportStrata.lean) | Recovery of the fixed-size board law by summing over support strata |
| [FreshActionScoreTails.lean](../proofs/matrix-games/MatrixGames/FreshActionScoreTails.lean) | Tail control for the difference of fresh-action scores |
| [GaussianPerturbationCoupling.lean](../proofs/matrix-games/MatrixGames/GaussianPerturbationCoupling.lean) | Coupling original and Gaussian-perturbed fresh-constraint scores |
| [LaplacePolynomialApproximation.lean](../proofs/matrix-games/MatrixGames/LaplacePolynomialApproximation.lean) | Approximation of complex phases by real Laplace polynomials |
| [MarkedOptimalSupport.lean](../proofs/matrix-games/MatrixGames/MarkedOptimalSupport.lean) | The marked support law on the original atomless board |
| [MarkedSupportExtensionLaw.lean](../proofs/matrix-games/MatrixGames/MarkedSupportExtensionLaw.lean) | Exact marked support law under independent row and column extensions |
| [MarkedSupportPoissonization.lean](../proofs/matrix-games/MatrixGames/MarkedSupportPoissonization.lean) | Poisson factorization of the marked support formula |
| [MixedLawScoreCLT.lean](../proofs/matrix-games/MatrixGames/MixedLawScoreCLT.lean) | Fixed-board score universality under positive diffuse mass |
| [PeriodicTestsForPlaneLaws.lean](../proofs/matrix-games/MatrixGames/PeriodicTestsForPlaneLaws.lean) | Convergence of periodic tests through trigonometric approximation |
| [PoissonConditioningLikelihood.lean](../proofs/matrix-games/MatrixGames/PoissonConditioningLikelihood.lean) | Local likelihoods for the two-dimensional Poisson conditioning problem |
| [PoissonizedCoreNormalization.lean](../proofs/matrix-games/MatrixGames/PoissonizedCoreNormalization.lean) | Normalization of the marked Poissonized core measure |
| [PoissonizedLaplaceAsymptotics.lean](../proofs/matrix-games/MatrixGames/PoissonizedLaplaceAsymptotics.lean) | Gaussian Laplace asymptotics for the mixed core law |
| [PoissonizedScoreEnsemble.lean](../proofs/matrix-games/MatrixGames/PoissonizedScoreEnsemble.lean) | The score law and two-parameter tilt of the Poissonized ensemble |
| [PoissonizedSupportStrata.lean](../proofs/matrix-games/MatrixGames/PoissonizedSupportStrata.lean) | Changes of measure on a marked support stratum |
| [PoissonLikelihoodUntilting.lean](../proofs/matrix-games/MatrixGames/PoissonLikelihoodUntilting.lean) | Recovery of fixed-size tests under a Poisson likelihood tilt |
| [SaddleSelectorStability.lean](../proofs/matrix-games/MatrixGames/SaddleSelectorStability.lean) | Continuity of a finite saddle selector and local support stability |
| [SupportDistributionEnvelope.lean](../proofs/matrix-games/MatrixGames/SupportDistributionEnvelope.lean) | Distribution bounds for optimal support sizes without strategy-shape input |
| [SupportSizeFromDeletionScores.lean](../proofs/matrix-games/MatrixGames/SupportSizeFromDeletionScores.lean) | Support concentration by bracketing the median of the deletion scores |
| [TriangularFixedBoardScoreCLT.lean](../proofs/matrix-games/MatrixGames/TriangularFixedBoardScoreCLT.lean) | Uniform fixed-board score limits for varying atomless laws |
| [TypicalValueTailsFromScores.lean](../proofs/matrix-games/MatrixGames/TypicalValueTailsFromScores.lean) | Typical-board tails from a lower slope of the fresh-action distribution |
| [ValueDistributionFromScores.lean](../proofs/matrix-games/MatrixGames/ValueDistributionFromScores.lean) | Inversion of fresh-action scores at deterministic value thresholds |
| [WeakConvergenceUnderTilting.lean](../proofs/matrix-games/MatrixGames/WeakConvergenceUnderTilting.lean) | Weak convergence after a change of measure by a likelihood coordinate |

## Strategy shape and Gaussian comparison

| Lean source | Subject |
| --- | --- |
| [AuxiliaryRowEnergy.lean](../proofs/matrix-games/MatrixGames/AuxiliaryRowEnergy.lean) | Uniform concentration of clipped positive energy over a direction net |
| [AuxiliaryRowEnergyLimit.lean](../proofs/matrix-games/MatrixGames/AuxiliaryRowEnergyLimit.lean) | Uniform clipped energy on a sublinear block of heavy coordinates |
| [AuxiliaryRowLaw.lean](../proofs/matrix-games/MatrixGames/AuxiliaryRowLaw.lean) | Symmetry and moment bounds for a heterogeneous auxiliary row |
| [ClippedMarginTransfer.lean](../proofs/matrix-games/MatrixGames/ClippedMarginTransfer.lean) | Transfer of a clipped dual margin to exclusion of near-solutions |
| [ConditionalGordonComparison.lean](../proofs/matrix-games/MatrixGames/ConditionalGordonComparison.lean) | Conditional Gaussian comparison after replacing only light entries |
| [EmpiricalHistogramCouplings.lean](../proofs/matrix-games/MatrixGames/EmpiricalHistogramCouplings.lean) | Constructing empirical couplings by matching finite histograms |
| [EmpiricalQuadraticTransport.lean](../proofs/matrix-games/MatrixGames/EmpiricalQuadraticTransport.lean) | Empirical quadratic transport under a second-moment assumption |
| [FiniteVarianceApproximation.lean](../proofs/matrix-games/MatrixGames/FiniteVarianceApproximation.lean) | Truncation, normalization and coupling for finite-variance payoff laws |
| [FiniteVarianceDirectionExclusion.lean](../proofs/matrix-games/MatrixGames/FiniteVarianceDirectionExclusion.lean) | Exclusion of distant feasible directions under finite variance |
| [FreshActionThresholds.lean](../proofs/matrix-games/MatrixGames/FreshActionThresholds.lean) | Fresh-action distribution estimates at deterministic value thresholds |
| [GaussianAuxiliaryDirections.lean](../proofs/matrix-games/MatrixGames/GaussianAuxiliaryDirections.lean) | Gaussian exposed directions and the effect of sublinear masks |
| [GaussianAuxiliaryGain.lean](../proofs/matrix-games/MatrixGames/GaussianAuxiliaryGain.lean) | Positive expected Gaussian auxiliary minimax gain on separated directions |
| [GaussianAuxiliaryMargin.lean](../proofs/matrix-games/MatrixGames/GaussianAuxiliaryMargin.lean) | A clipped dual witness and margin for the Gaussian auxiliary problem |
| [GaussianColumnConcentration.lean](../proofs/matrix-games/MatrixGames/GaussianColumnConcentration.lean) | Probability of the auxiliary Gaussian column event |
| [GaussianGameFluctuations.lean](../proofs/matrix-games/MatrixGames/GaussianGameFluctuations.lean) | Gaussian matrix-game fluctuations from an auxiliary minimax margin |
| [GaussianMinimaxExclusion.lean](../proofs/matrix-games/MatrixGames/GaussianMinimaxExclusion.lean) | From an expected minimax gain to uniform exclusion of distant directions |
| [GaussianRowConcentration.lean](../proofs/matrix-games/MatrixGames/GaussianRowConcentration.lean) | Probability of the auxiliary Gaussian row event |
| [GaussianSmoothingDensity.lean](../proofs/matrix-games/MatrixGames/GaussianSmoothingDensity.lean) | Strictly positive smooth densities from Gaussian convolution |
| [GordonComparison.lean](../proofs/matrix-games/MatrixGames/GordonComparison.lean) | Finite Gaussian minimax comparison by independent replication |
| [GordonGaussianInequality.lean](../proofs/matrix-games/MatrixGames/GordonGaussianInequality.lean) | Minimax comparison for finite Gaussian linear forms |
| [GordonMatrixProcesses.lean](../proofs/matrix-games/MatrixGames/GordonMatrixProcesses.lean) | Gaussian matrix and auxiliary processes for one-sided minimax comparison |
| [GordonMinimaxCurvature.lean](../proofs/matrix-games/MatrixGames/GordonMinimaxCurvature.lean) | Directional curvature of the smooth finite minimax |
| [GordonReplacementStep.lean](../proofs/matrix-games/MatrixGames/GordonReplacementStep.lean) | A single covariance comparison step with a Taylor remainder |
| [GordonScalarRemoval.lean](../proofs/matrix-games/MatrixGames/GordonScalarRemoval.lean) | Removing the auxiliary Gaussian scalar from the expectation comparison |
| [HalfNormalCosineTransform.lean](../proofs/matrix-games/MatrixGames/HalfNormalCosineTransform.lean) | Cosine transform of normalized Gaussian positive parts and empirical stability |
| [HalfNormalStrategyNorm.lean](../proofs/matrix-games/MatrixGames/HalfNormalStrategyNorm.lean) | Clipped payoff comparison and recovery of the strategy norm constant |
| [HeavyCoordinateAuxiliaryGain.lean](../proofs/matrix-games/MatrixGames/HeavyCoordinateAuxiliaryGain.lean) | Auxiliary minimax gain on a fixed heavy-coordinate mask |
| [HeavyCoordinateAuxiliaryLaw.lean](../proofs/matrix-games/MatrixGames/HeavyCoordinateAuxiliaryLaw.lean) | Representation of heavy coordinates in the auxiliary random matrix |
| [HybridDirectionExclusion.lean](../proofs/matrix-games/MatrixGames/HybridDirectionExclusion.lean) | Direction exclusion from heavy-coordinate gains and light-entry replacement |
| [IndependentGaussianReplication.lean](../proofs/matrix-games/MatrixGames/IndependentGaussianReplication.lean) | Combining independent finite Gaussian vectors |
| [LightEntryReplacement.lean](../proofs/matrix-games/MatrixGames/LightEntryReplacement.lean) | Lindeberg replacement for the light entries of an iid matrix |
| [MaskedGaussianColumnConcentration.lean](../proofs/matrix-games/MatrixGames/MaskedGaussianColumnConcentration.lean) | Probability bounds for a Gaussian column with omitted coordinates |
| [MaskedGaussianEmpiricalCoupling.lean](../proofs/matrix-games/MatrixGames/MaskedGaussianEmpiricalCoupling.lean) | Quadratic couplings for Gaussian directions after sublinear coordinate deletion |
| [MaskedMinimaxGain.lean](../proofs/matrix-games/MatrixGames/MaskedMinimaxGain.lean) | From minimax gains on coordinate masks to uniform exclusion |
| [ModerateThresholdSlopes.lean](../proofs/matrix-games/MatrixGames/ModerateThresholdSlopes.lean) | Fresh-action distribution slopes at moderate thresholds |
| [OptimalCoordinateBound.lean](../proofs/matrix-games/MatrixGames/OptimalCoordinateBound.lean) | Uniform coordinate bounds for every exact optimal strategy |
| [OptimalSimplexWeightShape.lean](../proofs/matrix-games/MatrixGames/OptimalSimplexWeightShape.lean) | Empirical weight shape of every exact optimal strategy in simplex units |
| [OptimalWeightTransport.lean](../proofs/matrix-games/MatrixGames/OptimalWeightTransport.lean) | Quadratic transport of empirical weights of exact optimal strategies |
| [QuantitativeShape.lean](../proofs/matrix-games/MatrixGames/QuantitativeShape.lean) | Weak convergence and fixed value moments from quantitative strategy shape |
| [RowOutlierConcentration.lean](../proofs/matrix-games/MatrixGames/RowOutlierConcentration.lean) | Exponential control of rows containing many large entries |
| [SmoothedValueTailsAndShape.lean](../proofs/matrix-games/MatrixGames/SmoothedValueTailsAndShape.lean) | Value tails and strategy shape on a smoothed triangular array |
| [SmoothFiniteMinimax.lean](../proofs/matrix-games/MatrixGames/SmoothFiniteMinimax.lean) | Log-sum-exp smoothing and single-entry replacement for finite minimax |
| [SubgaussianGameFluctuations.lean](../proofs/matrix-games/MatrixGames/SubgaussianGameFluctuations.lean) | Fluctuation laws for bounded-density and Gaussian-smoothed subgaussian payoffs |
| [SubgaussianMatrixNorms.lean](../proofs/matrix-games/MatrixGames/SubgaussianMatrixNorms.lean) | Spectral and Frobenius norm estimates for iid subgaussian boards |
| [SublinearGaussianMasks.lean](../proofs/matrix-games/MatrixGames/SublinearGaussianMasks.lean) | Uniform removal of sublinear masks from square-integrable samples |
| [SupportMaskLocalization.lean](../proofs/matrix-games/MatrixGames/SupportMaskLocalization.lean) | Localization of simplex supports from missing labels and surplus constraints |
| [TightConstraintsUnderSmoothing.lean](../proofs/matrix-games/MatrixGames/TightConstraintsUnderSmoothing.lean) | Transport of closed tight-constraint witnesses under Gaussian smoothing |
| [UniformAuxiliaryRowEnergy.lean](../proofs/matrix-games/MatrixGames/UniformAuxiliaryRowEnergy.lean) | From a finite net to every retained direction in the auxiliary problem |
| [UniquenessFromVertexProfiles.lean](../proofs/matrix-games/MatrixGames/UniquenessFromVertexProfiles.lean) | Exponential uniqueness from vertex profiles and deleted-row candidate pools |
| [ValueDistributionFromShape.lean](../proofs/matrix-games/MatrixGames/ValueDistributionFromShape.lean) | The Gaussian value distribution from the shape of both optimal strategies |
| [ValueWeakConvergenceFromShape.lean](../proofs/matrix-games/MatrixGames/ValueWeakConvergenceFromShape.lean) | Weak convergence from strategy shape and moment convergence under tail bounds |
| [WinningStrategyShape.lean](../proofs/matrix-games/MatrixGames/WinningStrategyShape.lean) | Winning strategy shape from exclusion of distant feasible directions |

## Projection and concentration estimates

| Lean source | Subject |
| --- | --- |
| [AuxiliaryEnergyThreshold.lean](../proofs/matrix-games/MatrixGames/AuxiliaryEnergyThreshold.lean) | An auxiliary energy threshold derived from a one-row mean bound |
| [BoundedAtomlessPerturbations.lean](../proofs/matrix-games/MatrixGames/BoundedAtomlessPerturbations.lean) | Uniform game and strategy estimates under bounded atomless perturbations |
| [BoundedDifferences.lean](../proofs/matrix-games/MatrixGames/BoundedDifferences.lean) | Concentration of independent-coordinate functions and clipped losses |
| [CentralProjectionDistribution.lean](../proofs/matrix-games/MatrixGames/CentralProjectionDistribution.lean) | Uniform central expansion of fresh-action distribution functions |
| [ColumnRegularizationProbability.lean](../proofs/matrix-games/MatrixGames/ColumnRegularizationProbability.lean) | Probability of simultaneous column regularization at finite variance |
| [ColumnSignRegularization.lean](../proofs/matrix-games/MatrixGames/ColumnSignRegularization.lean) | Operator bounds after column normalization and random sign changes |
| [CoupledClippedRowEnergy.lean](../proofs/matrix-games/MatrixGames/CoupledClippedRowEnergy.lean) | Stability of clipped auxiliary row energy under coupling |
| [CoupledFourierBands.lean](../proofs/matrix-games/MatrixGames/CoupledFourierBands.lean) | Common frequency windows under mean-square coupling |
| [CoupledProjectionLocalLimits.lean](../proofs/matrix-games/MatrixGames/CoupledProjectionLocalLimits.lean) | Uniform projection local limits for mean-square coupled entry laws |
| [DiagonallyScaledCovers.lean](../proofs/matrix-games/MatrixGames/DiagonallyScaledCovers.lean) | Internal Euclidean covers after coordinatewise dilation |
| [DilationProfiles.lean](../proofs/matrix-games/MatrixGames/DilationProfiles.lean) | Counting integer dilation profiles with bounded product |
| [DyadicShellExclusion.lean](../proofs/matrix-games/MatrixGames/DyadicShellExclusion.lean) | Uniform exclusion by summation over dyadic direction shells |
| [EuclideanDirectionNets.lean](../proofs/matrix-games/MatrixGames/EuclideanDirectionNets.lean) | Internal Euclidean nets for subsets of the unit ball |
| [FairLatticeAnticoncentration.lean](../proofs/matrix-games/MatrixGames/FairLatticeAnticoncentration.lean) | Fourier anticoncentration bounds for weighted fair signs |
| [FejerComparison.lean](../proofs/matrix-games/MatrixGames/FejerComparison.lean) | Comparison of Fejér averages by characteristic functions |
| [FejerSmoothing.lean](../proofs/matrix-games/MatrixGames/FejerSmoothing.lean) | Fejér smoothing and removal of interval endpoint errors |
| [FiniteRademacherContraction.lean](../proofs/matrix-games/MatrixGames/FiniteRademacherContraction.lean) | Rademacher contraction and symmetrization over finite function classes |
| [FourierBandScaling.lean](../proofs/matrix-games/MatrixGames/FourierBandScaling.lean) | Rescaling Fourier bounds to intervals of fixed width |
| [FourierIntervalLocalLimit.lean](../proofs/matrix-games/MatrixGames/FourierIntervalLocalLimit.lean) | An interval local limit via an integrable reference characteristic function |
| [FourierSmallBall.lean](../proofs/matrix-games/MatrixGames/FourierSmallBall.lean) | Fourier kernel bounds for interval and singleton probabilities |
| [HammingBallEntropy.lean](../proofs/matrix-games/MatrixGames/HammingBallEntropy.lean) | Entropy bounds for small Hamming balls of coordinate masks |
| [HeavyShellCover.lean](../proofs/matrix-games/MatrixGames/HeavyShellCover.lean) | Regularized small-ball covers on a fixed heavy-coordinate mask |
| [InfinitesimalStrategyCoordinates.lean](../proofs/matrix-games/MatrixGames/InfinitesimalStrategyCoordinates.lean) | Infinitesimal strategy coordinates from half-normal couplings |
| [InitialLatticeBand.lean](../proofs/matrix-games/MatrixGames/InitialLatticeBand.lean) | Initial nonresonance for normalized directions from a first-moment bound |
| [IntegratedFourierConvergence.lean](../proofs/matrix-games/MatrixGames/IntegratedFourierConvergence.lean) | Integrated Fourier convergence across expanding frequency windows |
| [LatticeRowTensorization.lean](../proofs/matrix-games/MatrixGames/LatticeRowTensorization.lean) | Tensorization of fixed-radius interval bounds for independent rows |
| [LatticeShellNet.lean](../proofs/matrix-games/MatrixGames/LatticeShellNet.lean) | Internal covers of directions in lattice shells |
| [LatticeShellProbability.lean](../proofs/matrix-games/MatrixGames/LatticeShellProbability.lean) | Small-ball bounds on fixed lattice shells and coordinate masks |
| [LowFrequencyDamping.lean](../proofs/matrix-games/MatrixGames/LowFrequencyDamping.lean) | Quadratic low-frequency damping for symmetric finite-variance entries |
| [MiddleFrequencyDamping.lean](../proofs/matrix-games/MatrixGames/MiddleFrequencyDamping.lean) | Middle-frequency damping from a cosine deficit |
| [MinimaxGridEntropy.lean](../proofs/matrix-games/MatrixGames/MinimaxGridEntropy.lean) | Entropy and power bounds for the comparison grids |
| [OptimalVertexLatticeBounds.lean](../proofs/matrix-games/MatrixGames/OptimalVertexLatticeBounds.lean) | Uniform lattice profile bounds at optimal vertices |
| [ProjectionFourierConvergence.lean](../proofs/matrix-games/MatrixGames/ProjectionFourierConvergence.lean) | Integrated Fourier estimates for independent weighted projections |
| [ProjectionIntervalAsymptotics.lean](../proofs/matrix-games/MatrixGames/ProjectionIntervalAsymptotics.lean) | Uniform Gaussian asymptotics for shrinking projection intervals |
| [ProjectionPointConcentration.lean](../proofs/matrix-games/MatrixGames/ProjectionPointConcentration.lean) | Vanishing singleton probabilities from a projection local limit |
| [RowSmallBallTensorization.lean](../proofs/matrix-games/MatrixGames/RowSmallBallTensorization.lean) | Tensorizing row small-ball estimates over an unrestricted common center |
| [SupportConcentration.lean](../proofs/matrix-games/MatrixGames/SupportConcentration.lean) | Finite-dimensional concentration and variance bounds for optimal support size |
| [SupportLimitsFromVertexBounds.lean](../proofs/matrix-games/MatrixGames/SupportLimitsFromVertexBounds.lean) | Support fluctuations from point concentration at optimal vertices |
| [SymmetricLatticeBounds.lean](../proofs/matrix-games/MatrixGames/SymmetricLatticeBounds.lean) | Lattice separation bounds for projections of general symmetric entries |
| [TranslatedProjectionWindows.lean](../proofs/matrix-games/MatrixGames/TranslatedProjectionWindows.lean) | Uniform small-ball bounds over translated projection intervals |
| [UniformSubgaussianCalibration.lean](../proofs/matrix-games/MatrixGames/UniformSubgaussianCalibration.lean) | Uniform calibration of bounded and subgaussian approximations |
| [UpwardDualDirectionNet.lean](../proofs/matrix-games/MatrixGames/UpwardDualDirectionNet.lean) | A coordinatewise upper net for dual directions |
| [ValueMomentsFromTypicalTails.lean](../proofs/matrix-games/MatrixGames/ValueMomentsFromTypicalTails.lean) | Value moment convergence from typical-board Gaussian tails |
| [WeightedCharacteristicFunctions.lean](../proofs/matrix-games/MatrixGames/WeightedCharacteristicFunctions.lean) | Quadratic expansion and convergence of characteristic functions of weighted projections |
| [WeightedLindeberg.lean](../proofs/matrix-games/MatrixGames/WeightedLindeberg.lean) | Lindeberg's condition for infinitesimal projections of finite-variance entries |

## Atomic supports and exact optimal strategies

| Lean source | Subject |
| --- | --- |
| [AtomicAffineCircuits.lean](../proofs/matrix-games/MatrixGames/AtomicAffineCircuits.lean) | Atomic entries forced by an affine dependence among binding rows |
| [AtomicCircuitSizeBounds.lean](../proofs/matrix-games/MatrixGames/AtomicCircuitSizeBounds.lean) | Exponential bounds for the absence of a bounded affine dependence |
| [AtomicDegreeConcentration.lean](../proofs/matrix-games/MatrixGames/AtomicDegreeConcentration.lean) | Chernoff bounds for degrees in the atomic entry mask |
| [AtomicNonuniquenessWitnesses.lean](../proofs/matrix-games/MatrixGames/AtomicNonuniquenessWitnesses.lean) | Finite events forcing nonunique strategies for entry laws with atoms |
| [AtomicProjectionBound.lean](../proofs/matrix-games/MatrixGames/AtomicProjectionBound.lean) | Projection point masses bounded by the total atomic mass |
| [AtomicRectangleDegrees.lean](../proofs/matrix-games/MatrixGames/AtomicRectangleDegrees.lean) | Degrees of all-atomic rectangles at overdetermined optimal vertices |
| [AtomicScreenRecovery.lean](../proofs/matrix-games/MatrixGames/AtomicScreenRecovery.lean) | Recovery and concentration of column screens from exposed rows |
| [AtomicSupportTransfer.lean](../proofs/matrix-games/MatrixGames/AtomicSupportTransfer.lean) | Transfer of support fluctuations to attained supports on the original board |
| [AttainedSupportRange.lean](../proofs/matrix-games/MatrixGames/AttainedSupportRange.lean) | Measurable extrema of support size over both optimal faces |
| [CandidatePoolCoverage.lean](../proofs/matrix-games/MatrixGames/CandidatePoolCoverage.lean) | Coverage of optimal vertices by row-deleted candidate pools |
| [DeletionLikelihoodTails.lean](../proofs/matrix-games/MatrixGames/DeletionLikelihoodTails.lean) | Concentration bounds from upward and downward deletion likelihoods |
| [DeletionScoreMomentDivergence.lean](../proofs/matrix-games/MatrixGames/DeletionScoreMomentDivergence.lean) | Divergence of exponential moments of the one-row deletion score |
| [DiscreteConstraintSurplus.lean](../proofs/matrix-games/MatrixGames/DiscreteConstraintSurplus.lean) | Weighted sign concentration and excess binding constraints on discrete boards |
| [ExponentialStrategyUniqueness.lean](../proofs/matrix-games/MatrixGames/ExponentialStrategyUniqueness.lean) | Exponential exact uniqueness and equality of optimal support sizes |
| [ExtremeSupportGapWitness.lean](../proofs/matrix-games/MatrixGames/ExtremeSupportGapWitness.lean) | A finite event attaining the largest possible support-size gap |
| [FairSignConstraintSurplus.lean](../proofs/matrix-games/MatrixGames/FairSignConstraintSurplus.lean) | A logarithmic improvement for excess binding constraints on fair-sign boards |
| [FairSignSupportWindow.lean](../proofs/matrix-games/MatrixGames/FairSignSupportWindow.lean) | A common support interval for both optimal faces of an endpoint game |
| [FreshActionAtomsAtOptima.lean](../proofs/matrix-games/MatrixGames/FreshActionAtomsAtOptima.lean) | Uniform fresh-action point bounds at original optimal strategies |
| [IndependentBasisTests.lean](../proofs/matrix-games/MatrixGames/IndependentBasisTests.lean) | Testing a recovered basis on disjoint, unexposed rows |
| [IndependentConstraintSurplus.lean](../proofs/matrix-games/MatrixGames/IndependentConstraintSurplus.lean) | Surplus constraints tested outside a recovered vertex basis |
| [IndependentRowCertificateBounds.lean](../proofs/matrix-games/MatrixGames/IndependentRowCertificateBounds.lean) | Probability bounds for independent tests of row-deleted candidates |
| [JointLimitsForAllAtomicMasses.lean](../proofs/matrix-games/MatrixGames/JointLimitsForAllAtomicMasses.lean) | Joint fluctuations and all fixed value moments on general symmetric boards |
| [LargeBindingSetSurplus.lean](../proofs/matrix-games/MatrixGames/LargeBindingSetSurplus.lean) | Exponential surplus bounds for large binding sets |
| [MixedLawExponentialUniqueness.lean](../proofs/matrix-games/MatrixGames/MixedLawExponentialUniqueness.lean) | Exponential uniqueness for symmetric laws with diffuse mass |
| [MixedLawSupportRange.lean](../proofs/matrix-games/MatrixGames/MixedLawSupportRange.lean) | Width of the attained support-size interval under positive diffuse mass |
| [MixedLawSupportVariance.lean](../proofs/matrix-games/MatrixGames/MixedLawSupportVariance.lean) | Support tail and variance estimates on boards with diffuse mass |
| [MixedLawUniquenessAndScores.lean](../proofs/matrix-games/MatrixGames/MixedLawUniquenessAndScores.lean) | Exact uniqueness and fixed-board scores under positive diffuse mass |
| [MixedMatrixSingularityBounds.lean](../proofs/matrix-games/MatrixGames/MixedMatrixSingularityBounds.lean) | Sequential span tests for singular random matrices with diffuse mass |
| [MixedSingularityAndTieDecay.lean](../proofs/matrix-games/MatrixGames/MixedSingularityAndTieDecay.lean) | Exponential singularity and tie bounds in the presence of diffuse mass |
| [NegativeRectangularValue.lean](../proofs/matrix-games/MatrixGames/NegativeRectangularValue.lean) | Upper bounds on strict negative value in rectangular games with atoms |
| [NegativeSubgameScreening.lean](../proofs/matrix-games/MatrixGames/NegativeSubgameScreening.lean) | Independent tests of a negative subgame after exposing its rows |
| [ObservableNonuniquenessBound.lean](../proofs/matrix-games/MatrixGames/ObservableNonuniquenessBound.lean) | A finite leave-one-row-out certificate bound for strategy nonuniqueness |
| [OptimalFaceMeasurability.lean](../proofs/matrix-games/MatrixGames/OptimalFaceMeasurability.lean) | Measurability of nonuniqueness and attained support events |
| [OptimalFaceRestriction.lean](../proofs/matrix-games/MatrixGames/OptimalFaceRestriction.lean) | Restricting a vertex bounds the dimension of the opposite optimal face |
| [OptimalFaceSigns.lean](../proofs/matrix-games/MatrixGames/OptimalFaceSigns.lean) | Sign patterns attainable by a low-dimensional optimal face |
| [PerturbedSupportEnvelope.lean](../proofs/matrix-games/MatrixGames/PerturbedSupportEnvelope.lean) | Bounding perturbed supports by the optimal faces of the original board |
| [PositiveSubgameExtensions.lean](../proofs/matrix-games/MatrixGames/PositiveSubgameExtensions.lean) | Extending a positive subgame and pulling back its optimal vertices |
| [PositiveSubgameMasks.lean](../proofs/matrix-games/MatrixGames/PositiveSubgameMasks.lean) | Measurable column masks for positive subgame tests |
| [PositiveSubgameScreening.lean](../proofs/matrix-games/MatrixGames/PositiveSubgameScreening.lean) | Exponential bounds for screened positive subgames |
| [RowDeletedCandidatePools.lean](../proofs/matrix-games/MatrixGames/RowDeletedCandidatePools.lean) | Observable candidate pools with a uniform entropy bound |
| [RowDeletedFeasibleDiameter.lean](../proofs/matrix-games/MatrixGames/RowDeletedFeasibleDiameter.lean) | Diameter bounds for approximately feasible strategies after deleting rows |
| [RowDeletedPointCertificates.lean](../proofs/matrix-games/MatrixGames/RowDeletedPointCertificates.lean) | Finite point certificates recovered without an omitted row |
| [RowDeletedSupportLabels.lean](../proofs/matrix-games/MatrixGames/RowDeletedSupportLabels.lean) | Measurable families of support masks selected from retained entries |
| [RowDeletedVertexCandidates.lean](../proofs/matrix-games/MatrixGames/RowDeletedVertexCandidates.lean) | Localization of a vertex support and basis using retained rows |
| [RowDeletionExclusion.lean](../proofs/matrix-games/MatrixGames/RowDeletionExclusion.lean) | Uniform exclusion after deleting a small fraction of rows |
| [ScreenedConstraintSurplus.lean](../proofs/matrix-games/MatrixGames/ScreenedConstraintSurplus.lean) | Constraint surplus bounds from point tests at recovered basis normals |
| [SignedAtomHitFrequency.lean](../proofs/matrix-games/MatrixGames/SignedAtomHitFrequency.lean) | Concentration of repeated hits on a nonzero atom under random signs |
| [SignedSubgameReduction.lean](../proofs/matrix-games/MatrixGames/SignedSubgameReduction.lean) | Reduction of long binding sets to screened positive subgames |
| [SmallSupportConstraintSurplus.lean](../proofs/matrix-games/MatrixGames/SmallSupportConstraintSurplus.lean) | Excess binding constraints at small-support vertices |
| [SmallSupportRowScreening.lean](../proofs/matrix-games/MatrixGames/SmallSupportRowScreening.lean) | Row threshold tests for fixed small supports |
| [SpernerProjectionBound.lean](../proofs/matrix-games/MatrixGames/SpernerProjectionBound.lean) | Sperner point bounds for projections of independent symmetric entries |
| [SupportDeletionLikelihood.lean](../proofs/matrix-games/MatrixGames/SupportDeletionLikelihood.lean) | Likelihood ratios for marked supports under row deletion |
| [SupportHammingBalls.lean](../proofs/matrix-games/MatrixGames/SupportHammingBalls.lean) | Hamming balls around supports recovered by thresholding simplex vectors |
| [SupportPerturbationExample.lean](../proofs/matrix-games/MatrixGames/SupportPerturbationExample.lean) | A discontinuity example for the support size under small payoff perturbations |
| [SupportSelectionVariance.lean](../proofs/matrix-games/MatrixGames/SupportSelectionVariance.lean) | Stability of the limiting variance under measurable support selection |
| [SurplusSupportVariance.lean](../proofs/matrix-games/MatrixGames/SurplusSupportVariance.lean) | Support variance from probability control of excess binding constraints |
| [SymmetricSupportWindow.lean](../proofs/matrix-games/MatrixGames/SymmetricSupportWindow.lean) | Support windows for general nondegenerate symmetric laws |
| [ThinnedLittlewoodOfford.lean](../proofs/matrix-games/MatrixGames/ThinnedLittlewoodOfford.lean) | Weighted Littlewood–Offord bounds allowing an atom at zero |
| [TightRowDeletionExample.lean](../proofs/matrix-games/MatrixGames/TightRowDeletionExample.lean) | A finite game in which deleting a binding row changes the value |
| [VertexCertificateProbability.lean](../proofs/matrix-games/MatrixGames/VertexCertificateProbability.lean) | Probability bounds from independent-row certificates for optimal vertices |
| [ZeroRowSupportWidthWitness.lean](../proofs/matrix-games/MatrixGames/ZeroRowSupportWidthWitness.lean) | A sharp zero-row witness for the width of the optimal support interval |

## Ties and random matrix singularity

| Lean source | Subject |
| --- | --- |
| [AtomicNullVectorRectangles.lean](../proofs/matrix-games/MatrixGames/AtomicNullVectorRectangles.lean) | All-atomic rectangles forced by left and right null vectors |
| [AtomlessnessOfGameValue.lean](../proofs/matrix-games/MatrixGames/AtomlessnessOfGameValue.lean) | Characterization of atomlessness of the finite game value |
| [BinomialSingularityTransform.lean](../proofs/matrix-games/MatrixGames/BinomialSingularityTransform.lean) | Upper tie bounds and root rates of the diagonal binomial singularity transform |
| [ExactTieRootRate.lean](../proofs/matrix-games/MatrixGames/ExactTieRootRate.lean) | Equality of upper exponential rates for games with an atomic obstruction |
| [ExponentialRootRates.lean](../proofs/matrix-games/MatrixGames/ExponentialRootRates.lean) | Limsup root rates and exponential bounds for probability sequences |
| [ExponentialZeroValueDecay.lean](../proofs/matrix-games/MatrixGames/ExponentialZeroValueDecay.lean) | Exponential rarity of zero value and of singularity for symmetric iid entries |
| [FairSignEndpoints.lean](../proofs/matrix-games/MatrixGames/FairSignEndpoints.lean) | Endpoint probabilities and nonuniqueness witnesses for fair-sign boards |
| [FairSignTieLowerRate.lean](../proofs/matrix-games/MatrixGames/FairSignTieLowerRate.lean) | Lower exponential rates for zero-valued fair-sign games |
| [GameValueSignRankIdentity.lean](../proofs/matrix-games/MatrixGames/GameValueSignRankIdentity.lean) | Exact relations between game-value signs and submatrix rank parity |
| [HyperplaneCollisionBound.lean](../proofs/matrix-games/MatrixGames/HyperplaneCollisionBound.lean) | Hyperplane mass bounded by the collision probability |
| [InverseBinomialTieTransform.lean](../proofs/matrix-games/MatrixGames/InverseBinomialTieTransform.lean) | Recovering singularity rates by inversion of the diagonal binomial transform |
| [MixedLawSingularityAndTieRates.lean](../proofs/matrix-games/MatrixGames/MixedLawSingularityAndTieRates.lean) | Sharp singularity and game-tie exponents for mixed entry laws |
| [MixedSingularityEntropyBounds.lean](../proofs/matrix-games/MatrixGames/MixedSingularityEntropyBounds.lean) | Entropy bounds for sparse dependence and large all-atomic blocks |
| [PolynomialTieBounds.lean](../proofs/matrix-games/MatrixGames/PolynomialTieBounds.lean) | Polynomial finite-size tie bounds in terms of the maximum atom |
| [SingularityFromTieDecay.lean](../proofs/matrix-games/MatrixGames/SingularityFromTieDecay.lean) | Quantitative transfer of game-tie decay to matrix singularity |
| [SingularityToTieLowerBound.lean](../proofs/matrix-games/MatrixGames/SingularityToTieLowerBound.lean) | Lower bounds for a game tie from the probability of square singularity |
| [SingularityToTieUpperBound.lean](../proofs/matrix-games/MatrixGames/SingularityToTieUpperBound.lean) | Upper bounds for a game tie by square completion of a rectangular block |
| [SparseDependenceProbability.lean](../proofs/matrix-games/MatrixGames/SparseDependenceProbability.lean) | Probability of sparse row dependence under a hyperplane bound |
| [TieAndSingularityRateEquivalence.lean](../proofs/matrix-games/Extensions/TieAndSingularityRateEquivalence.lean) | Equivalence of sharp tie and singularity rates and comparison under specialization |
| [VanishingTieProbability.lean](../proofs/matrix-games/MatrixGames/VanishingTieProbability.lean) | Decay of the tie probability from rectangular rank bounds |
| [ZeroValueBasis.lean](../proofs/matrix-games/MatrixGames/ZeroValueBasis.lean) | Recovering a zero-value vertex from a basis with one of its rows deleted |

## Value moments and tail bounds

| Lean source | Subject |
| --- | --- |
| [FiniteGameEndpointMoments.lean](../proofs/matrix-games/MatrixGames/FiniteGameEndpointMoments.lean) | Measurability and endpoint moment bounds for finite games |
| [FiniteGameValueTails.lean](../proofs/matrix-games/MatrixGames/FiniteGameValueTails.lean) | Finite-dimensional tail bounds and endpoint majorants for the iid game value |
| [FiniteVarianceValueTails.lean](../proofs/matrix-games/MatrixGames/FiniteVarianceValueTails.lean) | Moderate deviations, fixed moments and strategy shape under finite variance |
| [FluctuationMoments.lean](../proofs/matrix-games/MatrixGames/FluctuationMoments.lean) | Uniform integrability of support sizes and conversion of value moments |
| [RareEventValueMomentBounds.lean](../proofs/matrix-games/MatrixGames/RareEventValueMomentBounds.lean) | Controlling the moment contribution of exponentially rare boards |
| [SharpValueMomentCounterexample.lean](../proofs/matrix-games/MatrixGames/SharpValueMomentCounterexample.lean) | A heavy-tailed entry law attaining the finite-board value moment boundary |
| [StandardizedValueMoments.lean](../proofs/matrix-games/MatrixGames/StandardizedValueMoments.lean) | Absolute moments and standard deviation of the variance-normalized game value |
| [SymmetricEndpointMoments.lean](../proofs/matrix-games/MatrixGames/SymmetricEndpointMoments.lean) | Finite-size endpoint moments and a growing-order fair-sign example |
| [ValueMomentTailCriterion.lean](../proofs/matrix-games/MatrixGames/ValueMomentTailCriterion.lean) | Tail-integral characterization of finite-board positive value moments |
| [WeakConvergenceOfMoments.lean](../proofs/matrix-games/MatrixGames/WeakConvergenceOfMoments.lean) | Convergence of fixed positive absolute moments under eventual moment bounds |

## Rectangular games and varying payoff laws

| Lean source | Subject |
| --- | --- |
| [ArbitrarilySlowMomentConvergence.lean](../proofs/matrix-games/MatrixGames/ArbitrarilySlowMomentConvergence.lean) | Arbitrarily slow convergence of fixed value moments along a subsequence |
| [ArbitrarilySlowValueConvergence.lean](../proofs/matrix-games/MatrixGames/ArbitrarilySlowValueConvergence.lean) | Arbitrarily slow Kolmogorov convergence for one smooth fixed payoff law |
| [CoupledSupportValueLimit.lean](../proofs/matrix-games/MatrixGames/CoupledSupportValueLimit.lean) | Joint convergence of a perturbed support size and an original-board value |
| [CoupledValueMomentBounds.lean](../proofs/matrix-games/MatrixGames/CoupledValueMomentBounds.lean) | Finite-size comparisons of unbounded game-value moments under coupling |
| [CriticalRectangularFluctuations.lean](../proofs/matrix-games/MatrixGames/CriticalRectangularFluctuations.lean) | Joint support and value limits for nearly square rectangular games |
| [GaussianPerturbationSecondMoment.lean](../proofs/matrix-games/MatrixGames/GaussianPerturbationSecondMoment.lean) | Exact change in second moment under independent Gaussian smoothing |
| [RareEntryCoupling.lean](../proofs/matrix-games/MatrixGames/RareEntryCoupling.lean) | Finite-size CDF stability under coupled rare changes in iid entries |
| [RareLayerMixtures.lean](../proofs/matrix-games/MatrixGames/RareLayerMixtures.lean) | Couplings and tail control for rare categorical layers in a fixed entry law |
| [RareLayerMomentDivergence.lean](../proofs/matrix-games/MatrixGames/RareLayerMomentDivergence.lean) | A rare-layer construction with no entry moments above order two |
| [RectangularConvexHullBands.lean](../proofs/matrix-games/MatrixGames/RectangularConvexHullBands.lean) | Band probabilities and the distance to a retained rectangular convex hull |
| [RectangularCoverFormula.lean](../proofs/matrix-games/MatrixGames/RectangularCoverFormula.lean) | Cover's counting formula for win probabilities on atomless rectangular boards |
| [RectangularGaussianLikelihood.lean](../proofs/matrix-games/MatrixGames/RectangularGaussianLikelihood.lean) | Joint Gaussian limits augmented by the rectangular likelihood |
| [RectangularGaussianTilt.lean](../proofs/matrix-games/MatrixGames/RectangularGaussianTilt.lean) | Gaussian likelihood tilt and its shift of the support and value |
| [RectangularRankDefect.lean](../proofs/matrix-games/MatrixGames/RectangularRankDefect.lean) | Rank-defect bounds by sequential exposure of independent entries |
| [RectangularSignTail.lean](../proofs/matrix-games/MatrixGames/RectangularSignTail.lean) | Exponential tails for Cover counts after deleting rows |
| [RectangularSmallerSideLimit.lean](../proofs/matrix-games/MatrixGames/RectangularSmallerSideLimit.lean) | Critical rectangular fluctuations normalized by the smaller side |
| [RectangularSupportLikelihood.lean](../proofs/matrix-games/MatrixGames/RectangularSupportLikelihood.lean) | Likelihood of the marked support under a critical rectangular shift |
| [RectangularTieDecay.lean](../proofs/matrix-games/MatrixGames/RectangularTieDecay.lean) | Exponential tie bounds for iid rectangular boards |
| [RectangularTieRankFormula.lean](../proofs/matrix-games/MatrixGames/RectangularTieRankFormula.lean) | The tie parity formula and singularity transfer for rectangular games |
| [RectangularWinProbabilityBounds.lean](../proofs/matrix-games/MatrixGames/RectangularWinProbabilityBounds.lean) | Strict and weak win probabilities bracketing the atomless Cover count |
| [SmoothedRectangularValueLimit.lean](../proofs/matrix-games/MatrixGames/SmoothedRectangularValueLimit.lean) | Value limits for a smoothed array of critically rectangular games |
| [SparseTriangularCounterexample.lean](../proofs/matrix-games/MatrixGames/SparseTriangularCounterexample.lean) | A variance-one triangular array with vanishing normalized value |
| [TriangularDirectionExclusion.lean](../proofs/matrix-games/MatrixGames/TriangularDirectionExclusion.lean) | Stability of direction exclusion under mean-square coupling |
| [TriangularDistributionIncrements.lean](../proofs/matrix-games/MatrixGames/TriangularDistributionIncrements.lean) | Uniform lower bounds on fresh-action CDF increments for varying entry laws |
| [TriangularJointLimitFromShape.lean](../proofs/matrix-games/MatrixGames/TriangularJointLimitFromShape.lean) | Joint convergence from direction exclusion and triangular projection estimates |
| [TriangularSupportVariance.lean](../proofs/matrix-games/MatrixGames/TriangularSupportVariance.lean) | Support variance limits for varying entry laws and smoothed ensembles |
| [TriangularUniversality.lean](../proofs/matrix-games/MatrixGames/TriangularUniversality.lean) | Joint support and value universality under mean-square convergence of entry laws |
| [TriangularValueMomentBounds.lean](../proofs/matrix-games/MatrixGames/TriangularValueMomentBounds.lean) | Uniform game-value moment bounds along varying payoff laws |
| [TriangularValueMoments.lean](../proofs/matrix-games/MatrixGames/TriangularValueMoments.lean) | Value moments and standard deviations under mean-square convergence of entry laws |
| [TriangularValueTails.lean](../proofs/matrix-games/MatrixGames/TriangularValueTails.lean) | Typical-board Gaussian value tails along a triangular array |
| [UnperturbedRectangularValueLimit.lean](../proofs/matrix-games/MatrixGames/UnperturbedRectangularValueLimit.lean) | Value and win limits on the unperturbed rectangular board |

## Atomic examples and sharp rates

| Lean source | Subject |
| --- | --- |
| [AlgebraicallyIndependentPayoffs.lean](../proofs/matrix-games/Extensions/AlgebraicallyIndependentPayoffs.lean) | Reduction from countably many algebraically independent amplitudes to finite alphabets |
| [CollisionMassUnderTruncation.lean](../proofs/matrix-games/Extensions/CollisionMassUnderTruncation.lean) | Convergence of zero and collision probabilities under eventually exact truncation |
| [DeterminantSpecialization.lean](../proofs/matrix-games/Extensions/DeterminantSpecialization.lean) | Singularity under specialization of algebraically independent payoff values |
| [FiniteAlphabetSingularityRates.lean](../proofs/matrix-games/Extensions/FiniteAlphabetSingularityRates.lean) | Singularity and tie rates from the Jain–Sah–Sawhney finite-alphabet estimate |
| [FiniteComparatorMeasures.lean](../proofs/matrix-games/Extensions/FiniteComparatorMeasures.lean) | Lower bounds on positive atom masses and symmetry of truncated comparison laws |
| [FourierBoundsUnderTruncation.lean](../proofs/matrix-games/Extensions/FourierBoundsUnderTruncation.lean) | Characteristic-function domination under truncation and smoothing |
| [FourierComparisonGap.lean](../proofs/matrix-games/Extensions/FourierComparisonGap.lean) | A strict gap between pointwise Fourier comparison bounds and collision probability |
| [LatticeFourierInversion.lean](../proofs/matrix-games/Extensions/LatticeFourierInversion.lean) | Fourier inversion and maximality of the zero atom for laws with nonnegative transform |
| [LatticeParseval.lean](../proofs/matrix-games/Extensions/LatticeParseval.lean) | The collision probability as the integral of the squared cosine transform |
| [LatticeRateExamples.lean](../proofs/matrix-games/Extensions/LatticeRateExamples.lean) | Sharp-rate applications to large zero atoms and differences of independent copies |
| [LatticeTieAndSingularityRates.lean](../proofs/matrix-games/Extensions/LatticeTieAndSingularityRates.lean) | Sharp rates for symmetric integer payoffs from the Bourgain–Vu–Wood bound |
| [LatticeTruncationCardinality.lean](../proofs/matrix-games/Extensions/LatticeTruncationCardinality.lean) | Cardinality bounds for the integer interval containing an exponentially truncated alphabet |
| [RationalAtomicTieRate.lean](../proofs/matrix-games/Extensions/RationalAtomicTieRate.lean) | Construction of a bounded rational payoff law with infinitely many atoms and an exact tie rate |
| [SignedGeometricAtomTail.lean](../proofs/matrix-games/Extensions/SignedGeometricAtomTail.lean) | Total mass of small atoms for the signed geometric law |
| [SignedGeometricPayoffs.lean](../proofs/matrix-games/Extensions/SignedGeometricPayoffs.lean) | The symmetric geometric law on the nonzero integers and its collision probability |
| [SingularityUnderTruncation.lean](../proofs/matrix-games/Extensions/SingularityUnderTruncation.lean) | Coupling the original and truncated matrices and transferring exponential singularity bounds |
| [SmallAtomEntropyBounds.lean](../proofs/matrix-games/Extensions/SmallAtomEntropyBounds.lean) | Entropy bounds for short dependencies and rectangles of common entries |
| [SmallAtomRateCriterion.lean](../proofs/matrix-games/Extensions/SmallAtomRateCriterion.lean) | A small-atom criterion for sharp singularity and tie rates |
| [SmallAtomSingularityBound.lean](../proofs/matrix-games/Extensions/SmallAtomSingularityBound.lean) | Finite-size singularity bounds from short dependencies and small entry atoms |

## Transfer principles and examples

| Lean source | Subject |
| --- | --- |
| [MarkedPoissonCounts.lean](../proofs/matrix-games/Extensions/MarkedPoissonCounts.lean) | Conditional factorization and normalization of unused Poisson constraint counts |
| [RandomConstraintExamples.lean](../proofs/matrix-games/Extensions/RandomConstraintExamples.lean) | The sample-minimum linear program and a nonconvex sign-averaging counterexample |
| [RandomConstraintLemmas.lean](../proofs/matrix-games/Extensions/RandomConstraintLemmas.lean) | Transform cancellation, sign averaging and leave-one-out probability bounds |

## Fair signs and four-point payoffs

| Lean source | Subject |
| --- | --- |
| [DeterminantInterpolation.lean](../proofs/bernoulli-tie-rates/DeterminantInterpolation.lean) | Determinant specialization at transcendental interpolation parameters |
| [FourPointMatrixSingularity.lean](../proofs/bernoulli-tie-rates/FourPointMatrixSingularity.lean) | Product law and singularity comparison for the interpolated sign matrix |
| [FourPointPayoffLaw.lean](../proofs/bernoulli-tie-rates/FourPointPayoffLaw.lean) | The four-point payoff law generated by interpolation of two independent signs |
| [FourPointTieAndSingularityRates.lean](../proofs/bernoulli-tie-rates/FourPointTieAndSingularityRates.lean) | Exact tie and singularity rates for the transcendental four-point payoff law |
| [RademacherMatrixSingularity.lean](../proofs/bernoulli-tie-rates/RademacherMatrixSingularity.lean) | Transfer of Tikhomirov's singularity estimate to the game's product measure |
| [RademacherTieRate.lean](../proofs/bernoulli-tie-rates/RademacherTieRate.lean) | The exact exponential base of the fair-sign game's tie probability |
| [TieRatesFromMatrixRank.lean](../proofs/bernoulli-tie-rates/TieRatesFromMatrixRank.lean) | Derivation of game tie probabilities from submatrix rank and singularity bounds |

## Imports and proof audits

| Lean source | Subject |
| --- | --- |
| [CoreTheoryAxiomAudit.lean](../proofs/matrix-games/CoreTheoryAxiomAudit.lean) | Axiom audit for the core game-theory modules |
| [DiscreteRateAxiomAudit.lean](../proofs/bernoulli-tie-rates/DiscreteRateAxiomAudit.lean) | Axiom audit for the fair-sign and four-point rate theorems |
| [FullTheoryAxiomAudit.lean](../proofs/matrix-games/Extensions/FullTheoryAxiomAudit.lean) | Axiom audit for both the core game theory and its extensions |
| [KernelReplay.lean](../proofs/bernoulli-tie-rates/KernelReplay.lean) | Kernel replay of local declarations and export of the discrete-rate theorem inventory |
| [KernelReplay.lean](../proofs/matrix-games/KernelReplay.lean) | Kernel replay of local declarations and export of the general theorem inventory |
| [MatrixGames.lean](../proofs/matrix-games/MatrixGames.lean) | Public imports for the core theory of random zero-sum games |
| [RademacherAxiomAudit.lean](../proofs/bernoulli-tie-rates/RademacherAxiomAudit.lean) | Axiom audit for the fair-sign game and its upstream Bernoulli matrix theorem |
| [UpstreamBernoulliAxiomAudit.lean](../proofs/bernoulli-tie-rates/UpstreamBernoulliAxiomAudit.lean) | Axioms of the three upstream Bernoulli matrix endpoints |
