import MatrixGames.HybridDirectionExclusion
import MatrixGames.PayoffVarianceNormalization

namespace GameUniqueness.SubgaussianLimits
open MeasureTheory ProbabilityTheory Real
open scoped NNReal

theorem unit_geometry : PayoffLaws.unitExclusion :=
  fun μ _ sym h₂ unit _ hb sg => HybridGameLimit.unit_exclusion μ sym hb sg h₂ unit

/-- The original iid game with any symmetric subgaussian cell law having a
positive diffuse component, at its original payoff scale. -/
theorem mixed (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {b : ℝ≥0} (hb : 0<b)
    (sg : HasSubgaussianMGF id b μ) (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ, x^2 ∂μ)=σ^2)
    (hd : (AtomicBridge.atomMass μ).toReal<1) : GameFluctuations.Limits μ σ := by
  have h₂ := PayoffLaws.second_of_proxy μ sg
  exact GameFluctuations.of_exclusion μ sym h₂ σ hσ var hd
    (PayoffLaws.exclusion_from_unit unit_geometry μ sym h₂ σ hσ var hb sg)

/-- Class A in the original manuscript; all bounded symmetric density laws
are included. No variation or density-ratio constants occur. -/
theorem bounded_density (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (ac : μ ≪ volume)
    (B : ℝ≥0) (hB : 0<B) (bounded : ∀ᵐ x : ℝ ∂μ, |x|≤(B:ℝ)) :
    GameFluctuations.Limits μ (sqrt (∫ x : ℝ, x^2 ∂μ)) :=
  PayoffLaws.bounded_density_from_unit unit_geometry μ sym ac B hB bounded

/-- Class B, the law of an arbitrary bounded symmetric variable plus an
independent positive multiple of a standard Gaussian. -/
theorem gaussian_noise (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (sym : MeasurePreserving (fun x : ℝ => -x) ν ν) (B : ℝ≥0) (hB : 0<B)
    (bounded : ∀ᵐ x : ℝ ∂ν, |x|≤(B:ℝ)) (η : ℝ) (hη : 0<η) :
    let μ := SmoothedTightWitness.smoothed ν η
    GameFluctuations.Limits μ (sqrt (∫ x : ℝ, x^2 ∂μ)) :=
  PayoffLaws.gaussian_noise_from_unit unit_geometry ν sym B hB bounded η hη

end GameUniqueness.SubgaussianLimits
