import MatrixGames.CoupledSupportValueLimit
import MatrixGames.FluctuationMoments

namespace GameUniqueness.TriangularSupportMoments
open MeasureTheory ProbabilityTheory Set Filter Real ActualDeletion ActualSupport Selector
  BoundedSmoothing FluctuationMoments JointGameLimit
open scoped Topology

theorem variance_of_joint (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)] [∀ n, NoAtoms (ν n)]
    (sym : ∀ n, MeasurePreserving (fun x : ℝ => -x) (ν n) (ν n)) (σ : ℝ)
    (joint : Tendsto (fun n : ℕ => pairLaw (ν n) (n+1) σ) atTop (𝓝 target)) :
    Tendsto (fun n : ℕ => variance (fun z : Flat (n+1) (n+1) => (K (readBoard z):ℝ))
      (law (ν n) (n+1) (n+1))/(n+1:ℕ)) atTop (𝓝 (1/8)) := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ joint continuous_fst
  have tr : target.map continuous_fst.measurable.aemeasurable=stdGaussian := by
    apply Subtype.ext
    change Measure.map Prod.fst ((gaussianReal 0 1).prod _) = _
    simp [stdGaussian]
  rw [tr] at h
  have wl : Tendsto (fun n : ℕ => supportLaw (ν n) (n+1)) atTop (𝓝 stdGaussian) := by
    refine h.congr' (.of_forall fun n => ?_)
    apply Subtype.ext
    change Measure.map Prod.fst ((law (ν n) (n+1) (n+1)).map _) = _
    rw [Measure.map_map measurable_fst (pairStat_measurable _ σ)]
    rfl
  have ht := gaussian_moments_of_fourth _ _ (fun n => support_fourth (ν n) (sym n) (n+1) (Nat.succ_pos n)) wl
  exact variance_of_array_moments ν ht.1 ht.2

theorem smooth_variance (A : Schedule) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ, x^2 ∂μ)=σ^2) (geom : FeasibleShape.exclusion μ) :
    Tendsto (fun n : ℕ => variance (fun z : Flat (n+1) (n+1) => (K (readBoard z):ℝ))
      (law (smooth μ (A.amplitude (n+1))) (n+1) (n+1))/(n+1:ℕ)) atTop (𝓝 (1/8)) := by
  let ν (n : ℕ) := smooth μ (A.amplitude (n+1))
  letI : ∀ n, IsProbabilityMeasure (ν n) := fun n => inferInstanceAs (IsProbabilityMeasure (smooth μ _))
  letI : ∀ n, NoAtoms (ν n) := fun n => noAtoms μ (A.pos (Nat.succ_pos n)).ne'
  exact variance_of_joint ν (fun n => symmetric μ sym _) σ (TriangularJoint.smooth_joint A μ sym h₂ σ hσ var geom)

end GameUniqueness.TriangularSupportMoments
