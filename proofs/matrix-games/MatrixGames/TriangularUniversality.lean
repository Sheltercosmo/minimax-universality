import MatrixGames.TriangularJointLimitFromShape
import MatrixGames.TriangularDirectionExclusion
import MatrixGames.CoupledProjectionLocalLimits
import MatrixGames.TriangularSupportVariance

/-! On the board of size n+1 the entries have law ν n. A single-cell
mean-square coupling to a fixed law controls the joint fluctuations,
without a prescribed speed of convergence or higher entry moments. -/
namespace GameUniqueness.TriangularUniversality
open MeasureTheory ProbabilityTheory Filter ActualDeletion ActualSupport JointGameLimit
open scoped Topology NNReal

theorem joint (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)] [∀ n, NoAtoms (ν n)]
    (σ : ℝ) (h : TriangularTransfer.Model μ ν σ) :
    Tendsto (fun n : ℕ => pairLaw (ν n) (n+1) σ) atTop (𝓝 target) := by
  letI : ∀ n, IsProbabilityMeasure (h.coupling n) := h.probability
  apply TriangularTransfer.joint ν h.symmetricRows σ h.positive
  · exact TriangularGeometry.rare μ h.symmetric h.second σ h.positive h.variance ν h.symmetricRows
      h.coupling h.fst h.snd h.difference h.cost
  · have hv : 0 < ∫ x : ℝ, x^2 ∂μ := h.variance ▸ sq_pos_of_pos h.positive
    intro R ε he
    obtain ⟨η,hη,good⟩ := CoupledProjection.compact_pass μ h.symmetric h.second hv ν h.symmetricRows
      h.coupling h.fst h.snd h.difference h.cost R ε he
    have eqv : (⟨_,hv.le⟩ : ℝ≥0) = ⟨σ^2,sq_nonneg _⟩ := NNReal.eq h.variance
    rw [eqv] at good
    refine ⟨η,hη,?_⟩
    filter_upwards [good] with n ok w _hw close
    exact ok w close

theorem support_variance (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)] [∀ n, NoAtoms (ν n)]
    (σ : ℝ) (h : TriangularTransfer.Model μ ν σ) :
    Tendsto (fun n : ℕ => variance (fun z : Flat (n+1) (n+1) => (Selector.K (readBoard z):ℝ))
      (law (ν n) (n+1) (n+1))/(n+1:ℕ)) atTop (𝓝 (1/8)) :=
  TriangularSupportMoments.variance_of_joint ν h.symmetricRows σ (joint μ ν σ h)

end GameUniqueness.TriangularUniversality
