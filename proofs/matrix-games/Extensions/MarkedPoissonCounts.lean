import MatrixGames.MarkedSupportPoissonization
import Mathlib.MeasureTheory.Constructions.Pi

/-! Fixed marks, finite many types of external constraints, independent
Poissonized dimensions. The displayed law is the kernel at the given mark;
the mark's unnormalized density is recovered by summation. -/
namespace GameUniqueness.PoissonMarking
open MeasureTheory ProbabilityTheory Poissonization Set
open scoped BigOperators ENNReal NNReal
variable {I : Type*} [Fintype I]

/-- Exact product weight, with k designated core labels and u extra labels
in each class. It is valid at zero intensities and zero passing probabilities. -/
theorem factor (r f : I → ℝ≥0) (k u : I → ℕ) :
    (∏ i, ENNReal.ofReal (poissonPMFReal (r i) (k i + u i) *
      extensionWeight (k i) (u i) (f i))) =
    (∏ i, ENNReal.ofReal (markedWeight (r i) (f i) (k i))) *
      ∏ i, poissonPMF (r i*f i) (u i) := by
  simp_rw [poissonize_one, ENNReal.ofReal_mul (markedWeight_nonneg ..)]
  rw [Finset.prod_mul_distrib]
  rfl

/-- At fixed mark, the remaining counts have the joint Poisson product kernel. -/
theorem atom (r f : I → ℝ≥0) (u : I → ℕ) :
    (Measure.pi (fun i => poissonMeasure (r i*f i))) {u} = ∏ i, poissonPMF (r i*f i) (u i) := by
  rw [← univ_pi_singleton,Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)

theorem normalized (r f : I → ℝ≥0) :
    (∑' u : I → ℕ, ∏ i, poissonPMF (r i*f i) (u i)) = 1 := by
  classical
  let P := Measure.pi fun i => poissonMeasure (r i*f i)
  have h (u : I → ℕ) : P.toPMF u = ∏ i, poissonPMF (r i*f i) (u i) := atom r f u
  simp_rw [← h]
  exact PMF.tsum_coe _

theorem marginal (r f : I → ℝ≥0) (k : I → ℕ) :
    (∑' u : I → ℕ, ∏ i, ENNReal.ofReal (poissonPMFReal (r i) (k i + u i) *
      extensionWeight (k i) (u i) (f i))) =
      ∏ i, ENNReal.ofReal (markedWeight (r i) (f i) (k i)) := by
  simp_rw [factor,ENNReal.tsum_mul_left,normalized,mul_one]

end GameUniqueness.PoissonMarking

#print axioms GameUniqueness.PoissonMarking.factor
#print axioms GameUniqueness.PoissonMarking.normalized
#print axioms GameUniqueness.PoissonMarking.marginal
