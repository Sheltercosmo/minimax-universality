import MatrixGames.CriticalRectangularFluctuations
import MatrixGames.CoupledSupportValueLimit

/-! The triangular array of vanishingly smoothed critical rectangles. The
single-cell law before smoothing may have arbitrary atomic mass. -/
namespace GameUniqueness.RectangularAtomicValue
open Real Filter MeasureTheory ProbabilityTheory RectangularSmallerSide
open BoundedSmoothing RectangularGaussian PoissonBridge
open scoped Topology

/-- The joint law on the smoothed rectangles uses noise of order
min(R,C)⁻². The input hypotheses refer only to the original entry law. -/
theorem smooth_critical (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2)
    (M R C : ℕ → ℕ) (pos : ∀ i,0<M i) (rowpos : ∀ i,0<R i) (colpos : ∀ i,0<C i)
    (grow : Tendsto M atTop atTop) (a b : ℝ)
    (rows : Tendsto (fun i => ((R i:ℝ)-(M i:ℝ))/sqrt (M i)) atTop (𝓝 a))
    (cols : Tendsto (fun i => ((C i:ℝ)-(M i:ℝ))/sqrt (M i)) atTop (𝓝 b)) :
    Tendsto (fun i => pairLaw (smooth μ (radius (min (R i) (C i)))) (R i) (C i) (M i) σ)
      atTop (𝓝 (shiftedTarget a b)) := by
  let N := fun i => min (R i) (C i)
  let r := fun i => R i-N i
  let s := fun i => C i-N i
  let ν := fun i => smooth μ (radius (N i))
  have posN (i) : 0<N i := lt_min (rowpos i) (colpos i)
  letI : ∀ i,IsProbabilityMeasure (ν i) := fun i => inferInstanceAs (IsProbabilityMeasure (smooth μ _))
  letI : ∀ i,NoAtoms (ν i) := fun i => noAtoms μ (radius_pos (posN i)).ne'
  have sy (i) : MeasurePreserving (fun x : ℝ => -x) (ν i) (ν i) := symmetric μ sym _
  have one (i) : r i=0 ∨ s i=0 := by
    rcases le_total (R i) (C i) with h|h
    · left; simp [r,N,min_eq_left h]
    · right; simp [s,N,min_eq_right h]
  have er (i) : N i+r i=R i := Nat.add_sub_of_le (min_le_left ..)
  have ec (i) : N i+s i=C i := Nat.add_sub_of_le (min_le_right ..)
  have D := CriticalScaling.dimensions M R C a b grow pos rowpos colpos rows cols
  have geom := FiniteVarianceGeometry.exclusion μ sym h₂ σ hσ var
  let j := fun i => N i-1
  have idn (i) : j i+1=N i := by dsimp [j]; have := posN i; omega
  have jgrow : Tendsto j atTop atTop := tendsto_atTop.mpr fun k => by
    filter_upwards [D.grow.eventually_ge_atTop (k+1)] with i hi
    change k+1≤N i at hi
    dsimp [j]; omega
  let η := fun n : ℕ => smooth μ (radius (n+1))
  letI : ∀ n,IsProbabilityMeasure (η n) := fun n => inferInstanceAs (IsProbabilityMeasure (smooth μ _))
  letI : ∀ n,NoAtoms (η n) := fun n => noAtoms μ (radius_pos (Nat.succ_pos n)).ne'
  have score : Tendsto (fun i => boardScoreLaw (ν i) (N i)) atTop (𝓝 normal) := by
    apply ((triangular_fixed_clt η (fun n => symmetric μ sym _)).comp jgrow).congr'
    apply Filter.Eventually.of_forall
    intro i
    exact congrArg (fun n => boardScoreLaw (smooth μ (radius n)) n) (idn i)
  apply RectangularCritical.of_smaller ν σ M R C pos rowpos colpos a b D
  have A := augmented_of_approx ν sy σ N r s posN D.grow (a-min a b) (b-min a b) D.rows D.cols score
  have H := critical_of_augmented ν σ N r s posN one _ _ (A ?_)
  · simpa only [er,ec] using H
  intro ε δ he hd
  have ap := TriangularJoint.approximate_in_probability inverseSquare μ sym h₂ σ hσ var geom ε δ he hd
  filter_upwards [jgrow.eventually ap] with i hi
  change (ActualDeletion.law (smooth μ (radius (j i+1))) (j i+1) (j i+1)).real
    {z | ε < dist (JointGameLimit.decode (scoreMap (smooth μ (radius (j i+1))) (j i+1) z))
      (JointGameLimit.pairStat (j i+1) σ z)}≤δ at hi
  rw [idn i] at hi
  exact hi

end GameUniqueness.RectangularAtomicValue
