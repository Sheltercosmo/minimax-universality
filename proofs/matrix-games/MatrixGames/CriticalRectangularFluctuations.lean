import MatrixGames.CriticalRectangleNormalization
import MatrixGames.RectangularSmallerSideLimit

/-! The joint support/value CLT in an arbitrary reference size M,
including both positive and negative square-root shifts of the dimensions. -/
namespace GameUniqueness.RectangularCritical
open Filter Real MeasureTheory ProbabilityTheory PoissonBridge RectangularSmallerSide
open CriticalScaling RectangularGaussianTilt
open scoped Topology

/-- Exact change of centering and units for the same rectangular game. -/
theorem change_reference (μ : Measure ℝ) [IsProbabilityMeasure μ] (R C N M : ℕ)
    (hn : 0<N) (hm : 0<M) (σ : ℝ) :
    (pairLaw μ R C N σ).map (continuous_affine (sqrt N/sqrt M)
      (sqrt 2*(((N:ℝ)-M)/sqrt M)) ((M:ℝ)/N)).measurable.aemeasurable = pairLaw μ R C M σ := by
  have pN : (0:ℝ)<N := by exact_mod_cast hn
  have pM : (0:ℝ)<M := by exact_mod_cast hm
  have S₈ : sqrt (8:ℝ)=2*sqrt 2 := by
    rw [show (8:ℝ)=4*2 by norm_num,sqrt_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  apply Subtype.ext
  change ((RectangularDrift.rectLaw μ R C).map (pairState N σ)).map _ =
    (RectangularDrift.rectLaw μ R C).map (pairState M σ)
  rw [Measure.map_map (continuous_affine ..).measurable (measurable_pairState N σ)]
  apply congrArg (fun f => (RectangularDrift.rectLaw μ R C).map f)
  funext z
  apply Prod.ext
  · dsimp only [Function.comp_apply,affine,pairState]
    rw [sqrt_div pN.le,sqrt_div pM.le,S₈]
    field_simp [(sqrt_pos.mpr pN).ne',(sqrt_pos.mpr pM).ne',show sqrt (2:ℝ)≠0 by positivity]
    <;> ring
  · dsimp only [Function.comp_apply,affine,pairState]
    by_cases zσ : σ=0
    · simp [zσ]
    · field_simp [zσ,pN.ne'] <;> ring

private theorem recenter_target (a b c : ℝ) :
    (shiftedTarget (a-c) (b-c)).map
      (continuous_affine 1 (sqrt 2*c) 1).measurable.aemeasurable =
      shiftedTarget a b := by
  apply Subtype.ext
  change (JointGameLimit.target.toMeasure.map (shiftDecoded (a-c) (b-c))).map _ =
    JointGameLimit.target.toMeasure.map (shiftDecoded a b)
  rw [Measure.map_map (continuous_affine ..).measurable (continuous_shiftDecoded ..).measurable]
  apply congrArg (fun f => JointGameLimit.target.toMeasure.map f)
  funext z
  apply Prod.ext <;> dsimp [affine,shiftDecoded] <;> ring

theorem of_smaller (ν : ℕ → Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (σ : ℝ) (M R C : ℕ→ℕ) (pos : ∀ i,0<M i) (pr : ∀ i,0<R i) (pc : ∀ i,0<C i)
    (a b : ℝ) (D : Dimensions M R C a b)
    (weak : Tendsto (fun i => pairLaw (ν i) (R i) (C i) (min (R i) (C i)) σ) atTop
      (𝓝 (shiftedTarget (a-min a b) (b-min a b)))) :
    Tendsto (fun i => pairLaw (ν i) (R i) (C i) (M i) σ) atTop (𝓝 (shiftedTarget a b)) := by
  let N := fun i => min (R i) (C i)
  have posN (i) : 0<N i := lt_min (pr i) (pc i)
  let Q := shiftedTarget (a-min a b) (b-min a b)
  let P := fun i => pairLaw (ν i) (R i) (C i) (N i) σ
  have H := affine_laws P Q weak (RectangularGaussian.eventual_tight P Q weak)
    (fun i => sqrt (N i)/sqrt (M i)) (fun i => sqrt 2*(((N i:ℝ)-M i)/sqrt (M i)))
    (fun i => (M i:ℝ)/N i) 1 (sqrt 2*min a b) 1 D.ratio (D.center.const_mul _) D.inverse
  rw [show Q.map _ = shiftedTarget a b from recenter_target a b (min a b)] at H
  apply H.congr' (.of_forall fun i => ?_)
  exact change_reference (ν i) (R i) (C i) (N i) (M i) (posN i) (pos i) σ

/-- On the original R×C iid board, a support K and the saddle value V
normalized as ((K−M/2)/sqrt(M/8), M V/σ) have the square limiting
product Gaussian shifted by ((a+b)/sqrt(2), π(a−b)/(2sqrt(2))). -/
theorem critical (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2)
    (M R C : ℕ → ℕ) (pos : ∀ i,0<M i) (rowpos : ∀ i,0<R i) (colpos : ∀ i,0<C i)
    (grow : Tendsto M atTop atTop) (a b : ℝ)
    (rows : Tendsto (fun i => ((R i:ℝ)-(M i:ℝ))/sqrt (M i)) atTop (𝓝 a))
    (cols : Tendsto (fun i => ((C i:ℝ)-(M i:ℝ))/sqrt (M i)) atTop (𝓝 b)) :
    Tendsto (fun i => pairLaw μ (R i) (C i) (M i) σ) atTop (𝓝 (shiftedTarget a b)) := by
  let N := fun i => min (R i) (C i)
  let r := fun i => R i-N i
  let s := fun i => C i-N i
  have posN (i) : 0<N i := lt_min (rowpos i) (colpos i)
  have one (i) : r i=0 ∨ s i=0 := by
    rcases le_total (R i) (C i) with h|h
    · left; simp [r,N,min_eq_left h]
    · right; simp [s,N,min_eq_right h]
  have er (i) : N i+r i=R i := Nat.add_sub_of_le (min_le_left ..)
  have ec (i) : N i+s i=C i := Nat.add_sub_of_le (min_le_right ..)
  have D := dimensions M R C a b grow pos rowpos colpos rows cols
  let Q := shiftedTarget (a-min a b) (b-min a b)
  let P := fun i => pairLaw μ (R i) (C i) (N i) σ
  have weak : Tendsto P atTop (𝓝 Q) := by
    have H := RectangularSmallerSide.critical μ sym h₂ σ hσ var N r s posN D.grow one
      (a-min a b) (b-min a b) D.rows D.cols
    simpa only [er,ec] using H
  exact of_smaller (fun _ => μ) σ M R C pos rowpos colpos a b D weak

end GameUniqueness.RectangularCritical
