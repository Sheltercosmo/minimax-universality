import MatrixGames.TriangularValueMomentBounds
import MatrixGames.TriangularValueTails

/-! An end-to-end value moment and standard deviation theorem for the
unperturbed boards of a general mean-square converging atomless triangular array. -/
namespace GameUniqueness.TriangularValueMoments
open MeasureTheory ProbabilityTheory Filter Real Set ActualSupport ActualDeletion JointGameLimit TriangularMomentBound
open scoped Topology

private theorem marginal (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (σ : ℝ) :
    (pairLaw μ (n+1) σ).map continuous_snd.measurable.aemeasurable=valueLaw μ 0 σ n := by
  let N := n+1
  let e := fun (b : TriangularMomentBound.Board n) (z : Fin N×Fin N) => b z.2 z.1
  have pres : MeasurePreserving e (iidColumns μ N) (law μ N N) :=
    (iidColumns_flatten μ N).comp (iidColumns_transpose μ N)
  have val (b : TriangularMomentBound.Board n) : ScoreInversion.scaledValue (e b)=raw n b := by
    obtain ⟨p,q,hp,hq⟩ := boardValue_spec (Nat.succ_pos n) b
    unfold ScoreInversion.scaledValue raw
    congr 1
    exact saddle_value_unique (Selector.optimal (readBoard (e b))).1 (Selector.optimal _).2 hp hq
  apply Subtype.ext
  change Measure.map Prod.snd ((law μ N N).map (pairStat N σ)) = _
  rw [Measure.map_map measurable_snd (pairStat_measurable _ _),←pres.map_eq,
    Measure.map_map (measurable_snd.comp (pairStat_measurable _ _)) pres.measurable]
  apply congrArg (fun f => Measure.map f (iidColumns μ N))
  funext b
  change ScoreInversion.scaledValue (e b)/σ=(N:ℝ)*(boardValue (Nat.succ_pos n) b-0)/σ
  rw [val,sub_zero]; rfl

theorem moments (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ν : ℕ → Measure ℝ) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,NoAtoms (ν n)]
    (σ : ℝ) (h : TriangularTransfer.Model μ ν σ) (s : ℝ) (hs : 0<s) :
    Tendsto (fun n : ℕ => ∫ b, |raw n b/σ|^s ∂iidColumns (ν n) (n+1)) atTop
      (𝓝 ((π/2)^s*∫ x : ℝ, |x|^s ∂(stdGaussian : Measure ℝ))) := by
  let r := s*2
  have hr : 0<r := mul_pos hs (by norm_num)
  let laws := fun n => valueLaw (ν n) 0 σ n
  have weak : Tendsto laws atTop (𝓝 targetValueLaw) := by
    have H := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (TriangularUniversality.joint μ ν σ h) continuous_snd
    have tr : target.map continuous_snd.measurable.aemeasurable = targetValueLaw := by
      apply Subtype.ext
      change Measure.map Prod.snd ((gaussianReal 0 1).prod _) = _
      simp
    rw [tr] at H
    exact H.congr' (.of_forall fun n => marginal (ν n) n σ)
  obtain ⟨T⟩ := TriangularTail.bounds μ ν σ h
  obtain ⟨D,hD,entries⟩ := entry_bound μ ν σ h
  obtain ⟨M,bd⟩ := bounded_moment ν D hD entries T.exceptional T.measurable T.C T.c T.K T.a
    T.c_pos T.K_nonneg T.a_pos T.rare T.tail r hr
  have eq (x : ℝ) : (|x|^s)^2=|x|^r := by rw [rpow_mul (abs_nonneg _),rpow_two]
  have norm (x : ℝ) : |x/σ|^r=|x|^r/σ^r := by rw [abs_div,abs_of_pos h.positive,div_rpow (abs_nonneg _) h.positive.le]
  have cs (t : ℝ) (ht : 0≤t) : Continuous (fun x : ℝ => |x|^t) := (continuous_rpow_const ht).comp continuous_abs
  have image (n : ℕ) : (laws n : Measure ℝ)=(iidColumns (ν n) (n+1)).map (fun b => raw n b/σ) := by
    simp only [laws,valueLaw,ProbabilityMeasure.toMeasure_map,sub_zero]; rfl
  have targetInt : Integrable (fun x : ℝ => (|x|^s)^2) (targetValueLaw : Measure ℝ) := by
    simp only [eq]
    rw [targetValueLaw,ProbabilityMeasure.toMeasure_map,integrable_map_measure (cs r hr.le).aestronglyMeasurable (measurable_const_mul _).aemeasurable]
    have coeff (x : ℝ) : |(π/2)*x|^r=(π/2)^r*|x|^r := by rw [abs_mul,abs_of_pos (half_pos pi_pos),mul_rpow (half_pos pi_pos).le (abs_nonneg _)]
    simpa only [Function.comp_def,coeff] using (gaussian_moment_integrable hr.le).const_mul ((π/2)^r)
  have H := Moments.fixed_abs_moment s hs laws targetValueLaw weak (M/σ^r) targetInt (by
    filter_upwards [bd] with n hn
    rw [image]
    simp only [eq,integrable_map_measure (cs r hr.le).aestronglyMeasurable ((raw_meas n).div_const σ).aemeasurable,
      integral_map ((raw_meas n).div_const σ).aemeasurable (cs r hr.le).aestronglyMeasurable,
      Function.comp_def,norm,integral_div]
    exact ⟨hn.1.div_const _,div_le_div_of_nonneg_right hn.2 (rpow_nonneg h.positive.le _)⟩)
  rw [target_abs_moment hs] at H
  simpa only [image,integral_map ((raw_meas _).div_const σ).aemeasurable (cs s hs.le).aestronglyMeasurable] using H

theorem sd (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ν : ℕ → Measure ℝ) [∀ n,IsProbabilityMeasure (ν n)] [∀ n,NoAtoms (ν n)]
    (σ : ℝ) (h : TriangularTransfer.Model μ ν σ) :
    Tendsto (fun n : ℕ => (n+1:ℕ)*sqrt (variance (boardValue (Nat.succ_pos n)) (iidColumns (ν n) (n+1)))/σ)
      atTop (𝓝 (π/2)) := by
  have g : (∫ x : ℝ,x^2 ∂(stdGaussian : Measure ℝ))=1 := GaussianBridge.gaussian_second.2
  have m := moments μ ν σ h 2 (by norm_num)
  simp only [rpow_two,sq_abs,g,mul_one,raw] at m
  have H := m.sqrt
  rw [sqrt_sq (by positivity)] at H
  apply H.congr' (.of_forall fun n => ?_)
  dsimp only [Function.comp_def]
  rw [variance_eq_integral (measurable_boardValue _).aemeasurable,
    FluctuationMoments.mean_value_zero (ν n) (h.symmetricRows n)]
  simp only [sub_zero]
  simp_rw [div_pow,mul_pow,div_eq_mul_inv,mul_right_comm _ _ (σ^2)⁻¹,integral_const_mul]
  rw [sqrt_mul (by positivity),sqrt_mul (sq_nonneg _),sqrt_inv,sqrt_sq (Nat.cast_nonneg _),sqrt_sq h.positive.le]
  ring

end GameUniqueness.TriangularValueMoments
