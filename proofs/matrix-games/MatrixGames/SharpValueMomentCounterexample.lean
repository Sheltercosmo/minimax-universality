import MatrixGames.ValueMomentTailCriterion
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Variance

/-! A fixed symmetric real law attaining the sharp finite-board moment boundary. -/
namespace GameUniqueness.HeavyTail
open MeasureTheory Set Filter Real
open scoped ENNReal BigOperators Topology

noncomputable def amplitude (k : ℕ) : ℝ := exp ((k : ℝ)^2)
noncomputable def weight (k : ℕ) : ℝ := exp (-3 - (k:ℝ) - 2*(k:ℝ)^2)
noncomputable def layer (k : ℕ) : Measure ℝ :=
  ENNReal.ofReal (weight k) • (Measure.dirac (amplitude k) + Measure.dirac (-amplitude k))
noncomputable def spikes : Measure ℝ := Measure.sum layer
noncomputable def law : Measure ℝ := spikes + (1 - spikes univ) • Measure.dirac 0

private theorem layer_estimate (k : ℕ) :
    2*weight k*(amplitude k)^2 ≤ (1/2 : ℝ)*(1/2)^k := by
  have h₂ : exp (-1) ≤ (1/2:ℝ) := by
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (1:ℝ)]
  have h₄ : exp (-3) ≤ (1/4:ℝ) := by
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (3:ℝ)]
  calc
    _ = (2*exp (-3))*(exp (-1))^k := by
      unfold weight amplitude
      rw [mul_assoc, ← exp_nat_mul, ← exp_add, ← exp_nat_mul, mul_assoc, ← exp_add]
      congr 2
      push_cast
      ring
    _ ≤ _ := mul_le_mul (by linarith) (pow_le_pow_left₀ (exp_pos _).le h₂ k)
      (pow_nonneg (exp_pos _).le _) (by norm_num)

private theorem sum_budget :
    (∑' k : ℕ, ENNReal.ofReal ((1/2 : ℝ)*(1/2)^k)) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_geometric_two.mul_left _),
    tsum_mul_left,tsum_geometric_two]
  norm_num

theorem spikes_le_one : spikes univ ≤ 1 := by
  rw [← sum_budget, spikes, Measure.sum_apply _ MeasurableSet.univ]
  apply ENNReal.tsum_le_tsum
  intro k
  have h : 1 ≤ (amplitude k)^2 := by
    have : 1 ≤ amplitude k := Real.one_le_exp (sq_nonneg _)
    nlinarith
  have w : 0 ≤ weight k := (exp_pos _).le
  have le : 2*weight k ≤ (1/2:ℝ)*(1/2)^k :=
    (le_mul_of_one_le_right (by positivity) h).trans (layer_estimate k)
  have H := ENNReal.ofReal_le_ofReal le
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)] at H
  simpa [layer, mul_comm, two_mul] using H

instance : IsProbabilityMeasure law where
  measure_univ := by
    simp [law, add_tsub_cancel_of_le spikes_le_one]

theorem symmetric : MeasurePreserving (fun x : ℝ => -x) law law := by
  refine ⟨measurable_neg, ?_⟩
  have hs : spikes.map (fun x : ℝ => -x) = spikes := by
    rw [spikes, Measure.map_sum measurable_neg.aemeasurable]
    congr 1
    funext k
    simp [layer, Measure.map_add _ _ measurable_neg, Measure.map_dirac measurable_neg, add_comm]
  simp [law, Measure.map_add _ _ measurable_neg, Measure.map_dirac measurable_neg, hs]

theorem finite_second : Integrable (fun x : ℝ => x^2) law := by
  apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun x => sq_nonneg x)).mp
  suffices h : (∫⁻ x, ENNReal.ofReal (x^2) ∂spikes) ≤ 1 by
    simpa [law, lintegral_add_measure, lintegral_smul_measure] using ne_top_of_le_ne_top ENNReal.one_ne_top h
  rw [← sum_budget,spikes,lintegral_sum_measure]
  apply ENNReal.tsum_le_tsum
  intro k
  have h := ENNReal.ofReal_le_ofReal (layer_estimate k)
  have w : 0 ≤ weight k := (exp_pos _).le
  rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_mul w] at h
  simpa [layer, lintegral_smul_measure, lintegral_add_measure, two_mul, mul_add] using h

private theorem tail_lower (k : ℕ) :
    ENNReal.ofReal (weight k) ≤ law (Ioi (exp ((k:ℝ)^2 - 1))) := by
  let S := Ioi (exp ((k:ℝ)^2 - 1))
  have ha : amplitude k ∈ S := Real.exp_lt_exp.mpr (by linarith)
  have hb : -amplitude k ∉ S := by
    show ¬ exp ((k:ℝ)^2 - 1) < -exp ((k:ℝ)^2)
    linarith [exp_pos ((k:ℝ)^2-1),exp_pos ((k:ℝ)^2)]
  change _ ≤ law S
  calc
    _ = layer k S := by simp [layer, Measure.dirac_apply' _ measurableSet_Ioi,ha,hb]
    _ ≤ spikes S := by
      rw [spikes, Measure.sum_apply _ measurableSet_Ioi]
      exact ENNReal.le_tsum k
    _ ≤ law S := by simp [law]

theorem not_ae_constant (c : ℝ) : ¬ (fun x : ℝ => x) =ᵐ[law] (fun _ => c) := by
  intro h
  obtain ⟨k,hk⟩ := exists_nat_gt (max c 1)
  have h₁ := (le_max_left c 1).trans_lt hk
  have h₂ := (le_max_right c 1).trans_lt hk
  have hval : c ≤ exp ((k:ℝ)^2-1) := by nlinarith [Real.add_one_le_exp ((k:ℝ)^2-1)]
  have hnull := ae_iff.mp h
  have hz : law (Ioi (exp ((k:ℝ)^2-1))) = 0 := by
    apply measure_mono_null _ hnull
    intro x hx
    change x ≠ c
    rintro rfl
    exact (not_lt_of_ge hval) hx
  have hl := tail_lower k
  rw [hz] at hl
  exact (not_le_of_gt ((ENNReal.ofReal_pos.mpr (exp_pos _) : 0 < ENNReal.ofReal (weight k)))) hl

theorem variance_positive : 0 < ProbabilityTheory.variance (fun x : ℝ => x) law := by
  apply ENNReal.toReal_pos
  · exact fun hh => not_ae_constant _ ((ProbabilityTheory.evariance_eq_zero_iff
      measurable_id.aemeasurable).mp hh)
  · exact ProbabilityTheory.evariance_ne_top ((memLp_two_iff_integrable_sq
      measurable_id.aestronglyMeasurable).mpr finite_second)

/-- For this *one fixed* symmetric law, every positive size n and every real
order s > 2n have divergent absolute game-value moment on the iid board. -/
theorem infinite_value_moment {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 2*(n:ℝ) < s) :
    ¬ Integrable (fun b => |boardValue hn b| ^ s) (iidColumns law n) := by
  intro hm
  let ν := iidColumns law n
  letI : IsProbabilityMeasure ν := by
    dsimp [ν,iidColumns]
    letI : ∀ _i : Fin n, IsProbabilityMeasure (Measure.pi fun _ : Fin n => law) :=
      fun _ => Measure.pi.instIsProbabilityMeasure _
    exact Measure.pi.instIsProbabilityMeasure _
  let f := fun b => |boardValue hn b| ^ s
  let m := ∫ b, f b ∂ν
  have hs' : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb (k : ℕ) :
      exp ((s-2*n)*(k:ℝ)^2 - n*k - (s + 3*n)) ≤ m := by
    let t := exp ((k:ℝ)^2 - 1)
    have ht : 0 ≤ t := (exp_pos _).le
    have hsub : (boardValue hn) ⁻¹' Ioi t ⊆ {b | t^s ≤ f b} := by
      intro b hb
      have h : t < boardValue hn b := hb
      exact Real.rpow_le_rpow ht (h.le.trans (le_abs_self _)) hs'
    have hl := (pow_le_pow_left' (tail_lower k) n).trans
      ((iid_boardValue_tail law hn t).1.trans (measure_mono hsub))
    have hl' := ENNReal.toReal_mono (measure_ne_top ν _) hl
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (show 0 ≤ weight k from (exp_pos _).le)] at hl'
    have hm' := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all ν fun b => Real.rpow_nonneg (abs_nonneg (boardValue hn b)) s) hm (t^s)
    calc
      _ = t^s * weight k ^ n := by
        dsimp [t,weight]
        rw [Real.rpow_def_of_pos (exp_pos _), Real.log_exp, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hl' (Real.rpow_nonneg ht s)).trans hm'
  obtain ⟨k,hk⟩ := exists_nat_gt (max (((n:ℝ)+1)/(s-2*n)) (m+s+3*n+1))
  have ht₁ := lt_of_le_of_lt (le_max_left _ _) hk
  have ht₂ := lt_of_le_of_lt (le_max_right _ _) hk
  have hprod := (div_lt_iff₀ (show 0 < s-2*n by linarith)).mp ht₁
  have he := mul_le_mul_of_nonneg_right hprod.le (Nat.cast_nonneg (α := ℝ) k)
  have HH := hb k
  have hl := Real.add_one_le_exp ((s-2*n)*(k:ℝ)^2 - n*k - (s+3*n))
  nlinarith

theorem value_lintegral_eq_top {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 2*(n:ℝ) < s) :
    (∫⁻ b, ENNReal.ofReal (|boardValue hn b| ^ s) ∂iidColumns law n) = ⊤ := by
  by_contra h
  apply infinite_value_moment hn hs
  apply (lintegral_ofReal_ne_top_iff_integrable _ (ae_of_all _ fun b =>
    Real.rpow_nonneg (abs_nonneg (boardValue hn b)) s)).mp h
  have ha := continuous_abs.measurable.comp (measurable_boardValue hn)
  exact ((Real.continuous_rpow_const (show 0 ≤ s by linarith [Nat.cast_nonneg (α := ℝ) n])
    ).measurable.comp ha).aestronglyMeasurable

end GameUniqueness.HeavyTail
