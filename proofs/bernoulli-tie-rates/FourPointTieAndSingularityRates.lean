import FourPointMatrixSingularity
import RademacherMatrixSingularity

namespace GameUniqueness.FourLaw
open MeasureTheory Filter Real FairTieBase SymmetricEndpoint
open scoped Topology

theorem power_bound (t : ℝ) (ht : Transcendental ℚ t) : ∀ b : ℝ, SharpTieLower.base (FourCell.cell t)<b → b<1 →
      ∃ C>0, ∀ n, (iidColumns (FourCell.cell t) n).real (TieRates.singular n) ≤ C*b^n := by
    intro b lower hi
    rw [FourCell.base ht] at lower
    have hp : 0 < b := by linarith
    have hs := sq_sqrt hp.le
    have hspos := sqrt_nonneg b
    obtain ⟨C,hC,B⟩ := FairBernoulliInput.sing (sqrt b)
      (by nlinarith) (by nlinarith)
    refine ⟨C^2, sq_pos_of_pos hC, fun n => (FourProbability.singular_bound t ht n).trans ?_⟩
    apply (pow_le_pow_left₀ measureReal_nonneg (B n) 2).trans_eq
    rw [mul_pow,pow_right_comm,hs]

/-- Both limits use the probabilities of events on the actual four-point board. -/
theorem singular_root (t : ℝ) (ht : Transcendental ℚ t) :
    Tendsto (fun n : ℕ => ((iidColumns (FourCell.cell t) n).real (TieRates.singular n))^(1/(n:ℝ)))
      atTop (𝓝 (1/4)) := by
  let μ := FourCell.cell t
  have base : SharpTieLower.base μ = 1/4 := FourCell.base ht
  have nonneg (n : ℕ) : 0 ≤ (iidColumns μ n).real (TieRates.singular n) := measureReal_nonneg
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 2] with n hn
    apply ha.trans_le
    rw [one_div (n:ℝ), le_rpow_inv_iff_of_pos (by norm_num : (0:ℝ) ≤ 1/4)
      (nonneg n) (Nat.cast_pos.mpr (show 0<n by omega)), rpow_natCast]
    simpa only [base] using SharpTieLower.singular_lower μ n hn
  · intro a ha
    obtain ⟨b,hab,hb⟩ := exists_between (lt_min ha (by norm_num : (1/4:ℝ)<1))
    have ba := hb.trans_le (min_le_left ..)
    have b1 := hb.trans_le (min_le_right ..)
    obtain ⟨C,hC,H⟩ := power_bound t ht b (base.trans_lt hab) b1
    have bp : 0<b := by linarith
    have ap := bp.trans ba
    have cv := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg bp.le ap.le)
      ((div_lt_one ap).mpr ba)
    filter_upwards [cv.eventually_lt_const (inv_pos.mpr hC),eventually_gt_atTop (0:ℕ)] with n h hn
    rw [one_div,rpow_inv_lt_iff_of_pos (nonneg n) ap.le (Nat.cast_pos.mpr hn),rpow_natCast]
    apply (H n).trans_lt
    rw [div_pow,lt_inv_comm₀ (by positivity) hC] at h
    rw [inv_div] at h
    exact (lt_div_iff₀ (pow_pos bp n)).mp h

/-- The four-point affine-sign game has sharp tie base 9/16 for every
transcendental evaluation. The only distribution parameter is the evaluation. -/
theorem tie_root (t : ℝ) (ht : Transcendental ℚ t) :
    Tendsto (root (FourCell.cell t)) atTop (𝓝 (9/16)) := by
  have hbase := FourCell.base ht
  have H := tendsto_of_singularity (FourCell.cell t) (FourCell.symmetric t)
    (FourCell.nonzero ht) (by rw [hbase]; norm_num) (by rw [hbase]; norm_num)
  have e : sqrt (1/4:ℝ) = 1/2 :=
    (sq_eq_sq₀ (sqrt_nonneg _) (by norm_num)).mp (by rw [sq_sqrt (by norm_num)]; norm_num)
  simpa only [hbase,TieRates.transformedBase,e,show ((1+(1/2:ℝ))^2/4)=9/16 by norm_num] using H (power_bound t ht)

end GameUniqueness.FourLaw

#print axioms GameUniqueness.FourLaw.tie_root
