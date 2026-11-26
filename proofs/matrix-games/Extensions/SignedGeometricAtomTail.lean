import SignedGeometricPayoffs

namespace GameUniqueness.GeometricLaw
open MeasureTheory Filter Set Real
open scoped ENNReal Topology

/-- Summing the geometric weights from the first atom below threshold gives
at most four times that threshold, even when equality is attained. -/
theorem small_atom_mass (η : ℝ) (hη : 0 < η) :
    1 - law.real (SmallAtoms.heavy law η) ≤ 4*η := by
  classical
  let D := (SmallAtoms.heavy law η)ᶜ
  have meas := SmallAtoms.measurable_heavy law hη.le
  have tend : Tendsto weight atTop (𝓝 0) := by
    unfold weight
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)).const_mul (1/4:ℝ)
  have ex : ∃ k : ℕ, weight k ≤ η := (tend.eventually_le_const hη).exists
  let K := Nat.find ex
  have hs : weight K ≤ η := Nat.find_spec ex
  have miss (j : ℕ) (hj : j<K) : layer j D = 0 := by
    have strict : η < weight j := lt_of_not_ge (Nat.find_min ex hj)
    have w : 0 ≤ weight j := by dsimp [weight]; positivity
    have pos : radius j ∉ D := by
      change ¬ ¬ η < (law {radius j}).toReal
      rw [pos_mass,ENNReal.toReal_ofReal w]
      exact not_not_intro strict
    have neg : -radius j ∉ D := by
      change ¬ ¬ η < (law {-radius j}).toReal
      rw [neg_mass,ENNReal.toReal_ofReal w]
      exact not_not_intro strict
    have hD : MeasurableSet D := meas.compl
    simp only [layer,Measure.smul_apply,Measure.add_apply,Measure.dirac_apply' _ hD,
      indicator_of_not_mem pos, indicator_of_not_mem neg, add_zero, smul_zero]
  have shift := Summable.sum_add_tsum_nat_add' (f:=fun j => layer j D) (k:=K) ENNReal.summable
  have early : ∑ j ∈ Finset.range K, layer j D = 0 :=
    Finset.sum_eq_zero (fun j hj => miss _ (Finset.mem_range.mp hj))
  rw [early,zero_add] at shift
  let w := 2*weight K
  have wp : 0 ≤ w := by dsimp [w,weight]; positivity
  have tail (i : ℕ) : layer (i+K) D ≤ ENNReal.ofReal (w*(1/2)^i) := by
    apply (measure_mono (μ:=layer (i+K)) (subset_univ D)).trans_eq
    have ww : 2*weight (i+K) = w*(1/2)^i := by dsimp [w,weight]; rw [pow_add]; ring
    rw [←ww,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    simp [layer, two_mul, mul_add]
  have bd : law D ≤ ENNReal.ofReal (4*η) := by
    rw [law, Measure.sum_apply _ meas.compl, ←shift]
    apply (ENNReal.tsum_le_tsum tail).trans
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg wp (by positivity))
      (summable_geometric_two.mul_left w),tsum_mul_left,tsum_geometric_two]
    apply ENNReal.ofReal_le_ofReal
    dsimp [w]
    linarith
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top bd
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  calc
    1 - law.real (SmallAtoms.heavy law η) = law.real D := by
      simpa using (measureReal_compl (μ:=law) meas).symm
    _ ≤ _ := h

theorem information_limit_zero :
    Tendsto (fun n : ℕ => (n:ℝ)*(1-law.real (SmallAtoms.heavy law ((SharpTieLower.base law)^n))))
      atTop (𝓝 0) := by
  rw [lower_base]
  have g := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num : (0:ℝ)≤1/6)
    (by norm_num : (1/6:ℝ)<1)).const_mul 4
  apply squeeze_zero (g:=fun n : ℕ => 4*((n:ℝ)*(1/6)^n))
    (fun n => mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr measureReal_le_one))
    (fun n => (mul_le_mul_of_nonneg_left (small_atom_mass _ (pow_pos (by norm_num : (0:ℝ)<1/6) n))
      (Nat.cast_nonneg n)).trans_eq (by ring))
  simpa only [mul_zero,pow_one] using g

end GameUniqueness.GeometricLaw
