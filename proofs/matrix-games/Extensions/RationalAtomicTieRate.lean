import SmallAtomRateCriterion
import Mathlib.Data.Nat.Pairing

/-! A bounded rational atomic payoff with information tails supported on
very large finite layers. No transcendence of the atom locations is used. -/
namespace GameUniqueness.HighInformationExample
open MeasureTheory Set Filter Real
open scoped BigOperators Topology ENNReal

def size (k : ℕ) : ℕ := 2^((4^(k+1))^2)

private theorem size_pos (k : ℕ) : 0<size k := pow_pos (by decide) _

noncomputable def value (k i : ℕ) : ℝ := ((Nat.pair k i : ℝ)+1)⁻¹

private theorem value_pos (k i : ℕ) : 0<value k i := by unfold value; positivity

private theorem value_inj {k l i j : ℕ} : value k i=value l j ↔ k=l ∧ i=j := by
  unfold value
  simp [Nat.pair_eq_pair]

noncomputable def mass (k : ℕ) : ℝ := (1/4)*(1/2)^k
noncomputable def weight (k : ℕ) : ℝ := mass k / (2*(size k:ℝ))
noncomputable def layer (k : ℕ) : Measure ℝ :=
  ENNReal.ofReal (weight k) • Measure.sum (fun j : Fin (size k) =>
    Measure.dirac (value k j.val) + Measure.dirac (-value k j.val))
noncomputable def spikes := Measure.sum layer
noncomputable def law := (2:ℝ≥0∞)⁻¹ • Measure.dirac (0:ℝ) + spikes

private theorem layer_apply (k : ℕ) (S : Set ℝ) (hS : MeasurableSet S)
    (h : ∀ j : Fin (size k), value k j ∈ S ∧ -value k j ∈ S) :
    layer k S=ENNReal.ofReal (mass k) := by
  classical
  have sz : (0:ℝ)<size k := by exact_mod_cast size_pos k
  simp only [layer, Measure.smul_apply, Measure.sum_apply _ hS, Measure.add_apply,
    Measure.dirac_apply' _ hS,Set.indicator_of_mem (h _).1,Set.indicator_of_mem (h _).2,
    Pi.one_apply, tsum_fintype, Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,smul_eq_mul]
  have eqn : weight k*((size k:ℝ)*(1+1))=mass k := by
    calc
      _ = (mass k/(2*(size k:ℝ)))*(2*(size k:ℝ)) := by unfold weight; congr 1; ring
      _ = _ := div_mul_cancel₀ _ (by positivity)
  rw [←eqn, ENNReal.ofReal_mul (by dsimp [weight,mass]; positivity)]
  congr 1
  norm_num [ENNReal.ofReal_mul (Nat.cast_nonneg _)]

private theorem layer_zero (k : ℕ) : layer k {0}=0 := by
  simp [layer, Measure.sum_apply,Measure.add_apply,Measure.dirac_apply' _ (measurableSet_singleton _),
    (value_pos k _).ne', (value_pos k _).ne, Set.indicator_apply]

private theorem budget : spikes univ = (2:ℝ≥0∞)⁻¹ := by
  rw [spikes,Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [layer_apply _ _ MeasurableSet.univ (fun _ => ⟨mem_univ _,mem_univ _⟩)]
  unfold mass
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    (summable_geometric_two.mul_left (1/4:ℝ)),tsum_mul_left,tsum_geometric_two]
  norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]

instance : IsProbabilityMeasure law where
  measure_univ := by simp [law,budget]; simpa using ENNReal.add_halves (1:ℝ≥0∞)

theorem zero_mass : law {0}=(2:ℝ≥0∞)⁻¹ := by
  simp [law,spikes,Measure.sum_apply,layer_zero]

theorem symmetric : MeasurePreserving (fun x : ℝ => -x) law law := by
  refine ⟨measurable_neg,?_⟩
  have m (k : ℕ) : (layer k).map (fun x => -x)=layer k := by
    unfold layer
    rw [Measure.map_smul,Measure.map_sum measurable_neg.aemeasurable]
    simp [Measure.map_add _ _ measurable_neg, Measure.map_dirac measurable_neg, add_comm]
  simp [law,spikes,Measure.map_sum measurable_neg.aemeasurable,Measure.map_smul,
    Measure.map_add _ _ measurable_neg,Measure.map_dirac measurable_neg,m]

private theorem spike_at (k : ℕ) (i : Fin (size k)) :
    law {value k i} = ENNReal.ofReal (weight k) := by
  classical
  have neg (l : ℕ) (j : Fin (size l)) : -value l j ≠ value k i := by linarith [value_pos l j,value_pos k i]
  have diff (l : ℕ) (h : l≠k) : layer l {value k i}=0 := by
    simp [layer,Measure.sum_apply,Measure.dirac_apply' _ (measurableSet_singleton _),
      value_inj,h,neg,Set.indicator_apply]
  have same : layer k {value k i}=ENNReal.ofReal (weight k) := by
    simp [layer,Measure.sum_apply,Measure.dirac_apply' _ (measurableSet_singleton _),
      value_inj,neg,Set.indicator_apply,tsum_fintype,Fin.val_inj]
  have hv := (value_pos k i).ne
  simpa [law,spikes,Measure.sum_apply,Measure.dirac_apply' _ (measurableSet_singleton _),
    hv,Set.indicator_apply,tsum_eq_single k diff] using same

private theorem spike_minus (k : ℕ) (i : Fin (size k)) :
    law {-value k i} = ENNReal.ofReal (weight k) := by
  have H := symmetric.measure_preimage (measurableSet_singleton (value k i)).nullMeasurableSet
  have eqn : (fun x:ℝ => -x) ⁻¹' {value k i} = {-value k i} := by ext x; simp [neg_eq_iff_eq_neg]
  exact (congrArg law eqn).symm.trans (H.trans (spike_at k i))

private theorem wt_le (k : ℕ) : weight k ≤ (1/2:ℝ)^((4^(k+1):ℕ)^2) := by
  have sz : (0:ℝ)<size k := by exact_mod_cast size_pos k
  have m : mass k ≤ 1 := by
    have := pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) (n:=k)
    dsimp [mass]; linarith
  calc
    _ ≤ 1/(size k:ℝ) := (div_le_div_iff₀ (by positivity) sz).mpr (by nlinarith [mul_le_mul_of_nonneg_right m sz.le])
    _ = _ := by simp [size,one_div,inv_pow]

private theorem one_layer (k : ℕ) {η : ℝ} (hη : 0≤η) (small : weight k ≤ η) :
    mass k ≤ 1-law.real {x | η<law.real {x}} := by
  let B := {x | η < law.real {x}}
  have hm : MeasurableSet B := Set.Countable.measurableSet ((AtomicBridge.atomSet_countable law).mono
      (fun x hx => (ENNReal.toReal_pos_iff.mp (hη.trans_lt hx)).1))
  have w : 0≤weight k := by dsimp [weight,mass]; positivity
  have incl (i : Fin (size k)) : value k i ∈ Bᶜ ∧ -value k i ∈ Bᶜ := by
    change ¬ η < (law {value k i}).toReal ∧ ¬ η < (law {-value k i}).toReal
    rw [spike_at,spike_minus,ENNReal.toReal_ofReal w]; exact ⟨not_lt.mpr small,not_lt.mpr small⟩
  have low : ENNReal.ofReal (mass k) ≤ law Bᶜ := by
    rw [←layer_apply k _ hm.compl incl]
    calc
      _ ≤ spikes Bᶜ := by rw [spikes,Measure.sum_apply _ hm.compl]; exact ENNReal.le_tsum k
      _ ≤ _ := by simp [law]
  have H := ENNReal.toReal_mono (measure_ne_top law Bᶜ) low
  rw [ENNReal.toReal_ofReal (by dsimp [mass]; positivity)] at H
  change mass k ≤ law.real Bᶜ at H
  simpa [measureReal_compl hm] using H

/-- All fixed exponential thresholds leave total small-atom mass much larger than 1/n. -/
theorem tail (b : ℝ) (hb : 0<b) :
    Tendsto (fun n : ℕ => (n:ℝ)*(1-law.real {x | b^n < law.real {x}})) atTop atTop := by
  obtain ⟨d,hd⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)).eventually_lt_const hb).exists
  have lg : Tendsto (Nat.log 4) atTop atTop := tendsto_atTop.mpr fun a => by
    filter_upwards [eventually_ge_atTop (4^a:ℕ)] with n hn
    exact (Nat.log_pow (b:=4) (by decide) a) ▸ Nat.log_mono_right hn
  apply tendsto_atTop_mono' _ _ ((show Tendsto (fun n : ℕ => (2:ℝ)^(Nat.log 4 n)/4) atTop atTop from
    (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp lg).atTop_div_const (by norm_num : (0:ℝ)<4))))
  filter_upwards [eventually_ge_atTop d,eventually_gt_atTop (0:ℕ)] with n hn pos
  let k := Nat.log 4 n
  have upper : n < 4^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1<4) n
  have ex : d*n ≤ (4^(k+1))^2 := by
    simpa [pow_two] using Nat.mul_le_mul (hn.trans upper.le) upper.le
  have ww : weight k ≤ b^n := by
    calc
      _ ≤ _ := wt_le k
      _ ≤ (1/2:ℝ)^(d*n) := pow_le_pow_of_le_one (by norm_num) (by norm_num) ex
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hd.le n
  have h := one_layer k (pow_nonneg hb.le n) ww
  have lo : (4:ℝ)^k ≤ n := by exact_mod_cast Nat.pow_log_le_self 4 pos.ne'
  calc
    _ = (4:ℝ)^k*mass k := by
      change (2:ℝ)^k/4=_
      rw [mass,show (4:ℝ)^k=2^k*2^k by rw [←mul_pow]; norm_num]
      have cancel : (2:ℝ)^k*(1/2)^k=1 := by rw [←mul_pow]; norm_num
      calc
        _ = (2:ℝ)^k*(1/4)*(2^k*(1/2)^k) := by rw [cancel]; ring
        _ = _ := by ring
    _ ≤ _ := mul_le_mul lo h (by dsimp [mass]; positivity) (Nat.cast_nonneg n)


theorem nonzero : law ≠ Measure.dirac 0 := by
  intro eqn
  have low := zero_mass
  rw [eqn,Measure.dirac_apply' _ (measurableSet_singleton _)] at low
  norm_num at low
  have hr := congrArg ENNReal.toReal low
  norm_num at hr

theorem base : SharpTieLower.base law = 1/2 := by
  have ceiling := (RectangularDefect.symmetric_atom_ceiling law symmetric nonzero).2
  have h (x : ℝ) : law {x} ≤ (2:ℝ≥0∞)⁻¹ := by simpa [zero_mass,one_div] using ceiling x
  have E : MeasurableSet {z : ℝ×ℝ | z.1=z.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have up : (law.prod law) {z : ℝ×ℝ | z.1=z.2} ≤ (2:ℝ≥0∞)⁻¹ := by
    apply fresh_test_le law law E
    intro x
    convert h x using 1
    congr 1; ext y; exact eq_comm
  have q := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (by norm_num : (2:ℝ≥0∞)≠0)) up
  unfold SharpTieLower.base SharpTieLower.collision
  change max ((law {0}).toReal) _ = _
  rw [zero_mass,ENNReal.toReal_inv,ENNReal.toReal_ofNat,max_eq_left (by simpa using q)]
  norm_num

/-- A countable rational support lies inside the closed unit interval [-1,1]. -/
theorem rational_bounded : ∀ᵐ x ∂law, (∃ r : ℚ, (r:ℝ)=x) ∧ |x|≤1 := by
  let S := (Set.range ((↑) : ℚ→ℝ)) ∩ {x : ℝ | |x|≤1}
  have hS : MeasurableSet S := (Set.countable_range _).measurableSet.inter
    (measurableSet_le continuous_abs.measurable measurable_const)
  have hz : (0:ℝ)∈S := ⟨⟨0, by norm_num⟩, by norm_num⟩
  have vals (k j : ℕ) : value k j ∈ S ∧ -value k j ∈ S := by
    have rr : (↑(((Nat.pair k j:ℚ)+1)⁻¹):ℝ)=value k j := by simp [value]
    have val : value k j ≤ 1 := by
      unfold value
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (Nat.pair k j)])
    exact ⟨⟨⟨_,rr⟩,by change |value k j|≤1; rwa [abs_of_pos (value_pos k j)]⟩,
      ⟨⟨-(((Nat.pair k j:ℚ)+1)⁻¹),by simp [value]⟩,
        by change |-value k j|≤1; rwa [abs_neg,abs_of_pos (value_pos k j)]⟩⟩
  change ∀ᵐ x ∂law, x ∈ S
  rw [ae_iff]
  change law Sᶜ=0
  simp [law,spikes,layer,Measure.sum_apply _ hS.compl,Measure.dirac_apply' _ hS.compl,
    Set.indicator_apply,hz,(vals _ _).1,(vals _ _).2]

theorem infinite_atoms : (AtomicBridge.atomSet law).Infinite := by
  apply Set.infinite_of_injective_forall_mem (f:=fun k : ℕ => value k 0)
    (fun _ _ h => (value_inj.mp h).1)
  intro k
  change 0 < law {value k 0}
  have H := spike_at k ⟨0,size_pos k⟩
  change law {value k 0} = ENNReal.ofReal (weight k) at H
  rw [H,ENNReal.ofReal_pos]
  dsimp [weight,mass]; have := size_pos k; positivity

theorem finite_second : Integrable (fun x : ℝ => x^2) law := by
  apply (integrable_const (μ:=law) (1:ℝ)).mono' (by fun_prop)
  filter_upwards [rational_bounded] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs,one_pow] using (pow_le_pow_left₀ (abs_nonneg x) hx.2 2)

/-- Both rates of the actual bounded rational game, without an external random-matrix input. -/
theorem exact_rates :
    Tendsto (RootRate.nth (SharpTieConverse.singular law)) atTop (𝓝 (1/2)) ∧
    Tendsto (FairTieBase.root law) atTop (𝓝 ((3+2*sqrt 2)/8)) := by
  have a : 0<SharpTieLower.base law := by rw [base]; norm_num
  have h := InformationLaw.sharp law symmetric nonzero a (by rw [base]; norm_num)
    (tail _ a)
  rw [base] at h
  have shape := FairTieBase.fair_transform
  rw [FairTieBase.fair_base] at shape
  rwa [shape] at h


end GameUniqueness.HighInformationExample
