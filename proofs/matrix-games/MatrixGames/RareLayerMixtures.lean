import MatrixGames.SharpValueMomentCounterexample
import MatrixGames.TightConstraintsUnderSmoothing

/-! One categorical rare layer per entry, with a geometric mixture budget. -/
namespace GameUniqueness.SlowRateMixture
open MeasureTheory Set Real
open scoped ENNReal BigOperators Classical

/-- Unused or invalid prefix arguments receive a valid group. The actual schedule
always lies in (0,1] and is unaffected. -/
noncomputable def prob (x : ℝ) := if 0<x ∧ x≤1 then x else 1
theorem valid (x : ℝ) : 0<prob x ∧ prob x≤1 := by unfold prob; split <;> simp_all
private noncomputable def amp (x : ℝ) := sqrt ((1/2)/(prob x))
private theorem amp_sq (x : ℝ) : amp x ^2 = (1/2)/(prob x) :=
  sq_sqrt (div_nonneg (by norm_num) (valid x).1.le)

private noncomputable def cell (x : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1-prob x) • Measure.dirac 0 +
    ENNReal.ofReal (prob x/2) • (Measure.dirac (amp x)+Measure.dirac (-amp x))

private instance (x : ℝ) : IsProbabilityMeasure (cell x) where
  measure_univ := by
    obtain ⟨hp,hp'⟩ := valid x
    simp only [cell,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,
      mul_add,←ENNReal.ofReal_add (by positivity : 0≤prob x/2) (by positivity : 0≤prob x/2)]
    rw [←ENNReal.ofReal_add (by linarith : 0≤1-prob x) (by positivity)]
    convert ENNReal.ofReal_one using 1
    congr 1; ring

private theorem sym_cell (x : ℝ) : (cell x).map (fun z => -z) = cell x := by
  simp [cell,Measure.map_add _ _ measurable_neg,Measure.map_dirac measurable_neg,add_comm]

private theorem cell_nonzero (x : ℝ) : cell x {t | t ≠ 0} ≤ ENNReal.ofReal (prob x) := by
  have hp := (valid x).1
  have hA : 0<amp x := sqrt_pos.mpr (div_pos (by norm_num) hp)
  simp [cell,Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply',
    hA.ne',ne_of_lt (neg_lt_zero.mpr hA),mul_add,← ENNReal.ofReal_add (by positivity : 0≤prob x/2) (by positivity : 0≤prob x/2),
    show prob x/2+prob x/2=prob x by ring]

private theorem cell_second (x : ℝ) :
    (∫⁻ t, ENNReal.ofReal (t^2) ∂cell x) = ENNReal.ofReal (1/2) := by
  have hp := (valid x).1
  simp only [cell,lintegral_add_measure,lintegral_smul_measure,lintegral_dirac,zero_pow,
    OfNat.zero_ne_ofNat,not_false_eq_true,ENNReal.ofReal_zero,mul_zero,zero_add,neg_sq]
  norm_num only [smul_eq_mul,zero_pow,OfNat.ofNat_ne_zero,ENNReal.ofReal_zero,mul_zero,zero_add]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [amp_sq]
  field_simp
  ring

private noncomputable def weight (j : ℕ) := (1/2:ℝ)*(1/2:ℝ)^j
private theorem weight_nonneg (j : ℕ) : 0≤weight j := by unfold weight; positivity
private theorem weight_le (j : ℕ) : weight j≤1 := by
  have h : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  dsimp [weight]; linarith

private theorem weight_sum : (∑' j, ENNReal.ofReal (weight j))=1 := by
  have hs : Summable weight := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)).mul_left (1/2)
  rw [←ENNReal.ofReal_tsum_of_nonneg weight_nonneg hs]
  unfold weight
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private noncomputable def mix {T : Type*} [MeasurableSpace T] (f : ℕ→Measure T) :=
  Measure.sum (fun j => ENNReal.ofReal (weight j) • f j)

private instance {T : Type*} [MeasurableSpace T] (f : ℕ→Measure T) [∀ j, IsProbabilityMeasure (f j)] :
    IsProbabilityMeasure (mix f) where
  measure_univ := by simpa [mix,Measure.sum_apply _ MeasurableSet.univ] using weight_sum

noncomputable def law (p : ℕ→ℝ) (keep : ℕ→Bool) : Measure ℝ :=
  mix (fun j => if keep j then cell (p j) else Measure.dirac 0)

instance (p : ℕ→ℝ) (keep : ℕ→Bool) : IsProbabilityMeasure (law p keep) := by
  letI (j : ℕ) : IsProbabilityMeasure (if keep j then cell (p j) else Measure.dirac 0) := by split <;> infer_instance
  unfold law; infer_instance

theorem symmetric (p : ℕ→ℝ) (keep : ℕ→Bool) :
    MeasurePreserving (fun x:ℝ => -x) (law p keep) (law p keep) := by
  refine ⟨measurable_neg,?_⟩
  rw [law,mix,Measure.map_sum measurable_neg.aemeasurable]
  congr 1; funext j
  cases h : keep j <;> simp [h,Measure.map_dirac measurable_neg,sym_cell]

private theorem second_lintegral (p : ℕ→ℝ) (keep : ℕ→Bool) :
    ∫⁻ x, ENNReal.ofReal (x^2) ∂law p keep =
      ∑' j, ENNReal.ofReal (weight j) * (if keep j then ENNReal.ofReal (1/2) else 0) := by
  rw [law,mix,lintegral_sum_measure]
  apply tsum_congr
  intro j
  cases h : keep j <;> simp [h,lintegral_smul_measure,cell_second]

theorem square_integrable (p : ℕ→ℝ) (keep : ℕ→Bool) : Integrable (fun x:ℝ => x^2) (law p keep) := by
  apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ (fun x:ℝ => sq_nonneg x))).mp
  rw [second_lintegral]
  apply ne_top_of_le_ne_top (b:=1) (by simp)
  rw [←weight_sum]
  apply ENNReal.tsum_le_tsum
  intro j
  apply mul_le_of_le_one_right'
  cases keep j <;> norm_num

private theorem expectation {μ : Measure ℝ} (h : Integrable (fun x:ℝ => x^2) μ) :
    (∫ x:ℝ,x^2 ∂μ) = (∫⁻ x, ENNReal.ofReal (x^2) ∂μ).toReal :=
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x:ℝ => sq_nonneg x)) h.aestronglyMeasurable

theorem full_second (p : ℕ→ℝ) : (∫ x:ℝ,x^2 ∂law p (fun _ => true)) = 1/2 := by
  rw [expectation (square_integrable ..),second_lintegral]
  simp [ENNReal.tsum_mul_right,weight_sum]

def before (k j : ℕ) : Bool := decide (j<k)

theorem prefix_second (p : ℕ→ℝ) (k : ℕ) :
    (∫ x:ℝ,x^2 ∂law p (before k)) = (1-(1/2:ℝ)^k)/2 := by
  rw [expectation (square_integrable ..), second_lintegral]
  have he : ∀ j, ENNReal.ofReal (weight j) * (if before k j then ENNReal.ofReal (1/2) else 0) =
      if j∈Finset.range k then ENNReal.ofReal (weight j*(1/2)) else 0 := by
    intro j; by_cases h : j<k <;> simp [before,h,ENNReal.ofReal_mul (weight_nonneg j)]
  simp_rw [he]
  rw [tsum_eq_sum (s:=Finset.range k) (fun j hj => by simp [hj])]
  rw [Finset.sum_congr rfl (fun j hj => if_pos hj),←ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (weight_nonneg j) (by norm_num))]
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ => mul_nonneg (weight_nonneg j) (by norm_num))]
  clear he
  induction k with
  | zero => norm_num
  | succ k ih => rw [Finset.sum_range_succ,ih,pow_succ]; unfold weight; ring

private def pair (keep : Bool) (x : ℝ) : ℝ × ℝ := (x,if keep then x else 0)

private theorem pair_meas (keep : Bool) : Measurable (pair keep) := by
  cases keep
  · exact measurable_id.prodMk measurable_const
  · exact measurable_id.prodMk measurable_id

private noncomputable def coupled (p : ℕ→ℝ) (k : ℕ) :=
  mix (fun j => (cell (p j)).map (pair (before k j)))

private instance (p : ℕ→ℝ) (k : ℕ) : IsProbabilityMeasure (coupled p k) := by
  letI (j : ℕ) : IsProbabilityMeasure ((cell (p j)).map (pair (before k j))) :=
    isProbabilityMeasure_map (pair_meas _).aemeasurable
  unfold coupled; infer_instance

private theorem fst_pres (p : ℕ→ℝ) (k : ℕ) :
    MeasurePreserving Prod.fst (coupled p k) (law p (fun _ => true)) := by
  refine ⟨measurable_fst,?_⟩
  rw [coupled,law,mix,mix,Measure.map_sum measurable_fst.aemeasurable]
  congr 1; funext j
  simp only [Measure.map_smul,Measure.map_map measurable_fst (pair_meas _),if_true]
  exact congrArg _ (Measure.map_id (μ:=cell (p j)))

private theorem snd_pres (p : ℕ→ℝ) (k : ℕ) :
    MeasurePreserving Prod.snd (coupled p k) (law p (before k)) := by
  refine ⟨measurable_snd,?_⟩
  rw [coupled,law,mix,mix,Measure.map_sum measurable_snd.aemeasurable]
  congr 1; funext j
  simp only [Measure.map_smul,Measure.map_map measurable_snd (pair_meas _)]
  cases h : before k j <;> simp [pair,Function.comp_def,Measure.map_const]

private theorem tail_eq (cost : ℕ→ℝ≥0∞) (k : ℕ) (hz : ∀ j<k, cost j=0) :
    (∑' j, cost j) = ∑' j, cost (j+k) := by
  have h := (ENNReal.summable (f:=fun j=> cost (j+k))).sum_add_tsum_nat_add'
  have zero : ∑ j ∈ Finset.range k, cost j = 0 :=
    Finset.sum_eq_zero (fun j hj => hz j (Finset.mem_range.mp hj))
  simpa only [zero,zero_add] using h.symm

theorem coupling (p : ℕ→ℝ) (k : ℕ) (hp : ∀ j, 0<p j ∧ p j≤1) (hs : Summable p) :
    ∃ P : Measure (ℝ×ℝ), IsProbabilityMeasure P ∧
      MeasurePreserving Prod.fst P (law p (fun _ => true)) ∧
      MeasurePreserving Prod.snd P (law p (before k)) ∧
      P.real {z | z.1≠z.2} ≤ ∑' j : ℕ, p (k+j) := by
  refine ⟨coupled p k,inferInstance,fst_pres p k,snd_pres p k,?_⟩
  let D := {z : ℝ × ℝ | z.1≠z.2}
  have md : MeasurableSet D := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  let cost := fun j => ENNReal.ofReal (weight j) * (cell (p j)).map (pair (before k j)) D
  have he : coupled p k D = ∑' j : ℕ, cost j := by
    simp [coupled,mix,Measure.sum_apply _ md,cost,Measure.smul_apply,smul_eq_mul]
  have hZ (j : ℕ) (hj : j<k) : cost j=0 := by
    dsimp only [cost]
    simp [before,hj,Measure.map_apply (pair_meas _) md,D,pair]
  have hC (j : ℕ) (hj : k≤j) : cost j≤ENNReal.ofReal (p j) := by
    dsimp only [cost]
    rw [Measure.map_apply (pair_meas _) md]
    have heq : pair (before k j) ⁻¹' D = {t : ℝ | t≠0} := by ext; simp [D,pair,before,not_lt.mpr hj]
    rw [heq]
    have hW : ENNReal.ofReal (weight j)≤1 := by simpa using ENNReal.ofReal_le_ofReal (weight_le j)
    apply (mul_le_of_le_one_left' hW).trans
    simpa [prob,hp j] using cell_nonzero (p j)
  have hbound : coupled p k D ≤ ∑' j : ℕ, ENNReal.ofReal (p (k+j)) := by
    calc
      _ = ∑' j, cost (j+k) := he.trans (tail_eq cost k hZ)
      _ ≤ _ := ?_
    apply ENNReal.tsum_le_tsum
    intro j
    simpa [Nat.add_comm] using hC (k+j) (by omega)
  have hsum : Summable (fun j : ℕ => p (k+j)) := by
    simpa only [Nat.add_comm k] using (summable_nat_add_iff k).2 hs
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun j => (hp (k+j)).1.le) hsum] at hbound
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rwa [ENNReal.toReal_ofReal (tsum_nonneg (fun j => (hp (k+j)).1.le))] at h

/-- Entries before k depend only on the chronological prefix. -/
theorem prefix_congr (p q : ℕ→ℝ) (k : ℕ) (h : ∀ j<k, p j=q j) :
    law p (before k) = law q (before k) := by
  unfold law
  congr 1
  funext j
  by_cases hj : j<k <;> simp [before,hj,h j]

end GameUniqueness.SlowRateMixture
