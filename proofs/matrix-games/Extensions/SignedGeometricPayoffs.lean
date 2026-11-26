import RandomGameUniversality
import Mathlib.Analysis.SpecificLimits.Normed

/-! The signed geometric test law. The general game's theorems apply to
this concrete infinite integer alphabet. The sharp root remains conditional. -/
namespace GameUniqueness.GeometricLaw
open MeasureTheory Set Filter Real SharpTieLower
open scoped ENNReal Topology

noncomputable def weight (k : ℕ) : ℝ := (1/4)*(1/2)^k
def radius (k : ℕ) : ℝ := (k:ℝ)+1
noncomputable def layer (k : ℕ) : Measure ℝ :=
  ENNReal.ofReal (weight k) • (Measure.dirac (radius k) + Measure.dirac (-radius k))
noncomputable def law : Measure ℝ := Measure.sum layer

private theorem positive (k : ℕ) : 0 < weight k := by dsimp [weight]; positivity
private theorem radius_pos (k : ℕ) : 0 < radius k := by dsimp [radius]; positivity

private theorem ofReal_sum_weight :
    (∑' k : ℕ, ENNReal.ofReal (weight k)) = ENNReal.ofReal (1/2:ℝ) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (positive k).le)
    (summable_geometric_two.mul_left _)]
  congr 1
  unfold weight
  rw [tsum_mul_left,tsum_geometric_two]
  norm_num

instance : IsProbabilityMeasure law where
  measure_univ := by
    rw [law, Measure.sum_apply _ MeasurableSet.univ]
    simp only [layer, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem,
      mem_univ, smul_eq_mul, mul_add, mul_one, ENNReal.tsum_add, ofReal_sum_weight]
    norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
    simpa only [one_div] using ENNReal.add_halves 1

theorem zero_mass : law {0} = 0 := by
  have miss (k : ℕ) : -radius k ≠ 0 := neg_ne_zero.mpr (radius_pos k).ne'
  simp [law, layer, Measure.sum_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
    (radius_pos _).ne', miss, Set.indicator_apply]

theorem symmetric : MeasurePreserving (fun x : ℝ => -x) law law := by
  refine ⟨measurable_neg,?_⟩
  simp [law, layer, Measure.map_sum measurable_neg.aemeasurable, Measure.map_smul,
    Measure.map_add _ _ measurable_neg, Measure.map_dirac measurable_neg, add_comm]
  congr 1
  funext k
  unfold layer
  rw [smul_add]

theorem pos_mass (k : ℕ) : law {radius k} = ENNReal.ofReal (weight k) := by
  have neg (l : ℕ) : -radius l ≠ radius k := by linarith [radius_pos l,radius_pos k]
  have inj {l : ℕ} : radius l = radius k ↔ l=k := by simp [radius]
  rw [law, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single k]
  · simp [layer,Measure.dirac_apply' _ (measurableSet_singleton _),neg,Set.indicator_apply]
  · intro b hb
    simp [layer,Measure.dirac_apply' _ (measurableSet_singleton _),neg,inj,hb,Set.indicator_apply]

theorem neg_mass (k : ℕ) : law {-radius k} = ENNReal.ofReal (weight k) := by
  have f := symmetric.measure_preimage (measurableSet_singleton (radius k)).nullMeasurableSet
  have e : (fun x:ℝ => -x) ⁻¹' {radius k} = {-radius k} := by ext x; simp [neg_eq_iff_eq_neg]
  rw [e] at f
  exact f.trans (pos_mass k)

theorem nonzero : law ≠ Measure.dirac 0 := by
  intro h
  have z := zero_mass
  simp [h] at z

theorem collision_mass : collision law = 1/6 := by
  let E := {z : ℝ×ℝ | z.1=z.2}
  have hm : MeasurableSet E := measurableSet_eq_fun measurable_fst measurable_snd
  have pre (x : ℝ) : Prod.mk x ⁻¹' E={x} := by ext y; exact eq_comm
  change ((law.prod law) E).toReal = _
  rw [Measure.prod_apply hm]
  simp_rw [pre]
  have s : (∫⁻ x, law {x} ∂law) = ∑' k : ℕ, ENNReal.ofReal ((1/8:ℝ)*(1/4)^k) := by
    rw [show (∫⁻ x, law {x} ∂law) = ∫⁻ x, law {x} ∂Measure.sum layer from rfl,
      lintegral_sum_measure]
    apply tsum_congr
    intro k
    rw [layer,lintegral_smul_measure,lintegral_add_measure,lintegral_dirac,lintegral_dirac,
      pos_mass,neg_mass,smul_eq_mul,←ENNReal.ofReal_add (positive k).le (positive k).le,
      ←ENNReal.ofReal_mul (positive k).le]
    congr 1
    unfold weight
    calc
      _ = (1/8:ℝ)*((1/2)^k*(1/2)^k) := by ring
      _ = _ := by rw [←mul_pow]; norm_num
  have sum := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/4) (by norm_num : (1/4:ℝ)<1)
  rw [s,←ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (sum.mul_left _),
    tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num),ENNReal.toReal_ofReal (by norm_num)]
  norm_num

theorem lower_base : base law = 1/6 := by norm_num [base,collision_mass,measureReal_def,zero_mass]

theorem finite_second : Integrable (fun x : ℝ => x^2) law := by
  apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun x => sq_nonneg x)).mp
  rw [law,lintegral_sum_measure]
  have h (k : ℕ) : (∫⁻ x : ℝ, ENNReal.ofReal (x^2) ∂layer k) =
      ENNReal.ofReal ((1/2)*(1/2)^k * ((k:ℝ)+1)^2) := by
    rw [layer,lintegral_smul_measure,lintegral_add_measure,lintegral_dirac,lintegral_dirac,
      neg_sq,smul_eq_mul,←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ←ENNReal.ofReal_mul (positive k).le]
    congr 1
    unfold weight radius
    ring
  simp_rw [h]
  have q (j : ℕ) := summable_pow_mul_geometric_of_norm_lt_one j
    (by norm_num : ‖(1/2:ℝ)‖ < 1)
  have fin : Summable (fun k : ℕ => (1/2:ℝ)*(1/2)^k*((k:ℝ)+1)^2) := by
    apply (((q 2).add (((q 1).mul_left 2).add (q 0))).mul_left (1/2)).congr
    intro k
    dsimp
    ring
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) fin]
  exact ENNReal.ofReal_ne_top

theorem typical_and_ties : UnifiedResearch.Conclusion law :=
  UnifiedResearch.main law symmetric finite_second nonzero

end GameUniqueness.GeometricLaw
