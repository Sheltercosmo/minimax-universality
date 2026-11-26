import MatrixGames.AtomlessnessOfGameValue
import Mathlib.Probability.Variance

/-! A distribution that changes with the board size can keep exact variance
one while the scaled value converges to zero in probability. -/
namespace GameUniqueness.Triangular
open Set MeasureTheory Filter
open scoped ENNReal Topology

private def size (k : ℕ) : ℝ := (k+1:ℕ)
private noncomputable def p (k : ℕ) : ℝ := (size k)⁻¹^2
private theorem size_pos (k : ℕ) : 0 < size k := by dsimp [size]; positivity
private theorem p_nonneg (k : ℕ) : 0 ≤ p k := sq_nonneg _
private theorem p_le (k : ℕ) : p k ≤ 1 := by
  have hn : 1 ≤ size k := by dsimp [size]; push_cast; linarith
  have h : (size k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  exact (sq_le_one_iff_abs_le_one _).mpr (by rw [abs_of_pos (inv_pos.mpr (size_pos k))]; exact h)

noncomputable def law (k : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1-p k) • Measure.dirac 0 +
  ENNReal.ofReal (p k/2) • (Measure.dirac (size k) + Measure.dirac (-size k))

instance (k : ℕ) : IsProbabilityMeasure (law k) where
  measure_univ := by
    have hp := p_nonneg k
    simp only [law,Measure.add_apply,Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [mul_add,mul_one,← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (sub_nonneg.mpr (p_le k)) (by positivity)]
    convert ENNReal.ofReal_one using 1; congr 1; ring

theorem symmetric (k : ℕ) : MeasurePreserving (fun x : ℝ => -x) (law k) (law k) := by
  refine ⟨measurable_neg,?_⟩
  simp [law,Measure.map_add _ _ measurable_neg,Measure.map_dirac measurable_neg,add_comm]

private theorem expect (k : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(law k) = (1-p k)*f 0 + (p k/2)*(f (size k)+f (-size k)) := by
  have hi (a : ℝ) : Integrable f (Measure.dirac a) := integrable_dirac
  rw [law, integral_add_measure ((hi _).smul_measure (by simp))
    (((hi _).add_measure (hi _)).smul_measure (by simp))]
  simp only [integral_smul_measure, integral_add_measure (hi _) (hi _),integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (p_le k)), ENNReal.toReal_ofReal (div_nonneg (p_nonneg k) (by norm_num : (0:ℝ) ≤ 2))]

theorem variance_one (k : ℕ) : ProbabilityTheory.variance (fun x : ℝ => x) (law k) = 1 := by
  have hm : (∫ x : ℝ, x ∂(law k)) = 0 := by rw [expect]; ring
  rw [ProbabilityTheory.variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable,hm, expect]
  dsimp [p]
  field_simp [(size_pos k).ne']; ring

private theorem zero_mass (k : ℕ) : (law k).real {0} = 1-p k := by
  have hh := (size_pos k).ne'
  simp [measureReal_def,law,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply',
    measurableSet_singleton,hh,ENNReal.toReal_ofReal (sub_nonneg.mpr (p_le k))]

/-- The value itself equals zero with probability at least 1−2/n. This
holds for the actual iid product at each dimension, before scaling. -/
theorem nonzero_probability (k : ℕ) :
    (iidColumns (law k) (k+1)).real {b | boardValue (Nat.succ_pos k) b ≠ 0} ≤ 2/(k+1) := by
  let μ := law k
  let n := k+1
  let ν := iidColumns μ n
  haveI : IsProbabilityMeasure ν := by dsimp [ν,iidColumns]; infer_instance
  let Z := {b | boardValue (Nat.succ_pos k) b = 0}
  have hmZ : MeasurableSet Z := (measurable_boardValue _) (measurableSet_singleton 0)
  have hl := AtomlessValue.iid_value_atom_lower μ (Nat.succ_pos k) 0
  have hl' : μ {0} ^ (2*n) ≤ ν Z := by
    have hr := prob_le_one (μ := μ) (s := ({0}:Set ℝ))
    calc
      _ ≤ μ {0}^(1+(n-1)+(n-1)) := pow_le_pow_of_le_one (zero_le _) hr (by omega)
      _ = μ {0} * μ {0}^(n-1) * μ {0}^(n-1) := by rw [pow_add,pow_add,pow_one]
      _ ≤ _ := le_trans (mul_le_mul' (mul_le_mul_left' (pow_le_pow_left'
        (measure_mono (show ({0}:Set ℝ) ⊆ Iic 0 by simp)) _) _)
        (pow_le_pow_left' (measure_mono (show ({0}:Set ℝ) ⊆ Ici 0 by simp)) _)) hl
  have hb := ENNReal.toReal_mono (measure_ne_top ν Z) hl'
  change (μ {0} ^ (2*n)).toReal ≤ ν.real Z at hb
  rw [ENNReal.toReal_pow,show (μ {0}).toReal = 1-p k from zero_mass k] at hb
  have hbern := one_add_mul_le_pow (a := -p k) (by linarith [p_le k]) (2*n)
  change ν.real Zᶜ ≤ _
  rw [measureReal_compl hmZ,measureReal_univ_eq_one]
  rw [← sub_eq_add_neg] at hbern
  have hh : (2*n : ℕ)*p k = 2/((k:ℝ)+1) := by
    dsimp [p,size,n]; push_cast; field_simp; ring
  push_cast at hbern hh
  linarith

theorem scaled_value_tends_to_zero (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k : ℕ => (iidColumns (law k) (k+1)).real
      {b | ε ≤ |((k+1:ℕ):ℝ)*boardValue (Nat.succ_pos k) b|}) atTop (𝓝 0) := by
  have hh : Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) _ (by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hh).const_mul (2:ℝ))
  intro k
  letI : IsProbabilityMeasure (iidColumns (law k) (k+1)) := by dsimp [iidColumns]; infer_instance
  apply le_trans _ (nonzero_probability k)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro b hb hz
  change ε ≤ |_*boardValue (Nat.succ_pos k) b| at hb
  simp [hz,not_le.mpr hε] at hb

end GameUniqueness.Triangular
