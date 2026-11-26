import MatrixGames.SingularityToTieLowerBound
import MatrixGames.WeightedCharacteristicFunctions
import Mathlib.Analysis.SpecialFunctions.Integrals
import FourierBoundsUnderTruncation

/-! Fourier inversion and the atom ceiling for symmetric integer-valued payoffs. -/
namespace GameUniqueness.LatticeFourier
open MeasureTheory Set Real
open scoped Topology ENNReal

private noncomputable abbrev period := volume.restrict (Ioc (0 : ℝ) 1)

private theorem cosine_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) :
    Integrable (fun x => cos (f x)) P :=
  (integrable_const (1 : ℝ)).mono' (continuous_cos.measurable.comp hf).aestronglyMeasurable
    (.of_forall fun x => by simpa using abs_cos_le_one (f x))

private theorem sine_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) :
    Integrable (fun x => sin (f x)) P :=
  (integrable_const (1 : ℝ)).mono' (continuous_sin.measurable.comp hf).aestronglyMeasurable
    (.of_forall fun x => by simpa using abs_sin_le_one (f x))

private theorem orthogonality (k : ℤ) :
    (∫ t, cos ((2*π*t)*(k : ℝ)) ∂period) = if k = 0 then 1 else 0 := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  by_cases h : k = 0
  · subst k
    simp
  · rw [if_neg h]
    have n : (k : ℝ) * (2 * π) ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr h) (by positivity)
    have eqn (t : ℝ) : 2*π*t*(k:ℝ)=(k:ℝ)*(2*π)*t := by ring
    simp_rw [eqn]
    rw [intervalIntegral.integral_comp_mul_left cos n, integral_cos]
    have hs : sin ((k:ℝ)*(2*π))=0 := by
      convert sin_int_mul_pi (2*k) using 2
      push_cast
      ring
    simp [hs]

/-- The inversion integral over one frequency period recovers the actual atom mass. -/
theorem inversion (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (lattice : ∀ᵐ x ∂μ, ∃ k : ℤ, (k:ℝ)=x) (j : ℤ) :
    (∫ t, ∫ x, cos ((2*π*t)*(x-(j:ℝ))) ∂μ ∂period) = μ.real {(j:ℝ)} := by
  have hi : Integrable (Function.uncurry (fun t x : ℝ => cos ((2*π*t)*(x-(j:ℝ)))))
      (period.prod μ) := cosine_integrable _ (by fun_prop)
  rw [integral_integral_swap hi]
  calc
    _ = ∫ x, ({(j:ℝ)} : Set ℝ).indicator (fun _ => (1:ℝ)) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [lattice] with x hx
      obtain ⟨k,rfl⟩ := hx
      have orth := orthogonality (k-j)
      push_cast at orth
      rw [orth]
      simp [Set.indicator, sub_eq_zero]
    _ = _ := by simp [integral_indicator_const _ (measurableSet_singleton _)]

private theorem symmetric_phase (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (u j : ℝ) :
    (∫ x, cos (u*(x-j)) ∂μ) = (∫ x, cos (u*x) ∂μ) * cos (u*j) := by
  have sine : (∫ x, sin (u*x) ∂μ) = 0 := by
    have e := integral_map sym.measurable.aemeasurable
      (μ:=μ) (f:=fun x : ℝ => sin (u*x))
      ((continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    rw [sym.map_eq] at e
    simp only [mul_neg, sin_neg, integral_neg] at e
    linarith
  have hc := cosine_integrable μ (f:=fun x : ℝ => u*x) (by fun_prop)
  have hs := sine_integrable μ (f:=fun x : ℝ => u*x) (by fun_prop)
  simp_rw [mul_sub, cos_sub]
  rw [integral_add (hc.mul_const _) (hs.mul_const _), integral_mul_const, integral_mul_const, sine]
  ring

/-- Real Fourier inversion in terms of the payoff law's cosine transform. -/
theorem cosine_inversion (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (lattice : ∀ᵐ x ∂μ, ∃ k : ℤ, (k:ℝ)=x) (j : ℤ) :
    (∫ t in Ioc (0:ℝ) 1, FourierClipping.cosine μ (2*π*t)*cos ((2*π*t)*(j:ℝ))) =
      μ.real {(j:ℝ)} := by
  have h := inversion μ lattice j
  simpa only [symmetric_phase μ sym, FourierClipping.cosine] using h

/-- A nonnegative cosine transform equals the modulus used in Fourier comparison. -/
theorem norm_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (u : ℝ)
    (positive : 0 ≤ FourierClipping.cosine μ u) :
    ‖MeasureTheory.charFun μ u‖ = FourierClipping.cosine μ u := by
  rw [WeightedChar.charFun_eq_cos μ sym, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg positive

/-- Nonnegativity of the real characteristic function places its largest atom at zero. -/
theorem integer_ceiling (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (lattice : ∀ᵐ x ∂μ, ∃ k : ℤ, (k:ℝ)=x)
    (positive : ∀ u : ℝ, 0 ≤ FourierClipping.cosine μ u) (j : ℤ) :
    μ.real {(j:ℝ)} ≤ μ.real {0} := by
  have i (r : ℤ) : Integrable (fun t => ∫ x, cos ((2*π*t)*(x-(r:ℝ))) ∂μ) period :=
    (show Integrable (Function.uncurry (fun t x : ℝ => cos ((2*π*t)*(x-(r:ℝ)))))
       (period.prod μ) from cosine_integrable _ (by fun_prop)).integral_prod_left
  rw [← inversion μ lattice j, ← Int.cast_zero (R:=ℝ), ← inversion μ lattice (0:ℤ)]
  apply integral_mono (i j) (i 0)
  intro t
  dsimp only
  simp only [symmetric_phase μ sym]
  simp only [Int.cast_zero, mul_zero, cos_zero, mul_one]
  exact mul_le_of_le_one_right (positive _) (cos_le_one _)

theorem atom_ceiling (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (lattice : ∀ᵐ x ∂μ, ∃ k : ℤ, (k:ℝ)=x)
    (positive : ∀ u : ℝ, 0 ≤ FourierClipping.cosine μ u) (y : ℝ) :
    μ.real {y} ≤ μ.real {0} := by
  by_cases h : ∃ k : ℤ, (k:ℝ)=y
  · obtain ⟨k,rfl⟩ := h
    exact integer_ceiling μ sym lattice positive k
  · have null : μ {y}=0 := by
      have e : ∀ᵐ x ∂μ, x≠y := by
        filter_upwards [lattice] with x hx
        rintro rfl
        exact h hx
      simpa using (ae_iff.mp e)
    simp [measureReal_def,null]

theorem base_eq_zero_mass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (lattice : ∀ᵐ x ∂μ, ∃ k : ℤ, (k:ℝ)=x)
    (positive : ∀ u : ℝ, 0 ≤ FourierClipping.cosine μ u) :
    SharpTieLower.base μ = μ.real {0} := by
  apply max_eq_left
  unfold SharpTieLower.collision
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply fresh_test_le μ μ (measurableSet_eq_fun measurable_fst measurable_snd)
  intro y
  have slice : Prod.mk y ⁻¹' {z : ℝ×ℝ | z.1=z.2}={y} := by ext; simp [eq_comm]
  rw [slice]
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (atom_ceiling μ sym lattice positive y)

/-- The zero atom is strictly between zero and one for a nondegenerate law. -/
theorem zero_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ ≠ Measure.dirac 0)
    (lattice : ∀ᵐ x ∂μ, ∃ k : ℤ, (k:ℝ)=x)
    (positive : ∀ u : ℝ, 0 ≤ FourierClipping.cosine μ u) :
    0 < μ.real {0} ∧ μ.real {0} < 1 := by
  constructor
  · by_contra! notPositive
    haveI : NoAtoms μ := ⟨fun y => by
      have hy := (atom_ceiling μ sym lattice positive y).trans notPositive
      exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hy measureReal_nonneg) |>.resolve_right
        (measure_ne_top _ _)⟩
    have never := (Set.countable_range ((↑) : ℤ → ℝ)).ae_not_mem μ
    obtain ⟨x,hx,hy⟩ := (lattice.and never).exists
    exact hy hx
  · have cap := (RectangularDefect.symmetric_atom_ceiling μ sym nz).1
    have lt := (le_max_left (μ {0}) (1/2 : ℝ≥0∞)).trans_lt cap
    simpa [measureReal_def] using (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
      (by simp : (1:ℝ≥0∞)≠∞)).mpr lt

end GameUniqueness.LatticeFourier
