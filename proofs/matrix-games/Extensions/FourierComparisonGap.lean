import LatticeParseval
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! Exponential loss in a pointwise Fourier comparator on an integer lattice. -/
namespace GameUniqueness.FourierObstruction
open MeasureTheory Real Set Filter FourierClipping SharpTieLower
open scoped Topology ENNReal

private noncomputable abbrev P := volume.restrict (Ioc (0:ℝ) 1)
private instance period_probability : IsProbabilityMeasure P := ⟨by simp [P]⟩

private theorem continuous_cosine (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Continuous (cosine μ) := by
  apply continuous_of_dominated (bound:=fun _ => (1:ℝ))
  · intro x
    exact (continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · intro x
    exact ae_of_all _ fun t => by simpa using abs_cos_le_one (x*t)
  · exact integrable_const _
  · exact ae_of_all _ fun a => continuous_cos.comp (continuous_id.mul continuous_const)

private theorem collision_lt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ ≠ Measure.dirac 0) :
    collision μ < 1 := by
  obtain ⟨cap,all⟩ := RectangularDefect.symmetric_atom_ceiling μ sym nz
  have bound : (μ.prod μ) {z : ℝ×ℝ | z.1=z.2} ≤ max (μ {0}) (1/2) := by
    apply fresh_test_le _ _ (measurableSet_eq_fun measurable_fst measurable_snd)
    intro x
    have e : Prod.mk x ⁻¹' {z : ℝ×ℝ | z.1=z.2}={x} := by ext; simp [eq_comm]
    rw [e]
    exact all x
  simpa [collision,measureReal_def] using
    (ENNReal.toReal_lt_toReal (measure_ne_top (μ.prod μ) _) (by simp : (1:ℝ≥0∞)≠∞)).mpr
      (bound.trans_lt cap)

private theorem square_strict (f : ℝ → ℝ) (hf : Continuous f) (zero : f 0=1)
    (unit : ∀ x, f x ∈ Icc (0:ℝ) 1) (loss : (∫ t, (f t)^2 ∂P) < 1) :
    (∫ t, (f t)^2 ∂P) < ∫ t, f t ∂P := by
  obtain ⟨t,ht,small⟩ : ∃ t ∈ Icc (0:ℝ) 1, f t < 1 := by
    by_contra! h
    have e : (fun t => (f t)^2) =ᵐ[P] (fun _ => 1) := by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
      rw [le_antisymm (unit t).2 (h t ⟨ht.1.le,ht.2⟩)]
      norm_num
    rw [integral_congr_ae e] at loss
    simp at loss
  obtain ⟨z,hz,eqn⟩ := intermediate_value_Icc' ht.1 hf.continuousOn
    (show (1+f t)/2 ∈ Icc (f t) (f 0) from ⟨by linarith,by rw [zero]; linarith⟩)
  have lt : (f z)^2 < f z := by
    have lo : 0<f z := by rw [eqn]; linarith [(unit t).1]
    have hi : f z<1 := by rw [eqn]; linarith
    nlinarith [mul_pos lo (sub_pos.mpr hi)]
  rw [← intervalIntegral.integral_of_le (a:=(0:ℝ)) (b:=1) (by norm_num),
      ← intervalIntegral.integral_of_le (a:=(0:ℝ)) (b:=1) (by norm_num)]
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
    (hf.pow 2).continuousOn hf.continuousOn
    (fun t _ => by nlinarith [mul_nonneg (unit t).1 (sub_nonneg.mpr (unit t).2)])
    ⟨z,⟨hz.1,hz.2.trans ht.2⟩,lt⟩

noncomputable def magnitude (μ : Measure ℝ) (t : ℝ) := |cosine μ (2*π*t)|

private theorem mag_cont (μ : Measure ℝ) [IsProbabilityMeasure μ] : Continuous (magnitude μ) :=
  ((continuous_cosine μ).comp (continuous_const.mul continuous_id)).abs

private theorem mag_unit (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    magnitude μ t ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact abs_nonneg _
  calc
    |∫ x, cos (2*π*t*x) ∂μ| ≤ ∫ x, ‖cos (2*π*t*x)‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ:=μ) (fun x : ℝ => cos (2*π*t*x)))
    _ ≤ ∫ _, (1:ℝ) ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (integrable_const _) (ae_of_all _ fun x => by simpa using abs_cos_le_one (2*π*t*x))
    _ = _ := by simp

/-- Jensen's inequality gives a lower bound for the numerical exponent base
of any pointwise exponent-r comparator. The comparator is integer-valued. -/
theorem comparison (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (lattice : ∀ᵐ x ∂ν, ∃ k : ℤ, (k:ℝ)=x) (r : ℕ) (hr : 0<r)
    (envelope : ∀ t : ℝ, magnitude μ t ^ r ≤ cosine ν (2*π*t)) :
    (∫ t, magnitude μ t ∂P) ≤ (ν.real {0}) ^ (1/(r:ℝ)) := by
  let f := magnitude μ
  have hcont : Continuous f := mag_cont μ
  have hi : Integrable f P :=
    (hcont.continuousOn : ContinuousOn f (Icc (0:ℝ) 1)).intervalIntegrable_of_Icc
      (μ:=volume) (by norm_num) |>.1
  have hir : Integrable (fun t => f t ^ r) P :=
    ((hcont.pow r).continuousOn : ContinuousOn (fun t => f t ^ r) (Icc (0:ℝ) 1)).intervalIntegrable_of_Icc
      (μ:=volume) (by norm_num) |>.1
  have upper : Integrable (fun t => cosine ν (2*π*t)) P :=
    (((continuous_cosine ν).comp (continuous_const.mul continuous_id)).continuousOn :
      ContinuousOn _ (Icc (0:ℝ) 1)).intervalIntegrable_of_Icc (μ:=volume) (by norm_num) |>.1
  have j := (convexOn_pow (𝕜:=ℝ) r).map_integral_le (μ:=P) (f:=f)
    (continuous_pow r).continuousOn isClosed_Ici (ae_of_all _ fun t => (mag_unit μ t).1) hi hir
  have max := integral_mono hir upper envelope
  have inver : (∫ t, cosine ν (2*π*t) ∂P) = ν.real {0} := by
    simpa [cosine,P] using LatticeFourier.inversion ν lattice 0
  have hz : 0 ≤ ∫ t, f t ∂P := integral_nonneg fun t => (mag_unit μ t).1
  rw [one_div]
  apply (Real.le_rpow_inv_iff_of_pos hz measureReal_nonneg (Nat.cast_pos.mpr hr)).mpr
  rw [rpow_natCast]
  exact j.trans (max.trans_eq inver)

/-- Strict loss from replacing the squared Fourier norm by its first power.
The support of the integrand contains an interval of genuinely intermediate
values by continuity, the value at zero, and the strict collision ceiling. -/
theorem collision_lt_mean (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ ≠ Measure.dirac 0)
    (lattice : ∀ᵐ x ∂μ, ∃ z : ℤ, (z:ℝ)=x) :
    collision μ < ∫ t in Ioc (0:ℝ) 1, magnitude μ t := by
  have ps : (∫ t, magnitude μ t ^ 2 ∂P) = collision μ := by
    simpa [P,magnitude,sq_abs] using LatticeParseval.parseval μ sym lattice
  rw [←ps]
  apply square_strict _ (mag_cont μ) _ (mag_unit μ) (ps.trans_lt (collision_lt μ sym nz))
  simp [magnitude,cosine]

/-- Every symmetric integer-payoff comparison by a pointwise r-th power
has a base strictly above the original two-entry collision probability. -/
theorem strict_comparison (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ ≠ Measure.dirac 0)
    (lattice : ∀ᵐ x ∂μ, ∃ k : ℤ, (k:ℝ)=x)
    (alphabet : ∀ᵐ x ∂ν, ∃ k : ℤ, (k:ℝ)=x) (r : ℕ) (hr : 0<r)
    (envelope : ∀ t : ℝ, magnitude μ t ^ r ≤ cosine ν (2*π*t)) :
    collision μ < (ν.real {0}) ^ (1/(r:ℝ)) :=
  (collision_lt_mean μ sym nz lattice).trans_le (comparison μ ν alphabet r hr envelope)

end GameUniqueness.FourierObstruction
