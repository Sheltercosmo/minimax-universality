import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! Weak convergence under a unit-mean, nonnegative likelihood coordinate. -/
namespace GameUniqueness.TiltTransfer
open MeasureTheory Filter Real
open scoped Topology BoundedContinuousFunction ENNReal

variable {E : Type*}

def weight (z : E×ℝ) : ℝ := max z.2 0

private theorem nonneg (z : E×ℝ) : 0≤weight z := le_max_right _ _

variable [TopologicalSpace E]

private theorem continuous_weight : Continuous (weight (E:=E)) := continuous_snd.max continuous_const

private noncomputable def clip (k : ℕ) : (E×ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
  ⟨fun z => min (weight z) k,continuous_weight.min continuous_const⟩ k (fun x y => by
    change |min (weight x) k-min (weight y) k|≤k
    have lo (z : E×ℝ) : 0≤min (weight z) k := le_min (nonneg z) (Nat.cast_nonneg k)
    rw [abs_le]
    constructor <;> linarith only [lo x,lo y,min_le_right (weight x) (k:ℝ),min_le_right (weight y) (k:ℝ)])

variable [MeasurableSpace E] [BorelSpace E]

omit [TopologicalSpace E] [BorelSpace E] in
private theorem finite_mean (P : ProbabilityMeasure (E×ℝ))
    (one : (∫ z, weight z ∂(P : Measure (E×ℝ)))=1) : Integrable weight (P : Measure (E×ℝ)) :=
  Integrable.of_integral_ne_zero (one.trans_ne one_ne_zero)

private theorem clip_lim (P : ProbabilityMeasure (E×ℝ)) (one : (∫ z, weight z ∂(P : Measure (E×ℝ)))=1) :
    Tendsto (fun k : ℕ => ∫ z, clip k z ∂(P : Measure (E×ℝ))) atTop (𝓝 1) := by
  rw [←one]
  refine tendsto_integral_of_dominated_convergence weight (fun k => (clip k).continuous.measurable.aestronglyMeasurable)
    (finite_mean P one) (fun k => .of_forall fun z => ?_) (.of_forall fun z => ?_)
  · change |min (weight z) k| ≤ weight z
    rw [abs_of_nonneg (le_min (nonneg _) (Nat.cast_nonneg _))]
    exact min_le_left _ _
  · obtain ⟨K,hK⟩ := exists_nat_gt (weight z)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop K] with k hk
    exact (min_eq_left (hK.le.trans (Nat.cast_le.mpr hk))).symm

private theorem trunc_error (P : ProbabilityMeasure (E×ℝ)) (one : (∫ z, weight z ∂(P : Measure (E×ℝ)))=1)
    (k : ℕ) (f : E →ᵇ ℝ) :
    |(∫ z : E×ℝ, weight z*f z.1 ∂(P : Measure (E×ℝ))) - ∫ z : E×ℝ, clip k z*f z.1 ∂(P : Measure (E×ℝ))| ≤
      ‖f‖*(1-∫ z, clip k z ∂(P : Measure (E×ℝ))) := by
  let μ : Measure (E×ℝ) := P
  have iw : Integrable weight μ := finite_mean P one
  have ic : Integrable (clip k) μ := (clip k).integrable μ
  have hfm : AEStronglyMeasurable (fun z : E×ℝ => f z.1) μ :=
    (f.continuous.comp continuous_fst).measurable.aestronglyMeasurable
  have bound : ∃ C, ∀ z : E×ℝ, ‖f z.1‖ ≤ C := ⟨‖f‖,fun z => f.norm_coe_le_norm _⟩
  have h₁ : Integrable (fun z : E×ℝ => weight z*f z.1) μ := by simpa only [mul_comm] using iw.bdd_mul hfm bound
  have h₂ : Integrable (fun z : E×ℝ => clip k z*f z.1) μ := by simpa only [mul_comm] using ic.bdd_mul hfm bound
  rw [←integral_sub h₁ h₂,←one,←integral_sub iw ic,←integral_const_mul]
  rw [←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) ((iw.sub ic).const_mul ‖f‖)
  apply ae_of_all
  intro z
  change ‖weight z*f z.1-clip k z*f z.1‖ ≤ ‖f‖*(weight z-clip k z)
  rw [←sub_mul,norm_mul,Real.norm_eq_abs (weight z-_),abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _)),mul_comm]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (sub_nonneg.mpr (min_le_left _ _))

/-- Le Cam's third lemma specialized to an integrable unit-mean limit. The
second real coordinate encodes a likelihood using its nonnegative part. -/
theorem tendsto_weighted (P : ℕ → ProbabilityMeasure (E×ℝ)) (Q : ProbabilityMeasure (E×ℝ))
    (h : Tendsto P atTop (𝓝 Q))
    (m : ∀ n, (∫ z, weight z ∂(P n : Measure (E×ℝ)))=1) (mQ : (∫ z, weight z ∂(Q : Measure (E×ℝ)))=1)
    (f : E →ᵇ ℝ) : Tendsto (fun n => ∫ z, weight z*f z.1 ∂(P n : Measure (E×ℝ))) atTop
      (𝓝 (∫ z, weight z*f z.1 ∂(Q : Measure (E×ℝ)))) := by
  let g := f.compContinuous (⟨Prod.fst,continuous_fst⟩ : C(E×ℝ,E))
  let A := fun (R : ProbabilityMeasure (E×ℝ)) (k : ℕ) => ∫ z, clip k z ∂(R : Measure (E×ℝ))
  let B := fun (R : ProbabilityMeasure (E×ℝ)) (k : ℕ) => ∫ z : E×ℝ, clip k z*f z.1 ∂(R : Measure (E×ℝ))
  let W := fun (R : ProbabilityMeasure (E×ℝ)) => ∫ z : E×ℝ, weight z*f z.1 ∂(R : Measure (E×ℝ))
  have tests := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
  have cA (k) : Tendsto (fun n => A (P n) k) atTop (𝓝 (A Q k)) := tests (clip k)
  have cB (k) : Tendsto (fun n => B (P n) k) atTop (𝓝 (B Q k)) := tests (clip k*g)
  have tail : Tendsto (fun k => 2*‖f‖*(1-A Q k)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub (clip_lim Q mQ)).const_mul (2*‖f‖)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := (tail.eventually_lt_const hε).exists
  have d := (((cB k).sub_const (B Q k)).abs)
  rw [sub_self,abs_zero] at d
  have t := ((((tendsto_const_nhds (x:=(1:ℝ))).sub (cA k)).const_mul ‖f‖).add d).add_const (‖f‖*(1-A Q k))
  rw [add_zero,←two_mul,←mul_assoc] at t
  filter_upwards [t.eventually_lt_const hk] with n hn
  rw [Real.dist_eq]
  change |W (P n)-W Q|<ε
  have e := trunc_error (P n) (m n) k f
  have e' := trunc_error Q mQ k f
  change |W (P n)-B (P n) k|≤_ at e
  change |W Q-B Q k|≤_ at e'
  have tri := abs_add_le (W (P n)-B (P n) k) (B (P n) k-B Q k)
  have tri' := abs_add_le (W (P n)-B Q k) (B Q k-W Q)
  rw [sub_add_sub_cancel] at tri tri'
  rw [abs_sub_comm (B Q k) (W Q)] at tri'
  apply lt_of_le_of_lt _ hn
  dsimp only [A,B,W] at *
  linarith

/-- The normalized projection of the density-tilted joint law. -/
noncomputable def tilted (P : ProbabilityMeasure (E×ℝ)) (one : (∫ z, weight z ∂(P : Measure (E×ℝ)))=1) :
    ProbabilityMeasure E := by
  let ν := (P : Measure (E×ℝ)).withDensity (fun z => ENNReal.ofReal (weight z))
  haveI : IsProbabilityMeasure ν := ⟨by
    change (P : Measure (E×ℝ)).withDensity _ Set.univ=1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal (finite_mean P one) (.of_forall nonneg),one,ENNReal.ofReal_one]⟩
  exact ⟨ν.map Prod.fst,isProbabilityMeasure_map measurable_fst.aemeasurable⟩

theorem tilted_integral (P : ProbabilityMeasure (E×ℝ)) (one : (∫ z, weight z ∂(P : Measure (E×ℝ)))=1)
    (f : E →ᵇ ℝ) :
    (∫ x, f x ∂(tilted P one : Measure E))=∫ z, weight z*f z.1 ∂(P : Measure (E×ℝ)) := by
  change (∫ x, f x ∂(((P : Measure (E×ℝ)).withDensity _).map Prod.fst))=_
  have hm : Measurable (fun z : E×ℝ => ENNReal.ofReal (weight z)) :=
    ENNReal.measurable_ofReal.comp continuous_weight.measurable
  rw [integral_map measurable_fst.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hm
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (nonneg _),smul_eq_mul]

theorem tendsto_tilted (P : ℕ → ProbabilityMeasure (E×ℝ)) (Q : ProbabilityMeasure (E×ℝ))
    (h : Tendsto P atTop (𝓝 Q)) (m : ∀ n, (∫ z, weight z ∂(P n : Measure (E×ℝ)))=1)
    (mQ : (∫ z, weight z ∂(Q : Measure (E×ℝ)))=1) :
    Tendsto (fun n => tilted (P n) (m n)) atTop (𝓝 (tilted Q mQ)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp_rw [tilted_integral]
  exact tendsto_weighted P Q h m mQ f

end GameUniqueness.TiltTransfer
