import SingularityUnderTruncation
import CollisionMassUnderTruncation

/-! Pointwise Fourier domination for bounded cutoffs of a real entry law.
The parameter is angular frequency. Integer inversion uses frequency 2πt. -/
namespace GameUniqueness.FourierClipping
open MeasureTheory Real Filter ClippingRates
open scoped Topology ENNReal

noncomputable def cosine (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, cos (t*x) ∂μ

private theorem cos_int (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ)
    (f : ℝ → ℝ) (hf : Measurable f) : Integrable (fun x => cos (t*f x)) μ := by
  refine (integrable_const (μ := μ) (1:ℝ)).mono'
    (continuous_cos.measurable.comp (measurable_const.mul hf)).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _

theorem cosine_clip (μ : Measure ℝ) (t R : ℝ) :
    cosine (μ.map (clip R)) t = ∫ x, cos (t*clip R x) ∂μ :=
  integral_map (measurable_clip R).aemeasurable
    (continuous_cos.measurable.comp (measurable_const.mul measurable_id)).aestronglyMeasurable

theorem chain (μ : Measure ℝ) [IsFiniteMeasure μ] (t K M : ℝ)
    (h : K ≤ M) (nonneg : 0 ≤ cosine μ t) :
    0 ≤ cosine μ t ∧ cosine μ t ≤ cosine (μ.map (clip M)) t ∧
      cosine (μ.map (clip M)) t ≤ cosine (μ.map (clip K)) t := by
  refine ⟨nonneg,?_,?_⟩
  · rw [cosine_clip]
    exact integral_mono (cos_int μ t id measurable_id) (cos_int μ t _ (measurable_clip M))
      (fun x => by by_cases hm : |x| ≤ M <;> simp [clip, hm, cos_le_one])
  · rw [cosine_clip,cosine_clip]
    apply integral_mono (cos_int μ t _ (measurable_clip M)) (cos_int μ t _ (measurable_clip K))
    intro x
    by_cases hk : |x| ≤ K
    · simp [clip, hk, hk.trans h]
    · by_cases hm : |x| ≤ M <;> simp [clip,hk,hm,cos_le_one]

/-- Large-cutoff atoms are bounded by the zero atom of the fixed comparator
when the original zero atom is heaviest. -/
theorem atom_ceiling (μ : Measure ℝ) (K M : ℝ) (hm : K ≤ M)
    (ceiling : ∀ x : ℝ, μ {x} ≤ μ {0}) (x : ℝ) :
    μ.map (clip M) {x} ≤ μ.map (clip K) {0} := by
  rw [Measure.map_apply (measurable_clip M) (measurableSet_singleton _),
      Measure.map_apply (measurable_clip K) (measurableSet_singleton _)]
  by_cases hx : x = 0
  · subst x
    apply measure_mono
    intro y hy
    change clip M y = 0 at hy
    change clip K y = 0
    by_cases hk : |y| ≤ K
    · simpa [clip,hk,hk.trans hm] using hy
    · simp [clip,hk]
  · have sub : (clip M) ⁻¹' {x} ⊆ {x} := by
      intro y hy
      change clip M y = x at hy
      change y = x
      by_cases h : |y| ≤ M
      · simpa [clip,h] using hy
      · exact False.elim (hx (by simpa [clip,h] using hy.symm))
    refine (measure_mono sub).trans ((ceiling x).trans (measure_mono ?_))
    intro y hy
    have e : y = 0 := hy
    subst y
    change clip K 0 = 0
    simp [clip]

noncomputable def alphabet (N : ℕ) : Finset ℝ :=
  (Finset.Icc (-(N:ℤ)) (N:ℤ)).image (fun z : ℤ => (z:ℝ))

/-- The clipped integer law is carried by the integer progression from -N to N
whenever the physical cutoff is at most N. -/
theorem finite_support (μ : Measure ℝ) (integers : ∀ᵐ x ∂μ, ∃ z : ℤ, (z:ℝ) = x)
    (R : ℝ) (N : ℕ) (hr : R ≤ N) : ∀ᵐ x ∂(μ.map (clip R)), x ∈ alphabet N := by
  rw [ae_map_iff (measurable_clip R).aemeasurable (alphabet N).measurableSet]
  filter_upwards [integers] with x hx
  obtain ⟨z,rfl⟩ := hx
  by_cases h : |(z:ℝ)| ≤ R
  · rw [clip,if_pos h]
    have hz := abs_le.mp (h.trans hr)
    have l : -(N:ℤ) ≤ z := by exact_mod_cast hz.1
    have u : z ≤ (N:ℤ) := by exact_mod_cast hz.2
    exact Finset.mem_image.mpr ⟨z,Finset.mem_Icc.mpr ⟨l,u⟩,rfl⟩
  · rw [clip,if_neg h]
    exact Finset.mem_image.mpr ⟨0,Finset.mem_Icc.mpr ⟨by simp,by simp⟩,by simp⟩

theorem zero_mass_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun k : ℕ => (μ.map (clip k)).real {0}) atTop (𝓝 (μ.real {0})) := by
  apply CutMass.event_tendsto μ _ (fun k => measurable_clip _) _ (measurableSet_singleton _)
  apply ae_of_all
  intro x
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop |x|] with k hk
  exact if_pos hk

noncomputable def smooth (μ : Measure ℝ) (ε : ℝ) : Measure ℝ :=
  ENNReal.ofReal ε • Measure.dirac 0 + ENNReal.ofReal (1-ε) • μ

theorem smooth_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (ε : ℝ)
    (he : 0 ≤ ε) (hu : ε ≤ 1) : IsProbabilityMeasure (smooth μ ε) := by
  constructor
  simp [smooth, ← ENNReal.ofReal_add he (sub_nonneg.mpr hu)]

theorem smooth_cosine (μ : Measure ℝ) [IsFiniteMeasure μ] (ε t : ℝ)
    (he : 0 ≤ ε) (hu : ε ≤ 1) :
    cosine (smooth μ ε) t = ε + (1-ε)*cosine μ t := by
  have m : Integrable (fun x : ℝ => cos (t*x)) μ := cos_int μ t id measurable_id
  have d : Integrable (fun x : ℝ => cos (t*x)) (Measure.dirac (0:ℝ)) :=
    cos_int (Measure.dirac 0) t id measurable_id
  rw [cosine,smooth,integral_add_measure (d.smul_measure (c:=ENNReal.ofReal ε) ENNReal.ofReal_ne_top)
    (m.smul_measure (c:=ENNReal.ofReal (1-ε)) ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure]
  simp [ENNReal.toReal_ofReal he,ENNReal.toReal_ofReal (sub_nonneg.mpr hu),cosine]

theorem strict_comparator (μ : Measure ℝ) [IsProbabilityMeasure μ] (ε t K M : ℝ)
    (hε : 0 < ε) (hu : ε ≤ 1) (hm : K ≤ M) (nonneg : 0 ≤ cosine μ t) :
    ε ≤ cosine (smooth (μ.map (clip K)) ε) t ∧
      |cosine (μ.map (clip M)) t| ≤ cosine (smooth (μ.map (clip K)) ε) t := by
  letI : IsProbabilityMeasure (μ.map (clip K)) :=
    isProbabilityMeasure_map (measurable_clip K).aemeasurable
  have h := chain μ t K M hm nonneg
  have upper : cosine (μ.map (clip K)) t ≤ 1 := by
    calc
      _ ≤ ∫ _, (1:ℝ) ∂(μ.map (clip K)) :=
        integral_mono (cos_int _ t id measurable_id) (integrable_const _) (fun _ => cos_le_one _)
      _ = _ := by simp
  rw [smooth_cosine _ ε t hε.le hu, abs_of_nonneg (nonneg.trans h.2.1)]
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr hu) ((nonneg.trans h.2.1).trans h.2.2)]
  · exact h.2.2.trans (by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr upper)])

end GameUniqueness.FourierClipping
