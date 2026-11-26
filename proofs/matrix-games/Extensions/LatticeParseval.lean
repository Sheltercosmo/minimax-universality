import LatticeFourierInversion

/-! Collision probability from one period of the squared cosine transform. -/
namespace GameUniqueness.LatticeParseval
open MeasureTheory Real Set FourierClipping
open scoped ENNReal Topology

theorem collision_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    SharpTieLower.collision μ = ∫ x, μ.real {x} ∂μ := by
  let D := {z : ℝ×ℝ | z.1=z.2}
  have hd : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  let g := D.indicator (fun _ => (1:ℝ))
  have hg : Integrable g (μ.prod μ) := (integrable_const (1:ℝ)).indicator hd
  calc
    _ = ∫ z, g z ∂μ.prod μ := by
      simp [SharpTieLower.collision,g,D,integral_indicator_const _ hd]
    _ = ∫ x, ∫ y, g (x,y) ∂μ ∂μ := integral_prod _ hg
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      have h : (fun y => g (x,y)) = ({x} : Set ℝ).indicator (fun _ => (1:ℝ)) := by
        funext y
        simp [g,D,Set.indicator,eq_comm]
      rw [h,integral_indicator_const _ (measurableSet_singleton _)]
      simp

theorem parseval (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (lattice : ∀ᵐ x ∂μ, ∃ k : ℤ, (k:ℝ)=x) :
    (∫ t in Ioc (0:ℝ) 1, (cosine μ (2*π*t))^2) = SharpTieLower.collision μ := by
  let P := volume.restrict (Ioc (0:ℝ) 1)
  haveI : IsFiniteMeasure P := by dsimp [P]; infer_instance
  let f := fun t x : ℝ => cosine μ (2*π*t)*cos ((2*π*t)*x)
  have m : Measurable (cosine μ) := by
    have h : (fun t => (charFun μ t).re) = cosine μ := by
      funext t
      simp [WeightedChar.charFun_eq_cos μ sym,cosine]
    rw [←h]
    exact Complex.continuous_re.measurable.comp measurable_charFun
  have bounded (u : ℝ) : |cosine μ u| ≤ 1 := by
    simpa only [WeightedChar.charFun_eq_cos μ sym,Complex.norm_real,Real.norm_eq_abs,cosine]
      using norm_charFun_le_one (μ:=μ) u
  have hi : Integrable (Function.uncurry f) (P.prod μ) := by
    apply (integrable_const (1:ℝ)).mono'
    · dsimp [f,Function.uncurry]
      exact ((m.comp (measurable_const.mul measurable_fst)).mul
        (continuous_cos.measurable.comp ((measurable_const.mul measurable_fst).mul measurable_snd))).aestronglyMeasurable
    · filter_upwards with w
      change |cosine μ (2*π*w.1)*cos ((2*π*w.1)*w.2)| ≤ 1
      rw [abs_mul]
      exact mul_le_one₀ (bounded _) (abs_nonneg _) (abs_cos_le_one _)
  calc
    _ = ∫ t, ∫ x, f t x ∂μ ∂P := by
      apply integral_congr_ae
      filter_upwards with t
      simp only [f,integral_const_mul,cosine,pow_two]
    _ = ∫ x, ∫ t, f t x ∂P ∂μ := integral_integral_swap hi
    _ = _ := by
      rw [collision_integral]
      apply integral_congr_ae
      filter_upwards [lattice] with x hx
      obtain ⟨j,rfl⟩ := hx
      exact LatticeFourier.cosine_inversion μ sym lattice j

end GameUniqueness.LatticeParseval
