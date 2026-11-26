import MatrixGames.LowFrequencyDamping

/-! Common Fourier damping for symmetric payoff laws in a mean-square coupling. -/
namespace GameUniqueness.CoupledBands
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

theorem common_window (μ : Measure ℝ) [IsProbabilityMeasure μ] (hv : 0 < ∫ x : ℝ, x^2 ∂μ)
    (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    (Q : ℕ → Measure (ℝ×ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (mx : ∀ n, MeasurePreserving Prod.fst (Q n) (ν n))
    (my : ∀ n, MeasurePreserving Prod.snd (Q n) μ)
    (hD : ∀ n, MemLp (fun z : ℝ×ℝ => z.1-z.2) 2 (Q n))
    (hcost : Tendsto (fun n => ∫ z : ℝ×ℝ, (z.1-z.2)^2 ∂Q n) atTop (𝓝 0)) :
    ∃ l > 0, ∃ L > 0, ∃ p > 0, ∀ᶠ n in atTop, p ≤ (ν n).real (LowFrequency.window l L) := by
  obtain ⟨l,L,hl,hL,hm⟩ := MiddleFrequency.positive_window μ (LowFrequency.nontriv_of_second_pos μ hv)
  let d := l/2
  let a := μ.real (LowFrequency.window l L)
  have ha : 0 < a := hm
  have hd : 0 < d := half_pos hl
  refine ⟨d,hd,L+d,add_pos hL hd,a/2,half_pos ha,?_⟩
  filter_upwards [hcost.eventually_lt_const (mul_pos (sq_pos_of_pos hd) (half_pos ha))] with n hn
  let D : Set (ℝ×ℝ) := Prod.snd ⁻¹' LowFrequency.window l L
  let E : Set (ℝ×ℝ) := Prod.fst ⁻¹' LowFrequency.window d (L+d)
  let F := {z : ℝ×ℝ | d^2 ≤ (z.1-z.2)^2}
  have incl : D ⊆ E ∪ F := by
    intro z hz
    by_cases h : d^2 ≤ (z.1-z.2)^2
    · exact Or.inr h
    · left
      have hloss : |z.1-z.2| < d := by
        apply (sq_lt_sq₀ (abs_nonneg _) hd.le).mp
        simpa only [sq_abs] using lt_of_not_ge h
      have he := abs_lt.mp ((abs_abs_sub_abs_le_abs_sub z.1 z.2).trans_lt hloss)
      change l ≤ |z.2| ∧ |z.2| ≤ L at hz
      change d ≤ |z.1| ∧ |z.1| ≤ L+d
      dsimp [d] at *
      constructor <;> linarith [hz.1,hz.2,he.1,he.2]
  have mk := mul_meas_ge_le_integral_of_nonneg (f := fun z : ℝ×ℝ => (z.1-z.2)^2)
    (ae_of_all _ fun z => sq_nonneg _) (hD n).integrable_sq (d^2)
  have small : (Q n).real F < a/2 := lt_of_mul_lt_mul_left (mk.trans_lt hn) (sq_nonneg _)
  have mass := (measureReal_mono (μ := Q n) incl).trans (measureReal_union_le (μ := Q n) E F)
  have eD : (Q n).real D = a := congrArg ENNReal.toReal
    ((my n).measure_preimage (LowFrequency.window_measurable ..).nullMeasurableSet)
  have eE : (Q n).real E = (ν n).real (LowFrequency.window d (L+d)) := congrArg ENNReal.toReal
    ((mx n).measure_preimage (LowFrequency.window_measurable ..).nullMeasurableSet)
  rw [←eE]
  linarith

theorem low_window {l L p : ℝ} (hl : 0 < l) (hL : 0 < L) (hp : 0 < p) :
    ∃ η > 0, ∃ r > 0, ∃ A > 0, ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      MeasurePreserving (fun x : ℝ => -x) μ μ → p ≤ μ.real (LowFrequency.window l L) →
      ∀ {n : ℕ}, 0 < n → ∀ (b : Fin n → ℝ)
      (P : Measure (Fin n × ℝ)) [IsProbabilityMeasure P],
      (∀ j : Fin n, (P.map Prod.fst).real {j} = (n:ℝ)⁻¹) →
      P.map Prod.snd = gaussianReal 0 1 →
      (∫ w : Fin n × ℝ, |b w.1-Real.sqrt 2*max w.2 0| ∂P) ≤ η →
      ∀ t, |t| ≤ r → ‖∏ j, charFun μ (t*b j)‖ ≤ Real.exp (-A*n*t^2) := by
  let s := (gaussianReal 0 1).real (Icc 1 2)
  have hs : 0 < s := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    intro h
    have := gaussianReal_absolutelyContinuous' 0 (show (1 : NNReal) ≠ 0 by norm_num) h
    norm_num [Real.volume_Icc] at this
  let k := (2/Real.pi^2*l^2)*p
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨s/4,by positivity,Real.pi/(2*L)/4,by positivity,k*((1:ℝ)/2)^2*(s/2),by positivity,?_⟩
  intro μ _ sym hmass n hn b P _ hi hz hshape t ht
  obtain ⟨S,hS,hcard⟩ := LowFrequency.halfNormal_window_fraction hn b P hi hz hshape
  apply LowFrequency.weighted_product μ _ hk.le (by norm_num) (by norm_num : (0:ℝ)<4) b S hS hcard ht
  intro u hu
  apply (LowFrequency.window_quadratic μ sym hl.le hL hu).trans (Real.exp_le_exp.mpr ?_)
  dsimp only [k]
  nlinarith only [mul_le_mul_of_nonneg_right hmass (show 0 ≤ 2/Real.pi^2*l^2*u^2 by positivity)]

theorem middle_window {l L p : ℝ} (hl : 0 < l) (hL : 0 < L) (hp : 0 < p)
    (t₀ T : ℝ) (ht₀ : 0 < t₀) (hT : 0 < T) :
    ∃ η > 0, ∃ c > 0, ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      MeasurePreserving (fun x : ℝ => -x) μ μ → p ≤ μ.real (LowFrequency.window l L) →
      ∀ {n : ℕ}, 0 < n → ∀ (b : Fin n → ℝ)
      (P : Measure (Fin n × ℝ)) [IsProbabilityMeasure P],
      (∀ j : Fin n, (P.map Prod.fst).real {j} = (n:ℝ)⁻¹) →
      P.map Prod.snd = ProbabilityTheory.gaussianReal 0 1 →
      (∫ w : Fin n × ℝ, |b w.1 - Real.sqrt 2*max w.2 0| ∂P) ≤ η →
      ∀ t, t₀ ≤ |t| → |t| ≤ T → ‖∏ j, charFun μ (t*b j)‖ ≤ Real.exp (-c*n) := by
  let D := {x : ℝ | l ≤ |x| ∧ |x| ≤ L}
  let d := (1-Real.exp (-(2*t₀*l)^2))/4
  have hd : 0 < d := div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
    have : 0 < 2*t₀*l := by positivity
    exact neg_neg_of_pos (sq_pos_of_pos this)))) (by norm_num)
  let U := 2*T*L
  have hU : 0 < U := by dsimp [U]; positivity
  refine ⟨d/U,div_pos hd hU,d*p/4,div_pos (mul_pos hd hp) (by norm_num),?_⟩
  intro μ _ sym hmass n hn b P _ hi hz hcost t hlow hupp
  have meas : MeasurableSet D := (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)
  have damp : -(n*d*μ.real D)/4 ≤ -(d*p/4)*n := by
    change p ≤ μ.real D at hmass
    nlinarith only [mul_le_mul_of_nonneg_left hmass (mul_nonneg (Nat.cast_nonneg n) hd.le)]
  apply (MiddleFrequency.product_bound μ sym b t d D meas ?_).trans (Real.exp_le_exp.mpr damp)
  intro x hx
  let u := 2*t*x
  have habs : |u| = 2 * |t| * |x| := by simp [u,abs_mul]
  have hlw : 2*t₀*l ≤ |u| := by rw [habs]; gcongr; exact hx.1
  have hup : |u| ≤ U := by dsimp only [U]; rw [habs]; gcongr; exact hx.2
  have hex : Real.exp (-(u^2)) ≤ Real.exp (-(2*t₀*l)^2) := by
    apply Real.exp_le_exp.mpr
    have H := pow_le_pow_left₀ (by positivity : 0 ≤ 2*t₀*l) hlw 2
    rw [sq_abs] at H
    linarith
  have H := HalfNormal.empirical_cos_coupling b P hi hz u
  have H' := (le_abs_self _).trans H
  have hA := mul_le_mul_of_nonneg_left hcost (abs_nonneg u)
  have hB := mul_le_mul_of_nonneg_right hup (div_nonneg hd.le hU.le)
  have hc : U*(d/U) = d := by field_simp
  have hmean : (∑ j, Real.cos (u*b j))/(n:ℝ) ≤ 1-d := by
    dsimp only [d] at *
    linarith
  have hsum := (div_le_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))).mp hmean
  have he (j : Fin n) : (2*(t*b j))*x = u*b j := by dsimp [u]; ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one]
  linarith

end GameUniqueness.CoupledBands
