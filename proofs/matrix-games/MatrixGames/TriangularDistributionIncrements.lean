import MatrixGames.TriangularJointLimitFromShape
import MatrixGames.CoupledProjectionLocalLimits

namespace GameUniqueness.TriangularIncrement
open MeasureTheory ProbabilityTheory Real Filter Set ValueFromShape ActualSupport ActualDeletion
open scoped Topology NNReal

private theorem density_lower (V : ℝ≥0) {x b : ℝ} (hx : 0≤x) (hb : x≤b) :
    gaussianPDFReal 0 V b ≤ gaussianPDFReal 0 V x := by
  simp only [gaussianPDFReal,sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg (sq_le_sq' (by linarith) hb)) (by positivity)

private theorem cdf_increment (ν : Measure ℝ) [IsFiniteMeasure ν] {x y z L : ℝ}
    (hx : x<z) (hy : z+L≤y) (hxy : x≤y) :
    ν.real (Icc z (z+L)) ≤ ν.real (Iic y)-ν.real (Iic x) := by
  have sub : Iic x ∪ Icc z (z+L) ⊆ Iic y := by
    rintro u (h|h)
    · exact h.trans hxy
    · exact h.2.trans hy
  have h := measureReal_mono (μ := ν) sub
  have dis : Disjoint (Iic x) (Icc z (z+L)) := disjoint_left.mpr
    (fun u h k => (not_lt.mpr (k.1.trans h)) hx)
  rw [measureReal_union dis measurableSet_Icc] at h
  linarith


/-- A single shape tolerance gives a positive unit increment throughout the
moderate range, uniformly along a mean-square convergent sequence. -/
theorem uniform_increment (μ : Measure ℝ) [IsProbabilityMeasure μ] (ν : ℕ → Measure ℝ)
    [∀ n, IsProbabilityMeasure (ν n)] (σ : ℝ) (h : TriangularTransfer.Model μ ν σ) :
    ∃ κ>0, ∃ η>0, ∀ᶠ n : ℕ in atTop, ∀ w : Fin (n+1) → ℝ, Close w η →
      ∀ x : ℝ, 0≤x → x≤sqrt (n+1:ℕ) →
        κ ≤ centeredPass (ν n) w (x+1)-centeredPass (ν n) w x := by
  have hV : 0 < ∫ x : ℝ, x^2 ∂μ := h.variance ▸ sq_pos_of_pos h.positive
  let m₀ := 1/sqrt π
  let L := m₀/8
  let U := 2*m₀+L
  let V : ℝ≥0 := ⟨_,hV.le⟩
  have hm₀ : 0<m₀ := by dsimp [m₀]; positivity
  have hL : 0<L := by dsimp [L]; positivity
  have hV' : V≠0 := by
    intro h
    have H : (V:ℝ)=0 := by rw [h]; rfl
    exact hV.ne' H
  let κ := L*gaussianPDFReal 0 V U/2
  have hκ : 0<κ := half_pos (mul_pos hL (gaussianPDFReal_pos _ _ _ hV'))
  refine ⟨κ,hκ,?_⟩
  classical
  simp only [eventually_atTop]
  by_contra! Hbad
  have bad (n : ℕ) := Hbad (1/((n:ℝ)+1)) (by positivity) n
  choose J hj w hw x hx hxs poor using bad
  let N := fun n => J n+1
  have hN (n : ℕ) : n+1≤N n := Nat.succ_le_succ (hj n)
  have growJ : Tendsto J atTop atTop := tendsto_atTop_mono hj tendsto_id
  unfold Close at hw
  choose u P unit mass eqn idx gauss cost using hw
  let b := fun n (j : Fin (N n)) => sqrt (N n)*u n j
  let m := fun n => (∑ i, b n i)/(N n)
  let ρ := fun n => WeightedChar.projectionLaw (ν (J n)) (b n)
  letI (n : ℕ) : IsProbabilityMeasure (ρ n) := by
    dsimp [ρ,WeightedChar.projectionLaw]
    apply isProbabilityMeasure_map
    apply Measurable.aemeasurable
    fun_prop
  have grow : Tendsto N atTop atTop := tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (hN n)) tendsto_id
  have cz := squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _)) cost
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ml : Tendsto m atTop (𝓝 m₀) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => StrategyThreshold.mean_error (b n) _ (idx n) (gauss n)) cz
  letI (n : ℕ) : IsProbabilityMeasure (h.coupling (J n)) := h.probability _
  have loc := CoupledProjection.interval_density μ h.symmetric h.second hV (fun n => ν (J n))
    (fun n => h.symmetricRows (J n)) (fun n => h.coupling (J n))
    (fun n => h.fst _) (fun n => h.snd _) (fun n => h.difference _) (h.cost.comp growJ)
    N grow (fun n => Nat.succ_pos _) u unit (fun n => (P n : Measure _)) idx gauss cz hL κ hκ
  have lo := ml.eventually_const_lt (show m₀/2 < m₀ by linarith)
  have hi := ml.eventually_lt_const (show m₀ < 2*m₀ by linarith)
  obtain ⟨n,hl,hm,hm'⟩ := (loc.and (lo.and hi)).exists
  let s := sqrt (N n:ℝ)
  have hs : 1≤s := by
    have nn : (1:ℝ)≤N n := by exact_mod_cast (show 1≤N n by have := hN n; omega)
    simpa [s] using Real.sqrt_le_sqrt nn
  have hs' : 0<s := zero_lt_one.trans_le hs
  let z := x n*m n+L
  have mm : 0 ≤ m n := by linarith
  have hz : 0≤z := add_nonneg (mul_nonneg (hx n) mm) hL.le
  have upper : z/s ≤ U := by
    apply (div_le_iff₀ hs').2
    have x1 := mul_le_mul (hxs n) hm'.le mm (by dsimp [s] at hs'; exact hs'.le)
    have x2 := mul_le_mul_of_nonneg_left hs hL.le
    dsimp [U,z]
    change x n*m n+L ≤ (2*m₀+L)*s
    change x n*m n ≤ s*(2*m₀) at x1
    nlinarith only [x1,x2]
  have low := density_lower V (div_nonneg hz hs'.le) upper
  have h := (abs_le.mp (hl z)).1
  change -κ ≤ s*(ρ n).real (Icc z (z+L))-L*gaussianPDFReal 0 V (z/s) at h
  have lb : κ ≤ s*(ρ n).real (Icc z (z+L)) := by
    have v := mul_le_mul_of_nonneg_left low hL.le
    dsimp [κ] at h ⊢
    linarith
  have diff := cdf_increment (ρ n) (x := x n*m n) (y := (x n+1)*m n) (z := z) (L := L)
    (by dsimp [z]; linarith) (by dsimp [z,L] at *; linarith) (by linarith)
  have actual := poor n
  rw [eqn n] at actual
  simp only [centeredPass] at actual
  rw [StrategyThreshold.cdf_rescale (ν (J n)) (Nat.succ_pos (J n)) (u n) (mass n) (x n+1),
    StrategyThreshold.cdf_rescale (ν (J n)) (Nat.succ_pos (J n)) (u n) (mass n) (x n)] at actual
  change s*((ρ n).real (Iic ((x n+1)*m n))-1/2)-s*((ρ n).real (Iic (x n*m n))-1/2)<κ at actual
  linarith only [lb,mul_le_mul_of_nonneg_left diff hs'.le,actual]

end GameUniqueness.TriangularIncrement

