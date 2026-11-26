import MatrixGames.CoupledFourierBands
import MatrixGames.JointLimitFromStrategyShape

/-! Uniform projection local limits for varying payoff laws linked to a fixed symmetric
law by couplings of vanishing mean-square discrepancy. -/
namespace GameUniqueness.CoupledProjection
open Filter Set MeasureTheory ProbabilityTheory Real WeightedChar Projection CentralCDF StrategyThreshold ValueFromShape
open scoped Topology BigOperators NNReal ENNReal

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (Vpos : 0 < ∫ x : ℝ, x^2 ∂μ)
    (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    (sν : ∀ n, MeasurePreserving (fun x : ℝ => -x) (ν n) (ν n))
    (Q : ℕ → Measure (ℝ×ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (mx : ∀ n, MeasurePreserving Prod.fst (Q n) (ν n))
    (my : ∀ n, MeasurePreserving Prod.snd (Q n) μ)
    (hD : ∀ n, MemLp (fun z : ℝ×ℝ => z.1-z.2) 2 (Q n))
    (hcost : Tendsto (fun n => ∫ z : ℝ×ℝ, (z.1-z.2)^2 ∂Q n) atTop (𝓝 0))

include sym h₂ Vpos sν mx my hD hcost

private theorem band (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hpos : ∀ n, 0 < N n)
    (v : (n : ℕ) → Fin (N n) → ℝ) (unit : ∀ n, ∑ j, (v n j)^2 = 1)
    (P : (n : ℕ) → Measure (Fin (N n) × ℝ)) [∀ n, IsProbabilityMeasure (P n)]
    (idx : ∀ n j, ((P n).map Prod.fst).real {j} = (N n : ℝ)⁻¹)
    (gauss : ∀ n, (P n).map Prod.snd = ProbabilityTheory.gaussianReal 0 1)
    (cost : Tendsto (fun n => ∫ w, |Real.sqrt (N n)*v n w.1-Real.sqrt 2*max w.2 0| ∂P n)
      atTop (𝓝 0))
    (T : ℝ) (hT : 0 < T) :
    Tendsto (fun n => ∫ u : ℝ, ‖FourierLimit.cut T (N n) (charFun (projectionLaw (ν n) (v n))) u -
      ((Real.exp (-(u^2/2)*(∫ x : ℝ, x^2 ∂μ)) : ℝ):ℂ)‖) atTop (𝓝 0) := by
  let V := ∫ x : ℝ, x^2 ∂μ
  obtain ⟨d,hd,small⟩ := DirectionCoupling.infinitesimal_from_couplings N hN hpos v unit P idx gauss cost
  let b (n : ℕ) (j : Fin (N n)) := Real.sqrt (N n)*v n j
  obtain ⟨l,hl,L,hL,p,hp,hmass⟩ := CoupledBands.common_window μ Vpos ν Q mx my hD hcost
  obtain ⟨η₀,hη₀,r,hr,A,hA,Hlow⟩ := CoupledBands.low_window hl hL hp
  obtain ⟨η,hη,c,hc,Hmid⟩ := CoupledBands.middle_window hl hL hp r T hr hT
  have igR : Integrable (fun u : ℝ => Real.exp (-(u^2/2)*V)) := by
    convert integrable_exp_neg_mul_sq (half_pos Vpos) using 2 with u
    congr 1; ring
  have igC : Integrable (fun u : ℝ => ((Real.exp (-(u^2/2)*V) : ℝ):ℂ)) := igR.ofReal
  have hs (n) : 0 < Real.sqrt (N n) := Real.sqrt_pos.mpr (by exact_mod_cast hpos n)
  have arg (n) (u : ℝ) (j) : (u/Real.sqrt (N n))*b n j = u*v n j := by
    dsimp [b]; field_simp [(hs n).ne']; ring
  refine FourierLimit.expanding_band_L1 N hN _ _ ?_ igC
    (projection_charFun_tendsto_coupled μ sym ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 h₂) ν sν Q mx my hD hcost v unit d hd small) r T A c hT hA hc ?_ ?_
  · intro n
    rw [funext (projection_charFun (ν n) (v n))]
    exact Finset.measurable_prod Finset.univ (fun j _ =>
      measurable_charFun.comp (measurable_id.mul_const (v n j)))
  · filter_upwards [cost.eventually_lt_const hη₀,hmass] with n hshape hm
    intro u hu
    have harg : |u/Real.sqrt (N n)| ≤ r := by
      rw [abs_div,abs_of_pos (hs n)]; exact (div_le_iff₀ (hs n)).mpr hu
    have H := Hlow (ν n) (sν n) hm (hpos n) (b n) (P n) (idx n) (gauss n) hshape.le _ harg
    simp only [arg, ← projection_charFun] at H
    apply H.trans_eq
    congr 1
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg (N n))]
    field_simp [show (N n:ℝ) ≠ 0 by exact_mod_cast (hpos n).ne']; ring
  · filter_upwards [cost.eventually_lt_const hη,hmass] with n hshape hm
    intro u hl hu
    have harg₁ : r ≤ |u/Real.sqrt (N n)| := by
      rw [abs_div,abs_of_pos (hs n)]; exact (le_div_iff₀ (hs n)).mpr hl
    have harg₂ : |u/Real.sqrt (N n)| ≤ T := by
      rw [abs_div,abs_of_pos (hs n)]; exact (div_le_iff₀ (hs n)).mpr hu
    simpa only [arg,projection_charFun] using Hmid (ν n) (sν n) hm (hpos n) (b n) (P n) (idx n) (gauss n)
      hshape.le _ harg₁ harg₂

private theorem intervals (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hpos : ∀ n, 0 < N n)
    (v : (n : ℕ) → Fin (N n) → ℝ) (unit : ∀ n, ∑ j, (v n j)^2 = 1)
    (P : (n : ℕ) → Measure (Fin (N n) × ℝ)) [∀ n, IsProbabilityMeasure (P n)]
    (idx : ∀ n j, ((P n).map Prod.fst).real {j} = (N n : ℝ)⁻¹)
    (gauss : ∀ n, (P n).map Prod.snd = gaussianReal 0 1)
    (cost : Tendsto (fun n => ∫ w, |sqrt (N n)*v n w.1-sqrt 2*max w.2 0| ∂P n)
      atTop (𝓝 0)) (a b : ℝ) (hab : a ≤ b) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℝ, sqrt (N n)*
      |FejerSmoothing.intervalMass (BandScaling.dilate (sqrt (N n)) (WeightedChar.projectionLaw (ν n) (v n))) a b z -
       FejerSmoothing.intervalMass (BandScaling.dilate (sqrt (N n)) (gaussianReal 0 ⟨_,Vpos.le⟩)) a b z| ≤ ε := by
  let V : ℝ≥0 := ⟨_,Vpos.le⟩
  letI (n : ℕ) : IsProbabilityMeasure (WeightedChar.projectionLaw (ν n) (v n)) := by
    unfold WeightedChar.projectionLaw
    apply isProbabilityMeasure_map
    apply Measurable.aemeasurable
    fun_prop
  have hg : Integrable (fun u : ℝ => Real.exp (-(u^2/2)*(V:ℝ))) := by
    convert integrable_exp_neg_mul_sq (half_pos Vpos) using 2 with u
    congr 1
    change -(u^2/2)*(∫ x : ℝ, x^2 ∂μ) = _
    ring
  apply LocalLimit.interval_of_band _ _ _ N hpos _ a b hab
  · rw [show charFun (gaussianReal 0 V) = (fun t : ℝ => ((Real.exp (-(t^2/2)*(V:ℝ)):ℝ):ℂ)) from
      funext (reference_charFun V)]
    exact hg.ofReal
  · intro T ht
    simp_rw [reference_charFun]
    exact band μ sym h₂ Vpos ν sν Q mx my hD hcost N hN hpos v unit P idx gauss cost T ht


theorem interval_density (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hpos : ∀ n, 0 < N n)
    (v : (n : ℕ) → Fin (N n) → ℝ) (unit : ∀ n, ∑ j, (v n j)^2 = 1)
    (P : (n : ℕ) → Measure (Fin (N n) × ℝ)) [∀ n, IsProbabilityMeasure (P n)]
    (idx : ∀ n j, ((P n).map Prod.fst).real {j} = (N n : ℝ)⁻¹)
    (gauss : ∀ n, (P n).map Prod.snd = gaussianReal 0 1)
    (cost : Tendsto (fun n => ∫ w, |sqrt (N n)*v n w.1-sqrt 2*max w.2 0| ∂P n)
      atTop (𝓝 0)) {L : ℝ} (hL : 0 < L) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℝ,
      |sqrt (N n)*(WeightedChar.projectionLaw (ν n) (fun j => sqrt (N n)*v n j)).real (Icc z (z+L)) -
        L*gaussianPDFReal 0 ⟨_,Vpos.le⟩ (z/sqrt (N n))| ≤ ε := by
  let V : ℝ≥0 := ⟨_,Vpos.le⟩
  have hV : V ≠ 0 := by
    intro h
    have h' := congrArg (fun x : ℝ≥0 => (x:ℝ)) h
    exact Vpos.ne' h'
  have hr (n) : 0 < sqrt (N n) := sqrt_pos.mpr (by exact_mod_cast hpos n)
  have hlarge : Tendsto (fun n => sqrt (N n)) atTop atTop := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0 < 1/(2:ℝ))).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN)
  have H := density_of_interval_comparison (fun n => WeightedChar.projectionLaw (ν n) (v n)) V hV
    (fun n => sqrt (N n)) hr hlarge hL
    (intervals μ sym h₂ Vpos ν sν Q mx my hD hcost N hN hpos v unit P idx gauss cost 0 L hL.le)
  simpa only [dilate_projectionLaw] using H

theorem pass_rates (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hpos : ∀ n, 0 < N n)
    (v : (n : ℕ) → Fin (N n) → ℝ) (unit : ∀ n, ∑ j, (v n j)^2 = 1)
    (P : (n : ℕ) → Measure (Fin (N n) × ℝ)) [∀ n, IsProbabilityMeasure (P n)]
    (idx : ∀ n j, ((P n).map Prod.fst).real {j} = (N n : ℝ)⁻¹)
    (gauss : ∀ n, (P n).map Prod.snd = gaussianReal 0 1)
    (cost : Tendsto (fun n => ∫ w, |sqrt (N n)*v n w.1-sqrt 2*max w.2 0| ∂P n) atTop (𝓝 0))
    (M ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : ℝ, |s| ≤ M →
      let law := WeightedChar.projectionLaw (ν n) (fun j => sqrt (N n)*v n j)
      let slope := gaussianPDFReal 0 ⟨_,Vpos.le⟩ 0
      |sqrt (N n)*(law.real (Iic s)-1/2)-s*slope| ≤ ε ∧
      |sqrt (N n)*(law.real (Iio s)-1/2)-s*slope| ≤ ε := by
  let r := fun n => sqrt (N n)
  let proj := fun n => WeightedChar.projectionLaw (ν n) (fun j => r n*v n j)
  let q := gaussianPDFReal 0 ⟨_,Vpos.le⟩ 0
  letI (n : ℕ) : IsProbabilityMeasure (proj n) := by
    dsimp [proj,WeightedChar.projectionLaw]
    apply isProbabilityMeasure_map
    apply Measurable.aemeasurable
    fun_prop
  have hr (n) : 0 < r n := sqrt_pos.mpr (by exact_mod_cast hpos n)
  apply central_cdf_of_intervals proj (fun n => projection_symmetric (ν n) (sν n) _) r (fun n => (hr n).le)
    q (gaussianPDFReal_nonneg ..) _ _ M ε hε
  · intro s hs η hη
    filter_upwards [interval_density μ sym h₂ Vpos ν sν Q mx my hD hcost N hN hpos v unit
      P idx gauss cost hs η hη] with n hn
    simpa [r,proj,q] using hn 0
  · intro η hη
    filter_upwards [intervals μ sym h₂ Vpos ν sν Q mx my hD hcost N hN hpos v unit P idx gauss
      cost 0 0 le_rfl η hη] with n hn z
    have H := hn z
    letI : NoAtoms (gaussianReal 0 (⟨_,Vpos.le⟩ : ℝ≥0)) := ⟨fun x =>
      gaussianReal_absolutelyContinuous 0 (v := ⟨_,Vpos.le⟩)
        (fun he => Vpos.ne' (congrArg NNReal.toReal he)) (measure_singleton x)⟩
    have gz (x : ℝ) : (gaussianReal 0 ⟨_,Vpos.le⟩).real {x} = 0 := by simp [measureReal_def]
    rw [Projection.dilated_window (gaussianReal 0 ⟨_,Vpos.le⟩) (hr n) z 0] at H
    simp only [Projection.dilate_projectionLaw,FejerSmoothing.intervalMass,add_zero,Icc_self,
      zero_div,gz,sub_zero,abs_of_nonneg measureReal_nonneg] at H
    exact H

private theorem simplex_pass (N : ℕ → ℕ) (grow : Tendsto N atTop atTop) (hn : ∀ n, 0 < N n)
    (v : (n : ℕ) → Fin (N n) → ℝ) (unit : ∀ n, ∑ j, (v n j)^2 = 1)
    (mass : ∀ n, 0 < ∑ j, v n j)
    (P : (n : ℕ) → Measure (Fin (N n) × ℝ)) [∀ n, IsProbabilityMeasure (P n)]
    (idx : ∀ n j, ((P n).map Prod.fst).real {j} = (N n:ℝ)⁻¹)
    (gauss : ∀ n, (P n).map Prod.snd = gaussianReal 0 1)
    (cost : Tendsto (fun n => ∫ t, |sqrt (N n)*v n t.1-sqrt 2*max t.2 0| ∂P n) atTop (𝓝 0))
    (Y : ℕ → ℝ) (y : ℝ) (Ylim : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun n => sqrt (N n)*((WeightedChar.projectionLaw (ν n) (fun j => v n j/(∑ i, v n i))).real
      (Iic (Y n/N n))-1/2)) atTop (𝓝 ((y/sqrt π)*gaussianPDFReal 0 ⟨_,Vpos.le⟩ 0)) := by
  let b := fun n (j : Fin (N n)) => sqrt (N n)*v n j
  let m := fun n => (∑ j, b n j)/(N n)
  let f := gaussianPDFReal 0 ⟨_,Vpos.le⟩ 0
  have ml : Tendsto m atTop (𝓝 (1/sqrt π)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun n => dist_nonneg) _ cost
    exact fun n => mean_error (b n) (P n) (idx n) (gauss n)
  have yl : Tendsto (fun n => Y n*m n) atTop (𝓝 (y*(1/sqrt π))) := Ylim.mul ml
  let M := |y*(1/sqrt π)|+1
  have bounds : ∀ᶠ n in atTop, |Y n*m n| ≤ M := by
    have h := yl.abs.eventually_lt_const (show |y*(1/sqrt π)| < M by dsimp [M]; linarith)
    exact h.mono (fun n h => h.le)
  have e (n : ℕ) : (WeightedChar.projectionLaw (ν n) (fun j => v n j/(∑ i, v n i))).real
      (Iic (Y n/N n)) = (WeightedChar.projectionLaw (ν n) (b n)).real (Iic (Y n*m n)) :=
    cdf_rescale (ν n) (hn n) _ (mass n) (Y n)
  have err : Tendsto (fun n => sqrt (N n)*((WeightedChar.projectionLaw (ν n) (b n)).real (Iic (Y n*m n))-1/2)-Y n*m n*f)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have loc := pass_rates μ sym h₂ Vpos ν sν Q mx my hD hcost N grow hn v unit P idx gauss cost M (ε/2) (half_pos hε)
    filter_upwards [bounds,loc] with n hb hh
    rw [Real.dist_eq,sub_zero]
    exact ((hh _ hb).1).trans_lt (half_lt_self hε)
  simp_rw [e]
  have lim : Tendsto (fun n => Y n*m n*f) atTop (𝓝 (y*(1/sqrt π)*f)) := yl.mul_const f
  have H := err.add lim
  simpa only [sub_add_cancel,zero_add,←div_eq_mul_one_div] using H

theorem compact_pass (R ε : ℝ) (he : 0 < ε) :
    ∃ η>0, ∀ᶠ n : ℕ in atTop, ∀ w : Fin (n+1) → ℝ, Close w η →
      ∀ y ∈ Icc (-R) R, |centeredPass (ν n) w y - JointGameLimit.slope ⟨_,Vpos.le⟩*y| < ε := by
  classical
  simp only [eventually_atTop]
  by_contra! H
  have bad (j : ℕ) := H (1/((j:ℝ)+1)) (by positivity) j
  choose J hJ w hw y hy fail using bad
  obtain ⟨x,_,φ,inc,cv⟩ := isCompact_Icc.tendsto_subseq hy
  unfold Close at hw
  choose u P unit mass eqn idx gauss cost using hw
  have gj : Tendsto J atTop atTop := tendsto_atTop_mono hJ tendsto_id
  let j := fun i => J (φ i)
  have gj' : Tendsto j atTop atTop := gj.comp inc.tendsto_atTop
  have grow : Tendsto (fun i => j i+1) atTop atTop := tendsto_atTop_mono (fun _ => Nat.le_succ _) gj'
  have cz := squeeze_zero (fun i => integral_nonneg (fun _ => abs_nonneg _)) cost
    tendsto_one_div_add_atTop_nhds_zero_nat
  have lim := simplex_pass μ sym h₂ Vpos (fun i => ν (j i)) (fun i => sν (j i))
    (fun i => Q (j i)) (fun i => mx (j i)) (fun i => my (j i)) (fun i => hD (j i))
    (hcost.comp gj') (fun i => j i+1) grow (fun i => Nat.succ_pos _)
    (fun i => u (φ i)) (fun i => unit (φ i)) (fun i => mass (φ i))
    (fun i => (P (φ i) : Measure (Fin (J (φ i)+1) × ℝ)))
    (fun i => idx (φ i)) (fun i => gauss (φ i)) (cz.comp inc.tendsto_atTop)
    (fun i => y (φ i)) x cv
  let a := JointGameLimit.slope ⟨_,Vpos.le⟩
  have eqSlope : (x/sqrt π)*gaussianPDFReal 0 ⟨_,Vpos.le⟩ 0 = a*x := by
    dsimp [a,JointGameLimit.slope]; ring
  rw [eqSlope] at lim
  have dlim := lim.sub (cv.const_mul a)
  rw [sub_self] at dlim
  obtain ⟨i,good⟩ := (Metric.tendsto_nhds.mp dlim ε he).exists
  rw [Real.dist_eq,sub_zero] at good
  have bad' := fail (φ i)
  rw [eqn (φ i)] at bad'
  exact (not_lt_of_ge bad') good

end GameUniqueness.CoupledProjection
