import MatrixGames.SmoothedRectangularValueLimit
import MatrixGames.BoundedAtomlessPerturbations
import Mathlib.Probability.CDF

/-! Returning from bounded atomless smoothing to the value of the actual
rectangular board, including atomic cell laws. -/
namespace GameUniqueness.RectangularOriginalValue
open MeasureTheory ProbabilityTheory Real Filter Set ActualSupport ActualDeletion PoissonBridge
open BoundedSmoothing RectangularSmallerSide RectangularGaussianTilt
open scoped Topology ENNReal BigOperators

noncomputable def statistic (R C M : ℕ) (σ : ℝ) (z : Flat R C) :=
  (M:ℝ)*Selector.v (readBoard z)/σ

theorem stat_meas (R C M : ℕ) (σ : ℝ) : Measurable (statistic R C M σ) :=
  (measurable_const.mul (Selector.measurable_v.comp (by unfold readBoard; fun_prop))).div_const _

noncomputable def rawLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (R C M : ℕ) (σ : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(law μ R C).map (statistic R C M σ),isProbabilityMeasure_map (stat_meas ..).aemeasurable⟩

noncomputable def affine (a b x : ℝ) := π/2*x + π*sqrt 2*(a-b)/4
private theorem affine_meas (a b : ℝ) : Measurable (affine a b) := by unfold affine; fun_prop

noncomputable def gaussianLimit (a b : ℝ) : ProbabilityMeasure ℝ :=
  stdGaussian.map (affine_meas a b).aemeasurable

private theorem snd_state (μ : Measure ℝ) [IsProbabilityMeasure μ] (R C N : ℕ) (σ : ℝ) :
    (pairLaw μ R C N σ).map measurable_snd.aemeasurable = rawLaw μ R C N σ := by
  apply Subtype.ext
  change (((law μ R C).map (RectangularDrift.state μ)).map (pairState N σ)).map Prod.snd=_
  rw [Measure.map_map measurable_snd (measurable_pairState ..),
    Measure.map_map (measurable_snd.comp (measurable_pairState ..)) (RectangularDrift.measurable_state ..)]
  rfl

private theorem snd_target (a b : ℝ) :
    (shiftedTarget a b).map measurable_snd.aemeasurable=gaussianLimit a b := by
  let shift := fun y : ℝ => y+π*sqrt 2*(a-b)/4
  have hm : Measurable shift := measurable_id.add_const _
  apply Subtype.ext
  change (JointGameLimit.target.toMeasure.map (shiftDecoded a b)).map Prod.snd=_
  rw [Measure.map_map measurable_snd (continuous_shiftDecoded ..).measurable]
  change JointGameLimit.target.toMeasure.map (shift ∘ Prod.snd)=_
  rw [←Measure.map_map hm measurable_snd]
  change (((gaussianReal 0 1).prod (targetValueLaw : Measure ℝ)).map Prod.snd).map shift=_
  rw [Measure.map_snd_prod,measure_univ,one_smul]
  change (((gaussianReal 0 1).map (fun z : ℝ => π/2*z)).map shift)=_
  rw [Measure.map_map hm (measurable_const_mul _)]
  rfl

private theorem value_bound {R C : ℕ} (hr : 0<R) (hc : 0<C)
    (A B : Fin R → Fin C → ℝ) (η : ℝ) (h : ∀ i j, |A i j-B i j|≤η) :
    |Selector.v A-Selector.v B|≤η := by
  letI : Nonempty (Fin R) := ⟨⟨0,hr⟩⟩
  letI : Nonempty (Fin C) := ⟨⟨0,hc⟩⟩
  have comp (U W : Fin R → Fin C → ℝ) (le : ∀ i j, U i j ≤ W i j+η) :
      Selector.v U-η≤Selector.v W := by
    obtain ⟨hp,_⟩ := Selector.optimal U
    apply weak_duality (p:=Selector.p U) (q:=Selector.q W) _ (Selector.optimal W).2
    refine ⟨hp.1,fun j => ?_⟩
    have t := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (le i j) (hp.1.1 i))
    simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hp.1.2,one_mul] at t
    exact sub_le_iff_le_add.mpr ((hp.2 j).trans t)
  have H := comp A B (fun i j => by linarith [(abs_le.mp (h i j)).2])
  have K := comp B A (fun i j => by linarith [(abs_le.mp (h i j)).1])
  rw [abs_le]; constructor <;> linarith

private theorem distance (μ : Measure ℝ) [IsProbabilityMeasure μ] (R C M : ℕ) (hr : 0<R) (hc : 0<C)
    (σ : ℝ) (hσ : 0<σ) (η : ℝ) (hη : 0≤η) :
    levyProkhorovDist (rawLaw (smooth μ η) R C M σ).toMeasure (rawLaw μ R C M σ).toMeasure ≤ (M:ℝ)*η/σ := by
  let I := Fin R×Fin C
  let P := source μ I
  haveI : IsProbabilityMeasure P := ⟨by simp [P,source,Measure.pi_univ]⟩
  have mp (ν : Measure ℝ) [IsProbabilityMeasure ν] : MeasurePreserving (statistic R C M σ)
      (law ν R C) (rawLaw ν R C M σ).toMeasure := ⟨stat_meas ..,rfl⟩
  have q := (mp _).comp (perturbed_pres μ I η)
  have p := (mp _).comp (original_pres μ I)
  let T := (M:ℝ)*η/σ
  have hT : 0≤T := by dsimp [T]; positivity
  have bd (z : I → ℝ×ℝ) :
      dist (statistic R C M σ (perturbed η z)) (statistic R C M σ (original z)) ≤ T := by
    rw [Real.dist_eq,statistic,statistic,←sub_div,←mul_sub,abs_div,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos hσ]
    apply div_le_div_of_nonneg_right _ hσ.le
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
    exact value_bound hr hc _ _ η (fun i j => cell_error hη (z (i,j)))
  have E : {z | T<dist ((statistic R C M σ ∘ perturbed η) z) ((statistic R C M σ ∘ original) z)} = ∅ := by
    ext z; exact iff_false_intro (not_lt.mpr (bd z))
  simpa only [max_self] using levy_coupling P q p T T hT hT (by rw [E,measureReal_empty]; exact hT)

private theorem gaussian_sign (a b : ℝ) :
    (gaussianLimit a b : Measure ℝ).real (Ioi 0)=cdf (gaussianReal 0 1) ((a-b)/sqrt 2) := by
  let d := (a-b)/sqrt 2
  let G := gaussianReal 0 1
  have nneg : G.map Neg.neg = G := GaussianBridge.gaussian_neg.map_eq
  have e : (affine a b) ⁻¹' Ioi 0 = Neg.neg ⁻¹' Iio d := by
    ext x
    change 0<π/2*x+π*sqrt 2*(a-b)/4 ↔ -x<(a-b)/sqrt 2
    rw [lt_div_iff₀ (sqrt_pos.mpr (by norm_num : 0<(2:ℝ)))]
    have hh : π/2*x+π*sqrt 2*(a-b)/4=(π*sqrt 2/4)*(x*sqrt 2+(a-b)) := by
      nlinarith only [congrArg (fun u : ℝ => π*x*u) (sq_sqrt (by norm_num : 0≤(2:ℝ)))]
    rw [hh,mul_pos_iff_of_pos_left (by positivity)]
    rw [neg_mul]
    constructor <;> intro h <;> linarith
  haveI : NoAtoms G := ⟨fun x => gaussianReal_absolutelyContinuous 0 (by norm_num) (measure_singleton x)⟩
  rw [cdf_eq_real]
  change ((G.map (affine a b)) (Ioi 0)).toReal=(G (Iic d)).toReal
  rw [Measure.map_apply (affine_meas ..) measurableSet_Ioi,e,←Measure.map_apply measurable_neg measurableSet_Iio,nneg,
    measure_congr (Iio_ae_eq_Iic (μ:=G) (a:=d))]

private theorem gaussian_boundary (a b : ℝ) : (gaussianLimit a b : Measure ℝ) (frontier (Ioi 0))=0 := by
  rw [frontier_Ioi]
  change ((gaussianReal 0 1).map (affine a b)) {0}=0
  rw [Measure.map_apply (affine_meas ..) (measurableSet_singleton _)]
  apply gaussianReal_absolutelyContinuous 0 (by norm_num)
  apply Set.Subsingleton.measure_zero
  intro x hx y hy
  change π/2*x+π*sqrt 2*(a-b)/4=0 at hx
  change π/2*y+π*sqrt 2*(a-b)/4=0 at hy
  exact mul_left_cancel₀ (by positivity : π/2≠0) (add_right_cancel (hx.trans hy.symm))

/-- Value CLT on the original rectangle, including purely atomic payoffs. -/
theorem critical (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2)
    (M R C : ℕ → ℕ) (pos : ∀ i,0<M i) (rowpos : ∀ i,0<R i) (colpos : ∀ i,0<C i)
    (grow : Tendsto M atTop atTop) (a b : ℝ)
    (rows : Tendsto (fun i => ((R i:ℝ)-(M i:ℝ))/sqrt (M i)) atTop (𝓝 a))
    (cols : Tendsto (fun i => ((C i:ℝ)-(M i:ℝ))/sqrt (M i)) atTop (𝓝 b)) :
    Tendsto (fun i => rawLaw μ (R i) (C i) (M i) σ) atTop (𝓝 (gaussianLimit a b)) := by
  let N := fun i => min (R i) (C i)
  have H := RectangularAtomicValue.smooth_critical μ sym h₂ σ hσ var M R C pos rowpos colpos grow a b rows cols
  have W := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ H continuous_snd
  simp_rw [snd_state,snd_target] at W
  have D := CriticalScaling.dimensions M R C a b grow pos rowpos colpos rows cols
  have ratio := D.inverse
  have inv : Tendsto (fun i => ((N i:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp D.grow)
  have small : Tendsto (fun i => (M i:ℝ)*radius (N i)/σ) atTop (𝓝 0) := by
    have H := (ratio.mul inv).div_const σ
    rw [mul_zero,zero_div] at H
    apply H.congr' (.of_forall fun i => ?_)
    unfold radius
    change (M i:ℝ)/(N i:ℝ)*(N i:ℝ)⁻¹/σ=_
    ring
  let e := homeomorph_probabilityMeasure_levyProkhorov (Ω:=ℝ)
  apply e.symm.continuous.continuousAt.tendsto.comp ((e.continuous.continuousAt.tendsto.comp W).congr_dist ?_)
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ small
  exact .of_forall fun i => distance μ (R i) (C i) (M i) (rowpos i) (colpos i) σ hσ (radius (N i))
    (radius_pos (lt_min (rowpos i) (colpos i))).le

/-- The row player's strict winning probability, with zero-valued boards
excluded at finite size. -/
theorem win (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2)
    (M R C : ℕ → ℕ) (pos : ∀ i,0<M i) (rowpos : ∀ i,0<R i) (colpos : ∀ i,0<C i)
    (grow : Tendsto M atTop atTop) (a b : ℝ)
    (rows : Tendsto (fun i => ((R i:ℝ)-(M i:ℝ))/sqrt (M i)) atTop (𝓝 a))
    (cols : Tendsto (fun i => ((C i:ℝ)-(M i:ℝ))/sqrt (M i)) atTop (𝓝 b)) :
    Tendsto (fun i => (law μ (R i) (C i)).real {z | 0<Selector.v (readBoard z)}) atTop
      (𝓝 (cdf (gaussianReal 0 1) ((a-b)/sqrt 2))) := by
  have W := critical μ sym h₂ σ hσ var M R C pos rowpos colpos grow a b rows cols
  have G := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' W (gaussian_boundary a b)
  have H := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp G
  rw [←gaussian_sign a b]
  apply H.congr' (.of_forall fun i => ?_)
  change (((law μ (R i) (C i)).map (statistic (R i) (C i) (M i) σ)) (Ioi 0)).toReal=_
  rw [Measure.map_apply (stat_meas ..) measurableSet_Ioi]
  congr 2
  ext z
  change 0<(M i:ℝ)*Selector.v (readBoard z)/σ ↔ 0<Selector.v (readBoard z)
  rw [div_pos_iff_of_pos_right hσ,mul_pos_iff_of_pos_left (Nat.cast_pos.mpr (pos i))]

end GameUniqueness.RectangularOriginalValue
