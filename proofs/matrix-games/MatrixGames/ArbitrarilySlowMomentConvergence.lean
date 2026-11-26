import MatrixGames.ArbitrarilySlowValueConvergence
import MatrixGames.CoupledValueMomentBounds
import MatrixGames.VarianceNormalizedGameLimits

/-! Simultaneously slow fixed-order value moments and value CDFs along a
single subsequence for a single smooth variance-one symmetric law. -/
namespace GameUniqueness.FixedSlowMoments
open MeasureTheory ProbabilityTheory Filter Set Real SmoothedTightWitness FixedSlowRate
open SlowMomentCoupling (moment)
open scoped ENNReal BigOperators Topology Classical

noncomputable def targetMoment (s : ℝ) : ℝ := (π/2)^s * ∫ x : ℝ, |x|^s ∂(stdGaussian : Measure ℝ)

theorem targetMoment_pos {s : ℝ} (hs : 0<s) : 0<targetMoment s := by
  apply mul_pos (Real.rpow_pos_of_pos (half_pos Real.pi_pos) _)
  apply (integral_pos_iff_support_of_nonneg (fun x : ℝ => Real.rpow_nonneg (abs_nonneg x) s)
    (gaussian_moment_integrable hs.le)).mpr
  apply lt_of_lt_of_le (b:=(stdGaussian : Measure ℝ) (Ioc (1:ℝ) 2))
  · apply pos_iff_ne_zero.mpr
    intro hz
    have hv := gaussianReal_absolutelyContinuous' (0:ℝ) (v:=1) (by norm_num) hz
    simp at hv
  · apply measure_mono
    intro x hx
    exact (Real.rpow_pos_of_pos (abs_pos.mpr (by linarith [hx.1] : x≠0)) s).ne'

private theorem partial_moment (k : ℕ) (l : List ℝ) (s : ℝ) (hs : 0<s) :
    Tendsto (fun n => moment (finite k l) n s) atTop (𝓝 ((σ k)^s*targetMoment s)) := by
  let ρ := SlowRateMixture.law (lookup l) (SlowRateMixture.before k)
  have sy := smoothed_symmetric ρ (SlowRateMixture.symmetric ..) width
  obtain ⟨hi,hv⟩ := SlowRateSmoothing.second ρ width (SlowRateMixture.square_integrable ..)
  have hsigma := sigma_range k
  have he : (∫ x:ℝ, x^2 ∂finite k l) = (σ k)^2 := by
    change (∫ x:ℝ,x^2 ∂smoothed ρ width) = _
    rw [hv,show (∫ x:ℝ,x^2 ∂ρ) = _ from SlowRateMixture.prefix_second (lookup l) k,width_sq,σ,
      sq_sqrt (by linarith [pow_le_one₀ (n:=k) (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1)])]
  have H := ((UniversalGame.value (finite k l) sy hi (σ k) hsigma.1 he).moments s hs).const_mul ((σ k)^s)
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine H.congr' (.of_forall fun n => ?_)
  dsimp only
  rw [SlowMomentCoupling.moment_eq _ (Nat.succ_pos n) _ hs.le,←integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun b => ?_
  dsimp only
  rw [abs_div,abs_of_pos hsigma.1,Real.div_rpow (abs_nonneg _) hsigma.1.le]
  field_simp [(Real.rpow_pos_of_pos hsigma.1 s).ne']

private theorem diverge_of_eventual (rate : ℕ→ℝ) (hr : ∀ n,0<rate n)
    (n : ℕ→ℕ) (D : ℕ→ℝ) (bound : ∀ᶠ k : ℕ in atTop, (k:ℝ)*rate (n k) ≤ D k) :
    Tendsto (fun k => D k/rate (n k)) atTop atTop := by
  apply tendsto_atTop_mono' atTop (f₁:=fun k:ℕ => (k:ℝ)) _ tendsto_natCast_atTop_atTop
  exact bound.mono fun k h => (le_div_iff₀ (hr _)).mpr h

theorem exists_slow (s : ℝ) (hs : 0<s) (rate : ℕ→ℝ) (hrr : ∀ n,0<rate n) (hr : Tendsto rate atTop (𝓝 0)) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      MeasurePreserving (fun x:ℝ=>-x) μ μ ∧ Integrable (fun x:ℝ=>x^2) μ ∧
      ProbabilityTheory.variance id μ=1 ∧
      (∃ f : ℝ→ℝ, (∀x,0<f x) ∧ ContDiff ℝ ⊤ f ∧ μ=volume.withDensity (fun x=>ENNReal.ofReal (f x))) ∧
      (∀ δ:ℝ,0<δ → ¬Integrable (fun x:ℝ=>|x|^(2+δ)) μ) ∧
      ∃ n : ℕ→ℕ, StrictMono n ∧
        Tendsto (fun k => |moment μ (n k) s-targetMoment s|/rate (n k)) atTop atTop ∧
        Tendsto (fun k => |valueCDF μ (n k) (π/2)-normalCDF (π/2)|/rate (n k)) atTop atTop ∧
        Tendsto (fun k => kolmogorov μ (n k)/rate (n k)) atTop atTop := by
  let t := SlowRate.cdfTarget 1
  let m := targetMoment s
  let mc := fun k => (σ k)^s*m
  let vc := fun k => SlowRate.cdfTarget (σ k)
  let g := fun k => min (vc k-t) (m-mc k)
  have gm : 0<m := targetMoment_pos hs
  have hg (k : ℕ) : 0<g k := lt_min (sub_pos.mpr (SlowRate.cdfTarget_gap (sigma_range k).1 (sigma_range k).2))
    (sub_pos.mpr (mul_lt_of_lt_one_left gm (Real.rpow_lt_one (sigma_range k).1.le (sigma_range k).2 hs)))
  let err := fun k l n => max |valueCDF (finite k l) n (π/2)-vc k| |moment (finite k l) n s-mc k|
  let T := fun k (n : ℕ) => max 1 (48*(n:ℝ)^(3*s)/g k)
  let cost := fun k (n : ℕ) => 4*(n:ℝ)^2*T k n
  have Tpos (k n) : 0<T k n := zero_lt_one.trans_le (le_max_left _ _)
  have hc (k n) : 0≤cost k n := mul_nonneg (by positivity) (Tpos k n).le
  have good (k : ℕ) (l : List ℝ) :
      Tendsto (fun n => g k + err k l n) atTop (𝓝 (0+g k)) := by
    have h1 : Tendsto (fun n => |valueCDF (finite k l) n (π/2)-vc k|) atTop (𝓝 0) := by
      simpa [vc] using ((finite_cdf k l).sub_const (vc k)).abs
    have h2 : Tendsto (fun n => |moment (finite k l) n s-mc k|) atTop (𝓝 0) := by
      simpa [mc,m] using ((partial_moment k l s hs).sub_const (mc k)).abs
    simpa [err] using (h1.max h2).const_add (g k)
  obtain ⟨n,p,pre,hn,h0,hstep,hp,budget⟩ :=
    SlowRate.diagonal_cost rate g hr hg cost hc 0 (fun k l n => g k+err k l n) good
  have bound (k : ℕ) : p k≤(1/2:ℝ)^k := (hp k).2.trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith : k≤(k+1)^2))
  have valid (k : ℕ) : 0<p k ∧ p k≤1 := ⟨(hp k).1,(bound k).trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have summ : Summable p := Summable.of_nonneg_of_le (fun k => (valid k).1.le) bound
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  let ρ := SlowRateMixture.law p (fun _ => true)
  let μ := smoothed ρ width
  have sy := smoothed_symmetric ρ (SlowRateMixture.symmetric ..) width
  obtain ⟨hi,hv⟩ := SlowRateSmoothing.second ρ width (SlowRateMixture.square_integrable ..)
  have hv1 : (∫ x:ℝ,x^2 ∂μ) = 1 := by
    rw [show (∫ x:ℝ,x^2 ∂μ) = _ from hv,show (∫ x:ℝ,x^2 ∂ρ) = _ from SlowRateMixture.full_second p,width_sq]
    norm_num
  have var : ProbabilityTheory.variance id μ=1 := by
    rw [ProbabilityTheory.variance_eq_integral (X:=id) measurable_id.aemeasurable]
    simpa [PayoffLaws.mean_zero μ sy] using hv1
  refine ⟨μ,inferInstance,sy,hi,var,GaussianSmoothingDensity.positive_contDiff ρ width width_pos,
    fun δ hδ => SlowRateHeavy.smoothed_diverges p valid (fun k=>(hp k).2) δ hδ width,n,hn,?_⟩
  have hd (k : ℕ) (nPos : 0<n k) (large : s≤(n k:ℝ)) :
      |valueCDF μ (n k) (π/2)-valueCDF (finite k (pre k)) (n k) (π/2)| ≤ g k/4 ∧
      |moment μ (n k) s-moment (finite k (pre k)) (n k) s| ≤ g k/4 := by
    obtain ⟨P,inst,mf,mg,miss⟩ := SlowRateMixture.coupling p k valid summ
    letI := inst
    have eq := SlowRateMixture.prefix_congr p (lookup (pre k)) k
      (fun j hj => (look_prefix pre p h0 hstep k j hj).symm)
    let ν := finite k (pre k)
    have vM := SlowRateSmoothing.second _ width (SlowRateMixture.square_integrable (lookup (pre k)) (SlowRateMixture.before k))
    have vN : (∫ x:ℝ,x^2 ∂ν) ≤ 1 := by
      rw [show (∫ x:ℝ,x^2 ∂ν)=_ from vM.2,SlowRateMixture.prefix_second,width_sq]
      linarith [show 0≤(1/2:ℝ)^k by positivity]
    obtain ⟨X,Y,mX,mY,me⟩ := SlowRate.smoothed_coupling mf mg width
    rw [eq] at mY
    let q := P.real {z : ℝ×ℝ | z.1≠z.2}
    have qpos : 0≤q := measureReal_nonneg
    have used : 4*(n k:ℝ)^2*T k (n k)*q ≤ g k/4 :=
      (mul_le_mul_of_nonneg_left miss (hc k (n k))).trans (budget k).2.2
    have top : 6*(n k:ℝ)^(3*s)/T k (n k) ≤ g k/8 := by
      apply (div_le_iff₀ (Tpos k _)).mpr
      have htop := (div_le_iff₀ (hg k)).mp (le_max_right (1:ℝ) (48*(n k:ℝ)^(3*s)/g k))
      linarith
    constructor
    · have h := SlowRate.smoothed_value_cdf mf mg width (π/2) (n k)
      change |valueCDF μ (n k) (π/2)-valueCDF (smoothed (SlowRateMixture.law p (SlowRateMixture.before k)) width) (n k) (π/2)| ≤ (n k:ℝ)^2*q at h
      rw [eq] at h
      apply h.trans
      have h1 : 1≤T k (n k) := le_max_left .. 
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg (n k:ℝ)) qpos)]
    · have h := SlowMomentCoupling.compare mX mY hi vM.1 hv1.le vN nPos s hs large (T k (n k)) (Tpos k _)
      rw [me] at h
      apply h.trans
      change 2*(n k:ℝ)^2*q*T k (n k) + _ ≤ _
      linarith
  have ev : ∀ᶠ k : ℕ in atTop, 0<n k ∧ s≤(n k:ℝ) :=
    (hn.tendsto_atTop.eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.comp hn.tendsto_atTop).eventually_ge_atTop s)
  have get (k : ℕ) : err k (pre k) (n k) ≤ g k/4 := by
    have h := (budget k).2.1
    have he : 0≤err k (pre k) (n k) := le_max_of_le_left (abs_nonneg _)
    simpa only [zero_add,add_sub_cancel_left,abs_of_nonneg he] using h
  have ce : normalCDF (π/2)=t := by simp [normalCDF,t,SlowRate.cdfTarget,Real.pi_ne_zero]
  have bounds := ev.mono fun k h => hd k h.1 h.2
  have cdf : Tendsto (fun k => |valueCDF μ (n k) (π/2)-normalCDF (π/2)|/rate (n k)) atTop atTop := by
    apply diverge_of_eventual rate hrr n
    filter_upwards [bounds] with k h
    rw [ce]
    apply le_trans _ (le_abs_self _)
    have h1 := (abs_le.mp h.1).1
    have h2 := (abs_le.mp ((le_max_left ..).trans (get k))).1
    linarith [show g k≤vc k-t from min_le_left ..,(budget k).1,hrr (n k),hg k]
  refine ⟨?_,cdf,tendsto_atTop_mono (fun k => div_le_div_of_nonneg_right (le_kolmogorov μ (n k) (π/2)) (hrr _).le) cdf⟩
  apply diverge_of_eventual rate hrr n
  filter_upwards [bounds] with k h
  apply le_trans _ (neg_le_abs _)
  have h1 := (abs_le.mp h.2).2
  have h2 := (abs_le.mp ((le_max_right ..).trans (get k))).2
  change (k:ℝ)*rate (n k) ≤ -(moment μ (n k) s-m)
  linarith [show g k≤m-mc k from min_le_right ..,(budget k).1,hrr (n k),hg k]

end GameUniqueness.FixedSlowMoments
