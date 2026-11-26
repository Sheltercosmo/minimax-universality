import MatrixGames.RareEntryCoupling
import MatrixGames.RareLayerMixtures
import MatrixGames.GaussianPerturbationSecondMoment
import MatrixGames.GaussianSmoothingDensity
import MatrixGames.RareLayerMomentDivergence

/-! A single symmetric variance-one law with everywhere positive smooth
density and arbitrarily slow convergence of the value in Kolmogorov distance. -/
namespace GameUniqueness.FixedSlowRate
open MeasureTheory ProbabilityTheory Filter Set Real SmoothedTightWitness
open scoped ENNReal BigOperators Topology Classical

noncomputable def valueCDF (μ : Measure ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (ActualDeletion.law μ n n).real {z | ScoreInversion.scaledValue z ≤ t}

noncomputable def normalCDF (t : ℝ) : ℝ := (gaussianReal 0 1).real (Iic (t/(π/2)))

noncomputable def kolmogorov (μ : Measure ℝ) (n : ℕ) : ℝ :=
  ⨆ t : ℝ, |valueCDF μ n t-normalCDF t|

theorem le_kolmogorov (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (t : ℝ) :
    |valueCDF μ n t-normalCDF t| ≤ kolmogorov μ n := by
  apply le_ciSup_of_le (f:=fun u => |valueCDF μ n u-normalCDF u|) _ t le_rfl
  refine ⟨1,?_⟩
  rintro _ ⟨u,rfl⟩
  apply abs_le.mpr
  have hr : valueCDF μ n u ≤ 1 := measureReal_le_one
  have hl : 0≤valueCDF μ n u := measureReal_nonneg
  have gr : normalCDF u≤1 := measureReal_le_one
  have gl : 0≤normalCDF u := measureReal_nonneg
  constructor <;> linarith

noncomputable def width := sqrt (1/2)
theorem width_pos : 0<width := sqrt_pos.mpr (by norm_num)
theorem width_sq : width^2=1/2 := sq_sqrt (by norm_num)
noncomputable def σ (k : ℕ) := sqrt ((1-(1/2:ℝ)^k)/2 + 1/2)
theorem sigma_range (k : ℕ) : 0<σ k ∧ σ k<1 := by
  have h1 : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : 0<(1/2:ℝ)^k := by positivity
  exact ⟨sqrt_pos.mpr (by linarith), (sqrt_lt' zero_lt_one).mpr (by norm_num; linarith)⟩

def lookup (pre : List ℝ) (i : ℕ) := pre.reverse[i]?.getD 1

theorem look_prefix (pre : ℕ→List ℝ) (p : ℕ→ℝ) (h0 : pre 0=[])
    (hstep : ∀ k, pre (k+1)=p k::pre k) : ∀ k i, i<k → lookup (pre k) i=p i := by
  have len (k : ℕ) : (pre k).length=k := by induction k with
    | zero => simp [h0]
    | succ k ih => simp [hstep,ih]
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro i hi
    rw [hstep,lookup,List.reverse_cons]
    by_cases h : i<k
    · rw [List.getElem?_append_left (by simpa [len] using h : i<(pre k).reverse.length)]
      exact ih i h
    · obtain rfl : i=k := by omega
      rw [List.getElem?_append_right (by simp [len])]
      simp [len]

noncomputable def finite (k : ℕ) (l : List ℝ) :=
  smoothed (SlowRateMixture.law (lookup l) (SlowRateMixture.before k)) width

instance (k : ℕ) (l : List ℝ) : IsProbabilityMeasure (finite k l) := by
  unfold finite; infer_instance

theorem finite_cdf (k : ℕ) (l : List ℝ) :
    Tendsto (fun n => valueCDF (finite k l) n (π/2)) atTop (𝓝 (SlowRate.cdfTarget (σ k))) := by
  have sy := smoothed_symmetric _ (SlowRateMixture.symmetric (lookup l) (SlowRateMixture.before k)) width
  have ⟨hi,hv⟩ := SlowRateSmoothing.second _ width
    (SlowRateMixture.square_integrable (lookup l) (SlowRateMixture.before k))
  rw [SlowRateMixture.prefix_second,width_sq] at hv
  have hs := sigma_range k
  have he : (∫ x:ℝ, x^2 ∂finite k l) = (σ k)^2 := by
    change (∫ x:ℝ, x^2 ∂smoothed _ _) = _
    rw [hv,σ,sq_sqrt (by linarith [pow_le_one₀ (n:=k) (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1)])]
  exact (tendsto_add_atTop_iff_nat 1).mp (SlowRate.finite_model_cdf _ _ hs.1 sy hi he)

/-- For each positive prescribed rate tending to zero, one *fixed* entry law
works on an increasing sequence of dimensions. The discrepancy already diverges
relative to that rate at the single threshold π/2. -/
theorem exists_slow_heavy (rate : ℕ→ℝ) (hpRate : ∀ n,0<rate n) (hr : Tendsto rate atTop (𝓝 0)) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      MeasurePreserving (fun x:ℝ => -x) μ μ ∧ Integrable (fun x:ℝ => x^2) μ ∧
      ProbabilityTheory.variance id μ=1 ∧
      (∃ f : ℝ→ℝ, (∀ x,0<f x) ∧ ContDiff ℝ ⊤ f ∧ μ=volume.withDensity (fun x => ENNReal.ofReal (f x))) ∧
      (∀ δ : ℝ, 0<δ → ¬Integrable (fun x:ℝ => |x|^(2+δ)) μ) ∧
      ∃ n : ℕ→ℕ, StrictMono n ∧
        Tendsto (fun k => |valueCDF μ (n k) (π/2)-normalCDF (π/2)|/rate (n k)) atTop atTop ∧
        Tendsto (fun k => kolmogorov μ (n k)/rate (n k)) atTop atTop := by
  let target := SlowRate.cdfTarget 1
  let gap := fun k => SlowRate.cdfTarget (σ k)-target
  have hg (k : ℕ) : 0<gap k := sub_pos.mpr (SlowRate.cdfTarget_gap (sigma_range k).1 (sigma_range k).2)
  let A := fun k pre n => valueCDF (finite k pre) n (π/2)
  have hm (k : ℕ) (pre : List ℝ) : Tendsto (A k pre) atTop (𝓝 (target+gap k)) := by
    simpa [A,gap] using finite_cdf k pre
  obtain ⟨n,p,pre,hn,h0,hstep,hp,budget⟩ := SlowRate.diagonal_budget rate gap hr hg target A hm
  have bound (k : ℕ) : p k≤(1/2:ℝ)^k := (hp k).2.trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith : k≤(k+1)^2))
  have valid (k : ℕ) : 0<p k ∧ p k≤1 := ⟨(hp k).1,(bound k).trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have summ : Summable p := Summable.of_nonneg_of_le (fun k => (valid k).1.le) bound
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  let ρ := SlowRateMixture.law p (fun _ => true)
  let μ := smoothed ρ width
  have sy := smoothed_symmetric ρ (SlowRateMixture.symmetric ..) width
  obtain ⟨hi,hv⟩ := SlowRateSmoothing.second ρ width (SlowRateMixture.square_integrable ..)
  have var : ProbabilityTheory.variance id μ=1 := by
    rw [ProbabilityTheory.variance_eq_integral (X:=id) measurable_id.aemeasurable]
    simp only [id_eq,PayoffLaws.mean_zero μ sy,sub_zero]
    rw [show (∫ x:ℝ,x^2 ∂μ) = _ from hv, show (∫ x:ℝ,x^2 ∂ρ)=1/2 from SlowRateMixture.full_second _, width_sq]
    norm_num
  refine ⟨μ,inferInstance,sy,hi,var,GaussianSmoothingDensity.positive_contDiff ρ width width_pos,
    (fun δ hδ => SlowRateHeavy.smoothed_diverges p valid (fun k => (hp k).2) δ hδ width),n,hn,?_⟩
  have dist (k : ℕ) : |valueCDF μ (n k) (π/2)-A k (pre k) (n k)| ≤ gap k/4 := by
    obtain ⟨P,inst,mf,mg,miss⟩ := SlowRateMixture.coupling p k valid summ
    letI := inst
    have h := SlowRate.smoothed_value_cdf mf mg width (π/2) (n k)
    have eq := SlowRateMixture.prefix_congr p (lookup (pre k)) k
      (fun j hj => (look_prefix pre p h0 hstep k j hj).symm)
    change |valueCDF μ (n k) (π/2)-valueCDF (smoothed (SlowRateMixture.law p (SlowRateMixture.before k)) width) (n k) (π/2)| ≤ _ at h
    rw [eq] at h
    exact h.trans ((mul_le_mul_of_nonneg_left miss (sq_nonneg (n k:ℝ))).trans (budget k).2.2)
  have main := SlowRate.diverges_on_schedule rate gap hpRate n target
    (fun k => A k (pre k) (n k)) (fun j => valueCDF μ j (π/2))
    (fun k => (budget k).1) (fun k => (budget k).2.1) dist
  have ce : normalCDF (π/2)=target := by simp [normalCDF,target,SlowRate.cdfTarget,Real.pi_ne_zero]
  rw [←ce] at main
  exact ⟨main,tendsto_atTop_mono (fun k => div_le_div_of_nonneg_right (le_kolmogorov μ (n k) (π/2))
    (hpRate (n k)).le) main⟩

theorem exists_slow (rate : ℕ→ℝ) (hpRate : ∀ n,0<rate n) (hr : Tendsto rate atTop (𝓝 0)) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      MeasurePreserving (fun x:ℝ => -x) μ μ ∧ Integrable (fun x:ℝ => x^2) μ ∧
      ProbabilityTheory.variance id μ=1 ∧
      (∃ f : ℝ→ℝ, (∀ x,0<f x) ∧ ContDiff ℝ ⊤ f ∧ μ=volume.withDensity (fun x => ENNReal.ofReal (f x))) ∧
      ∃ n : ℕ→ℕ, StrictMono n ∧
        Tendsto (fun k => |valueCDF μ (n k) (π/2)-normalCDF (π/2)|/rate (n k)) atTop atTop ∧
        Tendsto (fun k => kolmogorov μ (n k)/rate (n k)) atTop atTop := by
  obtain ⟨μ,hm,sy,hi,hv,dens,_,n,hn,hcdf,hK⟩ := exists_slow_heavy rate hpRate hr
  exact ⟨μ,hm,sy,hi,hv,dens,n,hn,hcdf,hK⟩

end GameUniqueness.FixedSlowRate
