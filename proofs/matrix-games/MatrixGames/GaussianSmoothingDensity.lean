import MatrixGames.TightConstraintsUnderSmoothing
import Mathlib.Probability.Moments.MGFAnalytic

/-! Gaussian convolution has a strictly positive smooth density even when
the original law has atoms or has no moments. Completing the square reduces
smoothness to analyticity of an everywhere finite moment generating function. -/
namespace GameUniqueness.GaussianSmoothingDensity
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

private theorem analytic_kernel (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (a : ℝ) (ha : 0<a) :
    ContDiff ℝ ⊤ (fun x : ℝ => ∫ y, exp (-a*(x-y)^2) ∂ρ) := by
  let d := fun y : ℝ => exp (-a*y^2)
  let ν := ρ.withDensity (fun y => ENNReal.ofReal (d y))
  have hm : Measurable (fun y => ENNReal.ofReal (d y)) := by dsimp [d]; fun_prop
  have dom : integrableExpSet id ν = univ := by
    apply Set.eq_univ_of_forall
    intro t
    apply (integrable_withDensity_iff_integrable_smul' hm (.of_forall fun _ => ENNReal.ofReal_lt_top)).2
    change Integrable (fun y : ℝ => (ENNReal.ofReal (d y)).toReal • exp (t*y)) ρ
    simp only [d,ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul,←Real.exp_add]
    refine (integrable_const (exp (t^2/(4*a)))).mono'
      (by apply Measurable.aestronglyMeasurable; fun_prop) (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    apply exp_le_exp.mpr
    apply (le_div_iff₀ (by positivity : 0<4*a)).2
    nlinarith only [sq_nonneg (2*a*y-t)]
  have analytic : AnalyticOnNhd ℝ (mgf id ν) univ := by
    simpa only [dom,interior_univ] using (analyticOnNhd_mgf (X:=id) (μ:=ν))
  have identity (x : ℝ) :
      (∫ y, exp (-a*(x-y)^2) ∂ρ)=exp (-a*x^2)*mgf id ν (2*a*x) := by
    rw [mgf,show ν=ρ.withDensity (fun y => ENNReal.ofReal (d y)) by rfl,
      integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ => ENNReal.ofReal_lt_top),
      ←integral_const_mul]
    apply integral_congr_ae (.of_forall fun y => ?_)
    simp only [d,ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul,id_eq,←Real.exp_add]
    congr 1
    ring
  simp_rw [identity]
  exact (by fun_prop : ContDiff ℝ ⊤ (fun x : ℝ => exp (-a*x^2))).mul
    (analytic.contDiff.comp (by fun_prop : ContDiff ℝ ⊤ (fun x : ℝ => 2*a*x)))

theorem positive_contDiff (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (ε : ℝ) (he : 0<ε) :
    ∃ f : ℝ→ℝ, (∀x,0<f x) ∧ ContDiff ℝ ⊤ f ∧
      SmoothedTightWitness.smoothed ρ ε = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
  let v : ℝ≥0 := ⟨ε^2,sq_nonneg _⟩
  have vp : 0<(v:ℝ) := sq_pos_of_pos he
  have vn : v≠0 := by exact_mod_cast vp.ne'
  let c := (sqrt (2*π*(v:ℝ)))⁻¹
  have cp : 0<c := by dsimp [c]; positivity
  let f := fun x : ℝ => ∫ y, gaussianPDFReal y v x ∂ρ
  have fi (x : ℝ) : Integrable (fun y => gaussianPDFReal y v x) ρ := by
    refine (integrable_const c).mono'
      (by apply Measurable.aestronglyMeasurable; unfold gaussianPDFReal; fun_prop) (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (gaussianPDFReal_pos _ _ _ vn)]
    apply mul_le_of_le_one_right cp.le
    apply exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  refine ⟨f,fun x => ?_,?_,?_⟩
  · apply (integral_pos_iff_support_of_nonneg (fun y => gaussianPDFReal_nonneg y v x) (fi x)).2
    have all : Function.support (fun y => gaussianPDFReal y v x)=univ := by
      exact Set.eq_univ_of_forall fun y => (gaussianPDFReal_pos _ _ _ vn).ne'
    simp [all]
  · let a := (2*(v:ℝ))⁻¹
    have ap : 0<a := by dsimp [a]; positivity
    have idn (x : ℝ) : f x=c*(∫ y, exp (-a*(x-y)^2) ∂ρ) := by
      rw [←integral_const_mul]
      apply integral_congr_ae (.of_forall fun y => ?_)
      unfold gaussianPDFReal
      dsimp [c,a]
      congr 2
      ring
    rw [funext idn]
    exact contDiff_const.mul (analytic_kernel ρ a ap)
  · have hm : Measurable (fun z : ℝ×ℝ => z.1+ε*z.2) := by fun_prop
    ext S hS
    change ((ρ.prod (gaussianReal 0 1)).map (fun z : ℝ×ℝ => z.1+ε*z.2)) S = _
    rw [Measure.map_apply hm hS,Measure.prod_apply (hm hS),withDensity_apply _ hS]
    have row (y : ℝ) : gaussianReal 0 1 (Prod.mk y ⁻¹' ((fun z : ℝ×ℝ => z.1+ε*z.2) ⁻¹' S)) =
        ∫⁻ x in S, gaussianPDF y v x := by
      have mp : (gaussianReal 0 1).map (fun z : ℝ => y+ε*z)=gaussianReal y v := by
        have comp := Measure.map_map (measurable_const_add y) (measurable_const_mul ε)
          (μ:=gaussianReal 0 1)
        rw [←show (fun z : ℝ => y+ε*z)=(fun z => y+z) ∘ (fun z => ε*z) from rfl] at comp
        rw [←comp,gaussianReal_map_const_mul,gaussianReal_map_const_add]
        simp [v]
      rw [←gaussianReal_apply y vn,←mp,Measure.map_apply (by fun_prop) hS]
      rfl
    simp_rw [row]
    have F (x : ℝ) : ENNReal.ofReal (f x)=∫⁻ y, gaussianPDF y v x ∂ρ :=
      ofReal_integral_eq_lintegral_ofReal (fi x) (.of_forall fun y => gaussianPDFReal_nonneg y v x)
    simp_rw [F]
    apply lintegral_lintegral_swap
    apply Measurable.aemeasurable
    change Measurable (fun p : ℝ×ℝ => ENNReal.ofReal (gaussianPDFReal p.1 v p.2))
    unfold gaussianPDFReal
    fun_prop

end GameUniqueness.GaussianSmoothingDensity
