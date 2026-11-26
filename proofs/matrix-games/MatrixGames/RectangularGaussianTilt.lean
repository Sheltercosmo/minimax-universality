import MatrixGames.JointLimitFromStrategyShape

/-! The Gaussian likelihood and the shift of the two original game statistics
when finitely many square-root units of rows or columns are added. -/
namespace GameUniqueness.RectangularGaussianTilt
open MeasureTheory ProbabilityTheory Real JointGameLimit PoissonBridge
open scoped ENNReal NNReal

noncomputable def weight (a b : ℝ) (z : ℝ×ℝ) := exp (2*a*z.1+2*b*z.2-(a^2+b^2)/2)
noncomputable def shift (a b : ℝ) (z : ℝ×ℝ) : ℝ×ℝ := (z.1+a/2,z.2+b/2)
noncomputable def shiftDecoded (a b : ℝ) (z : ℝ×ℝ) : ℝ×ℝ :=
  (z.1+sqrt 2*(a+b)/2,z.2+π*sqrt 2*(a-b)/4)

private theorem one_dimensional (a : ℝ) :
    (gaussianReal 0 (1/4)).withDensity (fun x => ENNReal.ofReal (exp (2*a*x-a^2/2))) =
      gaussianReal (a/2) (1/4) := by
  have h : Measurable (fun x : ℝ => ENNReal.ofReal (exp (2*a*x-a^2/2))) := by fun_prop
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1/4:ℝ≥0)≠0),
    gaussianReal_of_var_ne_zero (a/2) (by norm_num : (1/4:ℝ≥0)≠0),
    ←withDensity_mul _ (measurable_gaussianPDF ..) h]
  congr 1
  funext x
  change ENNReal.ofReal (gaussianPDFReal 0 (1/4) x)*ENNReal.ofReal _ =
    ENNReal.ofReal (gaussianPDFReal (a/2) (1/4) x)
  rw [←ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..)]
  congr 1
  unfold gaussianPDFReal
  rw [mul_assoc,←Real.exp_add]
  norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,sub_zero]
  congr 2
  ring

theorem shifted_scores (a b : ℝ) :
    (gaussianPair (1/4)).withDensity (fun z => ENNReal.ofReal (weight a b z)) =
      (gaussianPair (1/4)).map (shift a b) := by
  let g := fun (c x : ℝ) => ENNReal.ofReal (exp (2*c*x-c^2/2))
  have h (c : ℝ) : Measurable (g c) := by dsimp [g]; fun_prop
  have eqn (z : ℝ×ℝ) : ENNReal.ofReal (weight a b z)=g a z.1*g b z.2 := by
    dsimp only [weight,g]
    rw [←ENNReal.ofReal_mul (exp_pos _).le,←Real.exp_add]
    congr 2
    ring
  unfold gaussianPair
  simp_rw [eqn]
  rw [←prod_withDensity (h a) (h b),show _ = gaussianReal (a/2) (1/4) from one_dimensional a,
    show _ = gaussianReal (b/2) (1/4) from one_dimensional b]
  have k := Measure.map_prod_map (gaussianReal 0 (1/4)) (gaussianReal 0 (1/4))
    (measurable_id.add_const (a/2)) (measurable_id.add_const (b/2))
  change ((gaussianReal 0 (1/4)).map (fun x : ℝ => x+a/2)).prod
    ((gaussianReal 0 (1/4)).map (fun x : ℝ => x+b/2)) = _ at k
  simpa only [gaussianReal_map_add_const,zero_add] using k

theorem mass (a b : ℝ) : ∫ z, weight a b z ∂gaussianPair (1/4) = 1 := by
  have eqn (z : ℝ×ℝ) : weight a b z=exp (-(a^2+b^2)/2)*exp ((2*a)*z.1+(2*b)*z.2) := by
    rw [←Real.exp_add]; unfold weight; congr 1; ring
  simp_rw [eqn,integral_const_mul,gaussian_pair_laplace,←Real.exp_add]
  norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  rw [show -(a^2+b^2)/2+1/4*((2*a)^2+(2*b)^2)/2=0 by ring,exp_zero]

theorem decoded (a b : ℝ) :
    ((gaussianPair (1/4)).withDensity (fun z => ENNReal.ofReal (weight a b z))).map decode =
      target.toMeasure.map (shiftDecoded a b) := by
  rw [shifted_scores,Measure.map_map continuous_decode.measurable (by unfold shift; fun_prop),
    ←decode_gaussian,Measure.map_map (by unfold shiftDecoded; fun_prop) continuous_decode.measurable]
  apply congrArg (fun f => (gaussianPair (1/4)).map f)
  funext z
  apply Prod.ext <;> dsimp [decode,rotate,adjust,shift,shiftDecoded] <;> ring

end GameUniqueness.RectangularGaussianTilt
