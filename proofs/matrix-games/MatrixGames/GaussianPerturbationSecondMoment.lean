import MatrixGames.TightConstraintsUnderSmoothing
import MatrixGames.GordonGaussianInequality

namespace GameUniqueness.SlowRateSmoothing
open MeasureTheory ProbabilityTheory SmoothedTightWitness

/-- Adding an independent centered Gaussian of variance ε² increases the
uncentered second moment by exactly ε² for every square-integrable input. -/
theorem second (μ : Measure ℝ) [IsProbabilityMeasure μ] (ε : ℝ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) :
    Integrable (fun x : ℝ => x^2) (smoothed μ ε) ∧
      (∫ x : ℝ,x^2 ∂smoothed μ ε)=(∫ x : ℝ,x^2 ∂μ)+ε^2 := by
  let γ := gaussianReal 0 1
  let P := μ.prod γ
  let f := fun z : ℝ×ℝ => z.1+ε*z.2
  have hm : Measurable (fun x : ℝ => x^2) := measurable_id.pow_const 2
  have p : MeasurePreserving f P (smoothed μ ε) := ⟨by dsimp [f]; fun_prop,rfl⟩
  have p₁ : MeasurePreserving Prod.fst P μ := ⟨measurable_fst,by simp [P,γ]⟩
  have p₂ : MeasurePreserving Prod.snd P γ := ⟨measurable_snd,by simp [P]⟩
  have i₁ : Integrable (fun z : ℝ×ℝ => z.1^2) P := (p₁.integrable_comp hm.aestronglyMeasurable).2 h₂
  have i₂ : Integrable (fun z : ℝ×ℝ => z.2^2) P := (p₂.integrable_comp hm.aestronglyMeasurable).2 GaussianBridge.gaussian_second.1
  have m₁ : MemLp (id : ℝ → ℝ) 2 μ := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 h₂
  have m₂ : MemLp (id : ℝ → ℝ) 2 γ := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 GaussianBridge.gaussian_second.1
  have cross : Integrable (fun z : ℝ×ℝ => z.1*z.2) P := (m₁.integrable one_le_two).mul_prod (m₂.integrable one_le_two)
  have ae (z : ℝ×ℝ) : (f z)^2=z.1^2+(2*ε)*(z.1*z.2)+ε^2*z.2^2 := by dsimp only [f]; ring
  have all : Integrable (fun z => (f z)^2) P := by
    simp_rw [ae]
    exact (i₁.add (cross.const_mul _)).add (i₂.const_mul _)
  have eqn₁ : (∫ z : ℝ×ℝ,z.1^2 ∂P)=∫ x : ℝ,x^2 ∂μ := by
    rw [←p₁.map_eq,integral_map p₁.measurable.aemeasurable hm.aestronglyMeasurable]
  have eqn₂ : (∫ z : ℝ×ℝ,z.2^2 ∂P)=1 := by
    have h := GaussianBridge.gaussian_second.2
    change (∫ x : ℝ,x^2 ∂γ)=1 at h
    rwa [←p₂.map_eq,integral_map p₂.measurable.aemeasurable hm.aestronglyMeasurable] at h
  have zero : (∫ z : ℝ×ℝ,z.1*z.2 ∂P)=0 := by
    rw [show P=μ.prod γ from rfl,integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x)]
    change (∫ x : ℝ,x ∂μ)*(∫ x : ℝ,x ∂γ)=0
    rw [Gordon.gamma_zero,mul_zero]
  refine ⟨(p.integrable_comp hm.aestronglyMeasurable).mp all,?_⟩
  rw [←p.map_eq,integral_map p.measurable.aemeasurable hm.aestronglyMeasurable]
  simp_rw [ae]
  rw [integral_add (f:=fun z : ℝ×ℝ => z.1^2+(2*ε)*(z.1*z.2)) (i₁.add (cross.const_mul _)) (i₂.const_mul _),
    integral_add i₁ (cross.const_mul _),integral_const_mul,integral_const_mul,eqn₁,eqn₂,zero]
  ring

end GameUniqueness.SlowRateSmoothing
