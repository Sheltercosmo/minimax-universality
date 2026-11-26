import Mathlib.Probability.Independence.InfinitePi
import TieRatesFromMatrixRank
import Submission

/-! Specialization of Tikhomirov's Rademacher-matrix theorem to the nested product
measure and determinant event used for square games. -/
namespace GameUniqueness.FairBernoulliInput
open MeasureTheory ProbabilityTheory Filter Set SymmetricEndpoint
open scoped ENNReal NNReal Topology

private theorem cell_eq : fairSigns = RandomBernoulliMatrices.rademacherMeasure := by
  let p : unitInterval := ⟨1/2,by norm_num⟩
  have a : unitInterval.toNNReal p=(2:ℝ≥0)⁻¹ := by
    apply NNReal.eq; change (1/2:ℝ) = ↑((2:ℝ≥0)⁻¹); norm_num
  have b : unitInterval.toNNReal (unitInterval.symm p)=(2:ℝ≥0)⁻¹ := by
    apply NNReal.eq; change 1-(1/2:ℝ) = ↑((2:ℝ≥0)⁻¹); norm_num
  change fairSigns=bernoulliMeasure 1 (-1) p
  rw [fairSigns,bernoulliMeasure_def,a,b,←Measure.coe_nnreal_smul,←Measure.coe_nnreal_smul,ENNReal.coe_inv_two]

private theorem coordinate (n : ℕ) (i j : Fin n) :
    MeasurePreserving (fun z : Fin n → Fin n → ℝ => z i j) (iidColumns fairSigns n) fairSigns := by
  let : IsProbabilityMeasure (Measure.pi fun _ : Fin n => fairSigns) := ⟨by simp⟩
  exact (measurePreserving_eval (μ := fun _ : Fin n => fairSigns) (i := j)).comp
    (measurePreserving_eval (μ := fun _ : Fin n => Measure.pi (fun _ : Fin n => fairSigns)) (i := i))

private theorem independent (n : ℕ) :
    iIndepFun (fun t : Fin n × Fin n => fun z : Fin n → Fin n → ℝ => z t.1 t.2)
      (iidColumns fairSigns n) := by
  simpa only [id_eq, iidColumns, Measure.infinitePi_eq_pi] using
    (iIndepFun_uncurry_infinitePi' (X := fun (_ _ : Fin n) => id)
      (fun (_ _ : Fin n) => fairSigns) (fun _ _ => measurable_id))

theorem sing (b : ℝ) (hb : 1/2 < b) (hb' : b<1) :
    ∃ C>0, ∀ k : ℕ, (iidColumns fairSigns k).real (TieRates.singular k) ≤ C*b^k := by
  let M := fun (n : ℕ) (z : Fin n → Fin n → ℝ) => Matrix.of z
  have cells (n : ℕ) (i j : Fin n) :
      HasLaw (M n · i j) RandomBernoulliMatrices.rademacherMeasure (iidColumns fairSigns n) :=
    ⟨(coordinate n i j).measurable.aemeasurable,(coordinate n i j).map_eq.trans cell_eq⟩
  obtain ⟨o,ho,eqn⟩ := Submission.RandomBernoulliMatrices.corollary_2
    (Ω := fun n => Fin n → Fin n → ℝ) (P := iidColumns fairSigns) (M := M) (fun _ => inferInstance) independent cells
  have cv : Tendsto o atTop (𝓝 0) := (Asymptotics.isLittleO_one_iff ℝ).mp ho
  have near := ((cv.eventually_lt_const (show 0 < b-1/2 by linarith)).and
    (cv.eventually_const_lt (by norm_num : -(1/2:ℝ) < 0))).and (eventually_gt_atTop (0:ℕ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp near
  have pos : 0<b := by linarith
  have powpos := pow_pos pos N
  refine ⟨(b^N)⁻¹,inv_pos.mpr powpos,fun k => ?_⟩
  by_cases late : N≤k
  · obtain ⟨⟨hi,lo⟩,hk⟩ := hN k late
    change (iidColumns fairSigns k).real {ω | (M k ω).det = 0} ≤ _
    rw [eqn k hk]
    have first := pow_le_pow_left₀ (by linarith : 0≤1/2+o k) (by linarith : 1/2+o k≤b) k
    apply first.trans
    apply le_mul_of_one_le_left (pow_nonneg pos.le k)
    exact (one_le_inv₀ powpos).mpr (pow_le_one₀ pos.le hb'.le)
  · let : IsProbabilityMeasure (iidColumns fairSigns k) := ⟨by simp [iidColumns]⟩
    apply (measureReal_le_one : (iidColumns fairSigns k).real (TieRates.singular k) ≤ 1).trans
    rw [←div_eq_inv_mul,le_div_iff₀ powpos,one_mul]
    exact pow_le_pow_of_le_one pos.le hb'.le (le_of_not_ge late)

end GameUniqueness.FairBernoulliInput
