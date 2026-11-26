import RademacherMatrixSingularity
import FourPointPayoffLaw
import DeterminantInterpolation

namespace GameUniqueness.FourProbability
open MeasureTheory ProbabilityTheory Set SymmetricEndpoint
open scoped ENNReal

private theorem lift_pair {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] {f : α × β → γ}
    (hf : MeasurePreserving f (μ.prod ν) ρ) (n : ℕ) :
    MeasurePreserving (fun z : (Fin n → α) × (Fin n → β) => fun i => f (z.1 i, z.2 i))
      ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => ν))
      (Measure.pi fun _ : Fin n => ρ) := by
  exact (measurePreserving_pi _ _ (fun _ : Fin n => hf)).comp
    (measurePreserving_arrowProdEquivProdArrow α β (Fin n) (fun _ => μ) (fun _ => ν)).symm

abbrev Board (n : ℕ) := Fin n → Fin n → ℝ
noncomputable def mix (t : ℝ) {n : ℕ} (z : Board n × Board n) : Board n :=
  fun i j => (1-t)*z.1 i j + t*z.2 i j

theorem board_law (t : ℝ) (n : ℕ) :
    MeasurePreserving (mix t) ((iidColumns fairSigns n).prod (iidColumns fairSigns n))
      (iidColumns (FourCell.cell t) n) := by
  have p : MeasurePreserving (fun z : ℝ×ℝ => (1-t)*z.1+t*z.2)
      (fairSigns.prod fairSigns) (FourCell.cell t) := ⟨FourCell.hm t,rfl⟩
  exact lift_pair _ _ _ (lift_pair _ _ _ p n) n

private theorem board_signs (n : ℕ) :
    ∀ᵐ A ∂iidColumns fairSigns n, ∀ i j, A i j=1 ∨ A i j= -1 := by
  have one : ∀ᵐ x : ℝ ∂fairSigns, x=1 ∨ x= -1 := by
    rw [fairSigns,ae_add_measure_iff]
    constructor <;> apply Measure.ae_smul_measure <;> simp [ae_dirac_eq]
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  have mp := (measurePreserving_eval (μ := fun _ : Fin n => fairSigns) (i := j)).comp
    (measurePreserving_eval (μ := fun _ : Fin n => Measure.pi (fun _ : Fin n => fairSigns)) (i := i))
  exact mp.quasiMeasurePreserving.tendsto_ae.eventually one

theorem singular_bound (t : ℝ) (ht : Transcendental ℚ t) (n : ℕ) :
    (iidColumns (FourCell.cell t) n).real (TieRates.singular n) ≤
      ((iidColumns fairSigns n).real (TieRates.singular n))^2 := by
  let μ := iidColumns fairSigns n
  let S := TieRates.singular n
  let : IsProbabilityMeasure μ := ⟨by simp [μ,iidColumns]⟩
  have hm : MeasurableSet S := by
    have hc : Continuous (fun A : Board n => (A : Matrix (Fin n) (Fin n) ℝ)) := continuous_id
    exact hc.matrix_det.measurable (measurableSet_singleton 0)
  have a : ∀ᵐ z : Board n × Board n ∂μ.prod μ, ∀ i j, z.1 i j=1 ∨ z.1 i j= -1 :=
    (measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.tendsto_ae.eventually (board_signs n)
  have b : ∀ᵐ z : Board n × Board n ∂μ.prod μ, ∀ i j, z.2 i j=1 ∨ z.2 i j= -1 :=
    (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.tendsto_ae.eventually (board_signs n)
  have incl : mix t ⁻¹' S ≤ᵐ[μ.prod μ] S ×ˢ S := by
    filter_upwards [a,b] with z ha hb h
    exact SpecializeDet.two_signs t ht (Matrix.of z.1) (Matrix.of z.2) ha hb h
  have mass := measure_mono_ae incl
  rw [(board_law t n).measure_preimage hm.nullMeasurableSet] at mass
  simpa only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, sq] using
    ENNReal.toReal_mono (measure_ne_top _ _) mass

end GameUniqueness.FourProbability
