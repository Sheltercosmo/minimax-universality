import TieRatesFromMatrixRank
import Mathlib.RingTheory.Algebraic.Basic

namespace GameUniqueness.FourCell
open MeasureTheory SymmetricEndpoint
open scoped ENNReal

noncomputable def cell (t : ℝ) : Measure ℝ :=
  (fairSigns.prod fairSigns).map (fun z : ℝ×ℝ => (1-t)*z.1+t*z.2)

theorem hm (t : ℝ) : Measurable (fun z : ℝ×ℝ => (1-t)*z.1+t*z.2) := by fun_prop
instance (t : ℝ) : IsProbabilityMeasure (cell t) := Measure.isProbabilityMeasure_map (hm t).aemeasurable

private noncomputable def quarter : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹ * 2⁻¹

theorem expansion (t : ℝ) : cell t =
    (quarter • Measure.dirac 1 + quarter • Measure.dirac (1-2*t)) +
    (quarter • Measure.dirac (-(1-2*t)) + quarter • Measure.dirac (-1)) := by
  unfold cell fairSigns
  simp only [Measure.add_prod, Measure.prod_add, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.dirac_prod_dirac, Measure.map_add _ _ (hm t), Measure.map_smul, Measure.map_dirac' (hm t),
    smul_add, smul_smul, quarter, mul_one, mul_neg_one, sub_add_cancel]
  rw [show (1-t) + -t = 1-2*t by ring,show -(1-t) + t = -(1-2*t) by ring,
    show -(1-t) + -t = -1 by ring]
  ac_rfl

theorem symmetric (t : ℝ) : MeasurePreserving (fun x : ℝ => -x) (cell t) (cell t) := by
  refine ⟨measurable_neg,?_⟩
  simp [expansion, Measure.map_add _ _ measurable_neg, Measure.map_smul,
    Measure.map_dirac' measurable_neg, add_comm, add_left_comm, add_assoc]

private theorem distinct {t : ℝ} (ht : Transcendental ℚ t) :
    1-2*t ≠ 0 ∧ 1-2*t ≠ 1 ∧ 1-2*t ≠ -1 := by
  have avoid (r : ℚ) : t ≠ (r:ℝ) := by
    intro h
    exact ht (h ▸ (isAlgebraic_algebraMap (x:=r) (A:=ℝ)))
  exact ⟨fun h => avoid (1/2) (by push_cast; linarith),
    fun h => avoid 0 (by push_cast; linarith),fun h => avoid 1 (by push_cast; linarith)⟩

private theorem masses {t : ℝ} (ht : Transcendental ℚ t) :
    cell t {0}=0 ∧ cell t {1}=quarter ∧ cell t {1-2*t}=quarter ∧
    cell t {-(1-2*t)}=quarter ∧ cell t {-1}=quarter := by
  obtain ⟨h0,h1,hm1⟩ := distinct ht
  generalize hx : 1-2*t = x at *
  rw [expansion,hx]
  simp [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator, h0, h0.symm, h1, h1.symm, hm1, hm1.symm,
    show -x ≠ x by intro e; apply h0; linarith,
    show x ≠ -x by intro e; apply h0; linarith,
    show -x ≠ 1 by intro e; apply hm1; linarith,
    show 1 ≠ -x by intro e; apply hm1; linarith,
    show -x ≠ -1 by intro e; apply h1; linarith,
    show -1 ≠ -x by intro e; apply h1; linarith] <;> norm_num

theorem nonzero {t : ℝ} (ht : Transcendental ℚ t) : cell t ≠ Measure.dirac 0 := by
  intro e
  have h := (masses ht).1
  simp [e] at h

theorem base {t : ℝ} (ht : Transcendental ℚ t) : SharpTieLower.base (cell t) = 1/4 := by
  obtain ⟨h0, h1, ha, hb, hm⟩ := masses ht
  have hc : SharpTieLower.collision (cell t) = 1/4 := by
    let E := {z : ℝ×ℝ | z.1=z.2}
    have hmE : MeasurableSet E := measurableSet_eq_fun measurable_fst measurable_snd
    have pre (x : ℝ) : Prod.mk x ⁻¹' E={x} := by ext y; exact eq_comm
    change (((cell t).prod (cell t)) E).toReal=1/4
    rw [Measure.prod_apply hmE]
    simp_rw [pre]
    nth_rw 1 [show (∫⁻ x, cell t {x} ∂cell t) =
      (∫⁻ x, cell t {x} ∂((quarter • Measure.dirac 1 + quarter • Measure.dirac (1-2*t)) +
       (quarter • Measure.dirac (-(1-2*t)) + quarter • Measure.dirac (-1)))) from
      congrArg (fun μ : Measure ℝ => ∫⁻ x, cell t {x} ∂μ) (expansion t)]
    simp only [lintegral_add_measure, lintegral_smul_measure,lintegral_dirac,h1,ha,hb,hm]
    norm_num [quarter, ENNReal.toReal_add, ENNReal.toReal_mul, smul_eq_mul]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_mul]
  rw [SharpTieLower.base,hc,measureReal_def,h0]
  norm_num

end GameUniqueness.FourCell
