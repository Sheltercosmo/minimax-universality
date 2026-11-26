import SmallAtomRateCriterion
import MatrixGames.SymmetricMatrixGameTheorem

namespace GameUniqueness.UnifiedResearch
open MeasureTheory ProbabilityTheory Filter Real SharpTieLower RootRate SharpTieConverse
open scoped Topology ENNReal

private theorem bounds (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ ≠ Measure.dirac 0)
    (a : ℝ) (ha : 0<μ.real {a}) : 0<base μ ∧ base μ<1 := by
  obtain ⟨lt,upper⟩ := RectangularDefect.symmetric_atom_ceiling μ sym nz
  let p := max (μ {0}) (1/2 : ℝ≥0∞)
  have fin : p ≠ ∞ := ne_top_of_lt (lt.trans ENNReal.one_lt_top)
  have cap : p.toReal < 1 := by simpa using (ENNReal.toReal_lt_toReal fin (by simp)).mpr lt
  have diag : collision μ ≤ p.toReal := by
    apply ENNReal.toReal_mono fin
    apply fresh_test_le _ _ (measurableSet_eq_fun measurable_fst measurable_snd)
    intro y
    have h : Prod.mk y ⁻¹' {z : ℝ×ℝ | z.1=z.2} = {y} := by ext; simp [eq_comm]
    rw [h]; exact upper y
  have lower := measureReal_mono (μ:=μ.prod μ)
    (show ({a}:Set ℝ) ×ˢ ({a}:Set ℝ) ⊆ {z : ℝ×ℝ | z.1=z.2} from fun _ h => h.1.trans h.2.symm)
  rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul] at lower
  exact ⟨((mul_pos ha ha).trans_le lower).trans_le (le_max_right ..),
    max_lt ((ENNReal.toReal_mono fin (upper 0)).trans_lt cap) (diag.trans_lt cap)⟩

/-- Gaussian fluctuations and exact optimal faces concern one and the same
entry law. Atomic ties obey a rank-rate equivalence, with an intrinsic
sufficient condition for attaining the explicit rate. -/
structure Conclusion (μ : Measure ℝ) [IsProbabilityMeasure μ] : Prop where
  typical : IidTheory.Conclusions μ (sqrt (variance id μ))
  atoms : ∀ a : ℝ, 0<μ.real {a} →
    (TieRates.transformedBase (base μ) ≤ liminf (FairTieBase.root μ) atTop) ∧
    limsup (FairTieBase.root μ) atTop = TieRates.transformedBase (rate (singular μ)) ∧
    (Tendsto (FairTieBase.root μ) atTop (𝓝 (TieRates.transformedBase (base μ))) ↔
      Tendsto (nth (singular μ)) atTop (𝓝 (base μ))) ∧
    (Tendsto (fun n : ℕ => (n:ℝ)*(1-μ.real (SmallAtoms.heavy μ ((base μ)^n)))) atTop atTop →
      Tendsto (FairTieBase.root μ) atTop (𝓝 (TieRates.transformedBase (base μ))))

theorem main (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (second : Integrable (fun x : ℝ => x^2) μ) (nz : μ ≠ Measure.dirac 0) : Conclusion μ := by
  refine ⟨(IidTheory.of_nondegenerate μ sym second nz).2,fun a ha => ?_⟩
  obtain ⟨hp,hu⟩ := bounds μ sym nz a ha
  exact ⟨FairTieBase.liminf_lower μ sym nz hp,SharpTieRate.of_atom μ sym nz a ha,
    SharpEquivalence.sharp_iff μ sym nz hp,fun many => (InformationLaw.sharp μ sym nz hp hu many).2⟩

end GameUniqueness.UnifiedResearch
#print axioms GameUniqueness.UnifiedResearch.main
