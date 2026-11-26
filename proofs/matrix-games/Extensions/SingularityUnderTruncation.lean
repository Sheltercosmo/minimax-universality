import TieAndSingularityRateEquivalence
import MatrixGames.AuxiliaryRowLaw

/-! Coupling and limit steps for the lattice Fourier comparison.
The singularity estimate for the truncated arrays is an explicit hypothesis. -/

namespace GameUniqueness.ClippingRates
open MeasureTheory Real Filter SharpTieLower RootRate SharpTieConverse
open scoped Topology BigOperators

noncomputable def clip (R x : ℝ) := if |x| ≤ R then x else 0

theorem measurable_clip (R : ℝ) : Measurable (clip R) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_id measurable_const

/-- Coupling the two boards cell by cell costs at most the sum of the
individual replacement probabilities. The event may be any Borel board event. -/
theorem board_comparison (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hf : Measurable f) (D : Set ℝ) (hD : MeasurableSet D)
    (unchanged : ∀ x ∉ D, f x = x) (n : ℕ)
    (E : Set (Fin n → Fin n → ℝ)) (hE : MeasurableSet E) :
    (iidColumns μ n).real E ≤ (iidColumns (μ.map f) n).real E + (n : ℝ)^2 * μ.real D := by
  classical
  let ν := μ.map f
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map hf.aemeasurable
  let P := iidColumns μ n
  letI : IsProbabilityMeasure P := ⟨by simp [P, iidColumns, Measure.pi_univ]⟩
  let F := fun (A : Fin n → Fin n → ℝ) i j => f (A i j)
  let B := fun (ij : Fin n × Fin n) => {A : Fin n → Fin n → ℝ | A ij.1 ij.2 ∈ D}
  have mp : MeasurePreserving F P (iidColumns ν n) :=
    measurePreserving_pi _ _ (fun _ : Fin n => measurePreserving_pi _ _
      (fun _ : Fin n => (show MeasurePreserving f μ ν from ⟨hf,rfl⟩)))
  have cell (ij : Fin n × Fin n) : P.real (B ij) = μ.real D := by
    have eval : MeasurePreserving (fun A : Fin n → Fin n → ℝ => A ij.1 ij.2) P μ :=
      (AuxiliaryRowEnergy.coordinate (fun _ : Fin n × Fin n => μ) ij).comp
        (iidColumns_flatten μ n)
    exact congrArg ENNReal.toReal (eval.measure_preimage hD.nullMeasurableSet)
  have cover : E ⊆ (F ⁻¹' E) ∪ ⋃ ij, B ij := by
    intro A hA
    by_cases some : ∃ ij, A ∈ B ij
    · exact Or.inr (Set.mem_iUnion.mpr some)
    · have eqn : F A = A := by
        funext i j
        exact unchanged _ (fun h => some ⟨(i,j),h⟩)
      exact Or.inl (show F A ∈ E by simpa [eqn] using hA)
  have a := (measureReal_mono (μ:=P) cover).trans (measureReal_union_le _ _)
  have b := measureReal_iUnion_fintype_le (μ:=P) B
  have mv : P.real (F ⁻¹' E) = (iidColumns ν n).real E :=
    congrArg ENNReal.toReal (mp.measure_preimage hE.nullMeasurableSet)
  rw [mv] at a
  simp only [cell, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at b
  rw [←sq (n:ℝ)] at b
  exact a.trans (add_le_add_left b _)

/-- A finite second entry moment gives a finite-dimensional coupling bound
for the singularity event at every positive clipping threshold. -/
theorem singular_clip (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h₂ : Integrable (fun x : ℝ => x^2) μ) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    singular μ n ≤ singular (μ.map (clip R)) n + (n:ℝ)^2 * ((∫ x : ℝ, x^2 ∂μ) / R^2) := by
  have markov := mul_meas_ge_le_integral_of_nonneg (μ:=μ) (f:=fun x : ℝ => x^2)
    (ae_of_all _ fun _ => sq_nonneg _) h₂ (R^2)
  have incl : {x : ℝ | R < |x|} ⊆ {x : ℝ | R^2 ≤ x^2} := by
    intro x hx
    change R < |x| at hx
    simpa using (sq_le_sq₀ hR.le (abs_nonneg x)).mpr hx.le
  have tail : μ.real {x : ℝ | R < |x|} ≤ (∫ x : ℝ, x^2 ∂μ) / R^2 := by
    apply (measureReal_mono incl).trans
    exact (le_div_iff₀ (sq_pos_of_pos hR)).mpr (by simpa [mul_comm] using markov)
  have unionBound := board_comparison μ (clip R) (measurable_clip R)
    {x : ℝ | R < |x|} (measurableSet_lt measurable_const continuous_abs.measurable)
    (fun x h => if_pos (le_of_not_gt h)) n _ (TieRates.singular_measurable n)
  exact unionBound.trans (add_le_add_left (mul_le_mul_of_nonneg_left tail (sq_nonneg _)) _)

/-- A family of fixed comparison laws can have different dimension thresholds.
Its root bounds on the clipped boards and convergence of the comparison
parameters suffice for both full limits on the original boards. -/
theorem of_clipped_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ ≠ Measure.dirac 0)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hp : 0 < base μ)
    (r : ℝ) (hr : 0 < r) (fast : (r^2)⁻¹ < base μ)
    (p : ℕ → ℝ) (pLim : Tendsto p atTop (𝓝 (base μ)))
    (comparison : ∀ k : ℕ, ∀ b : ℝ, p k < b → ∀ᶠ n : ℕ in atTop,
      singular (μ.map (clip (r^n))) n ≤ b^n) :
    Tendsto (nth (singular μ)) atTop (𝓝 (base μ)) ∧
      Tendsto (FairTieBase.root μ) atTop (𝓝 (TieRates.transformedBase (base μ))) := by
  suffices h : Tendsto (nth (singular μ)) atTop (𝓝 (base μ)) from
    ⟨h,(SharpEquivalence.sharp_iff μ sym nz hp).mpr h⟩
  have nonneg (n : ℕ) : 0 ≤ singular μ n := measureReal_nonneg
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [eventually_ge_atTop 2] with n hn
    apply hx.trans_le
    rw [nth, one_div, le_rpow_inv_iff_of_pos hp.le (nonneg n)
      (Nat.cast_pos.mpr (show 0 < n by omega)), rpow_natCast]
    exact singular_lower μ n hn
  · intro x hx
    obtain ⟨b,hab,hbx⟩ := exists_between hx
    have bp := hp.trans hab
    have xp := bp.trans hbx
    obtain ⟨k,hk⟩ := (pLim.eventually_lt_const hab).exists
    let M := ∫ x : ℝ, x^2 ∂μ
    let d := (r^2)⁻¹
    have dp : 0 ≤ d := by dsimp [d]; positivity
    have poly := tendsto_pow_const_mul_const_pow_of_lt_one 2 (div_nonneg dp bp.le)
      ((div_lt_one bp).mpr (fast.trans hab))
    have ratio := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg bp.le xp.le)
      ((div_lt_one xp).mpr hbx)
    filter_upwards [eventually_gt_atTop (0:ℕ), comparison k b hk,
      (poly.mul_const M).eventually_lt_const (by simp : 0*M < 1),
      ratio.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n hn small err budget
    change (n:ℝ)^2 * (d/b)^n * M < 1 at err
    rw [div_pow, ←mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ (pow_pos bp n), one_mul] at err
    change (b/x)^n < 1/2 at budget
    rw [div_pow, div_lt_div_iff₀ (pow_pos xp n) (by norm_num : (0:ℝ)<2), one_mul] at budget
    have cost := singular_clip μ h₂ (pow_pos hr n) n
    have convertCost : M / (r^n)^2 = d^n * M := by
      dsimp [d]
      rw [div_eq_mul_inv, inv_pow, ←pow_mul, ←pow_mul, Nat.mul_comm n 2, mul_comm]
    change singular μ n ≤ _ + (n:ℝ)^2 * (M / (r^n)^2) at cost
    rw [convertCost, ←mul_assoc] at cost
    rw [nth, one_div, rpow_inv_lt_iff_of_pos (nonneg n) xp.le (Nat.cast_pos.mpr hn), rpow_natCast]
    linarith only [cost, small, err, budget]

end GameUniqueness.ClippingRates
