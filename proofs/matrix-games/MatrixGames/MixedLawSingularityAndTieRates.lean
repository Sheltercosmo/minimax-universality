import MatrixGames.MixedSingularityEntropyBounds
import MatrixGames.SparseDependenceProbability

/-! The sharp square-singularity and square-game tie exponents for laws with
positive atomic mass and a positive diffuse component. -/
namespace GameUniqueness.MixedSharpRate
open MeasureTheory Filter Real Set AtomicBridge SharpTieLower
open scoped Topology Classical

/-- At finite size a sparse relation pays the cost of two short masks. A pair
of dense left and right relations requires a whole rectangle of atoms. -/
theorem finite_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ} (hN : 0<N) (K : ℕ) :
    (iidColumns μ N).real (TieRates.singular N) ≤
      2*(((maskBall (∅ : Finset (Fin N)) K).card:ℝ)^2*(base μ)^(N-K))
        +4^N*(atomMass μ).toReal^(K*K) := by
  exact (MixedSharpBlock.singular_le μ hN K).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (MixedSharpSparse.bound μ N K) (by norm_num)) _)

/-- A finite-dimensional upper bound for each strictly larger exponential base. -/
theorem singular_upper (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (mixed₀ : 0<(atomMass μ).toReal) (mixed₁ : (atomMass μ).toReal<1)
    {b : ℝ} (hb : base μ<b) (hb' : b<1) :
    ∃ C>0, ∀ N : ℕ, (iidColumns μ N).real (TieRates.singular N) ≤ C*b^N := by
  have ha := (MixedSharpBudget.base_bounds μ mixed₀ mixed₁).1
  have bp := ha.trans hb
  have ev : ∀ᶠ N : ℕ in atTop, (iidColumns μ N).real (TieRates.singular N) ≤ 3*b^N := by
    filter_upwards [MixedSharpBudget.radius ENNReal.toReal_nonneg mixed₁ ha hb hb',eventually_gt_atTop (0:ℕ)]
      with N h hn
    obtain ⟨K,hK,hS,hD⟩ := h
    have bd := finite_bound μ hn K
    linarith
  obtain ⟨M,hM⟩ := eventually_atTop.mp ev
  let C := max 3 (b^M)⁻¹
  have C3 : 3≤C := le_max_left ..
  refine ⟨C,lt_of_lt_of_le (by norm_num : (0:ℝ)<3) C3,fun N => ?_⟩
  by_cases hn : M≤N
  · exact (hM N hn).trans (mul_le_mul_of_nonneg_right C3 (pow_nonneg bp.le N))
  · letI : IsProbabilityMeasure (iidColumns μ N) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
    have p : b^M ≤ b^N := pow_le_pow_of_le_one bp.le hb'.le (le_of_not_ge hn)
    calc
      _ ≤ 1 := measureReal_le_one
      _ = (b^M)⁻¹*b^M := (inv_mul_cancel₀ (pow_pos bp M).ne').symm
      _ ≤ C*b^N := mul_le_mul (le_max_right ..) p (pow_nonneg bp.le M) (by positivity)

private theorem singular_limit_of_upper (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ha : 0<base μ) (ha' : base μ<1)
    (upper : ∀ b, base μ<b → b<1 → ∃ C>0, ∀ N : ℕ,
      (iidColumns μ N).real (TieRates.singular N) ≤ C*b^N) :
    Tendsto (fun N : ℕ => ((iidColumns μ N).real (TieRates.singular N))^(1/(N:ℝ))) atTop (𝓝 (base μ)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [eventually_ge_atTop 2] with n hn
    have pos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    apply hx.trans_le
    rw [one_div,Real.le_rpow_inv_iff_of_pos ha.le measureReal_nonneg pos,Real.rpow_natCast]
    exact singular_lower μ n hn
  · intro x hx
    obtain ⟨b,hb,hi⟩ := exists_between (lt_min hx ha')
    have hbx := hi.trans_le (min_le_left ..)
    have h1 := hi.trans_le (min_le_right ..)
    have xp := ha.trans hx
    obtain ⟨C,hC,bd⟩ := upper b hb h1
    have cv := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (ha.trans hb).le xp.le) ((div_lt_one xp).mpr hbx)
    filter_upwards [cv.eventually_lt_const (inv_pos.mpr hC),eventually_gt_atTop (0:ℕ)] with n small hn
    rw [one_div,Real.rpow_inv_lt_iff_of_pos measureReal_nonneg xp.le (Nat.cast_pos.mpr hn),Real.rpow_natCast]
    apply (bd n).trans_lt
    rw [div_pow] at small
    have z := mul_lt_mul_of_pos_left ((div_lt_iff₀ (pow_pos xp n)).mp small) hC
    simpa only [←mul_assoc,mul_inv_cancel₀ hC.ne',one_mul] using z

/-- The singularity exponent requires neither symmetry nor a moment assumption. -/
theorem singularity (μ : Measure ℝ) [IsProbabilityMeasure μ] (h₀ : 0<(atomMass μ).toReal)
    (h₁ : (atomMass μ).toReal<1) :
    Tendsto (fun N : ℕ => ((iidColumns μ N).real (TieRates.singular N))^(1/(N:ℝ))) atTop (𝓝 (base μ)) := by
  obtain ⟨hp,hu,_⟩ := MixedSharpBudget.base_bounds μ h₀ h₁
  exact singular_limit_of_upper μ hp hu (fun _ hb hb' => singular_upper μ h₀ h₁ hb hb')

/-- For symmetric mixed laws the singularity result gives the actual game tie
rate, including mixed laws with infinitely many atoms or no second moment. -/
theorem ties (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x:ℝ => -x) μ μ) (h₀ : 0<(atomMass μ).toReal)
    (h₁ : (atomMass μ).toReal<1) :
    Tendsto (FairTieBase.root μ) atTop (𝓝 (TieRates.transformedBase (base μ))) := by
  obtain ⟨hp,hu,nz⟩ := MixedSharpBudget.base_bounds μ h₀ h₁
  exact FairTieBase.tendsto_of_singularity μ sym nz hp hu
    (fun _ hb hb' => singular_upper μ h₀ h₁ hb hb')

end GameUniqueness.MixedSharpRate
