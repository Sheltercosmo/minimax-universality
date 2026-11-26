import MatrixGames.ExactTieRootRate

/-! Equivalence of the sharp root limits on the original law and a comparison
principle for rank-preserving approximations. No moment condition is used. -/
namespace GameUniqueness.SharpEquivalence
open MeasureTheory Filter Real SharpTieLower RootRate FairTieBase SharpTieConverse
open scoped Topology

private theorem sing_probs (μ : Measure ℝ) [IsProbabilityMeasure μ] : Probabilities (singular μ) := by
  letI (k : ℕ) : IsProbabilityMeasure (iidColumns μ k) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
  exact ⟨fun _ => measureReal_nonneg,fun _ => measureReal_le_one⟩

private theorem tie_probs (μ : Measure ℝ) [IsProbabilityMeasure μ] : Probabilities (ties μ) := by
  letI (k : ℕ) : IsProbabilityMeasure (iidColumns μ k) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
  constructor <;> intro n <;> unfold ties <;> split
  · exact measureReal_nonneg
  · exact le_rfl
  · exact measureReal_le_one
  · norm_num

private theorem sing_lower (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : 0 ≤ base μ) :
    ∀ᶠ n : ℕ in atTop, base μ ≤ nth (singular μ) n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  unfold nth
  rw [one_div,Real.le_rpow_inv_iff_of_pos hp ((sing_probs μ).nonneg n)
    (Nat.cast_pos.mpr (show 0<n by omega)), Real.rpow_natCast]
  exact singular_lower μ n hn

/-- Attaining the collision/zero-column lower root is equivalent in the
random game and in the random matrix. This is an equivalence of full limits. -/
theorem sharp_iff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ ≠ Measure.dirac 0)
    (hb : 0 < base μ) :
    Tendsto (root μ) atTop (𝓝 (TieRates.transformedBase (base μ))) ↔
      Tendsto (nth (singular μ)) atTop (𝓝 (base μ)) := by
  have identity := SharpTieRate.limsup_eq μ sym nz hb
  constructor
  · intro ht
    have eq := identity.symm.trans ht.limsup_eq
    have rle : rate (singular μ) ≤ base μ := by
      by_contra! h
      have h1 := Real.sqrt_lt_sqrt hb.le h
      have h2 := mul_self_lt_mul_self (show 0 ≤ 1+sqrt (base μ) by positivity)
        (add_lt_add_left h1 1)
      unfold TieRates.transformedBase at eq
      nlinarith only [h2,eq]
    apply tendsto_order.mpr
    exact ⟨fun a ha => (sing_lower μ hb.le).mono fun _ h => ha.trans_le h,
      fun z hz => eventually_lt_of_limsup_lt (rle.trans_lt hz) (upper_bounded (sing_probs μ))⟩
  · intro hs
    have e : rate (singular μ)=base μ := hs.limsup_eq
    exact tendsto_of_le_liminf_of_limsup_le (liminf_lower μ sym nz hb)
      ((identity.trans (congrArg TieRates.transformedBase e)).le)
      (upper_bounded (tie_probs μ)) (lower_bounded (tie_probs μ))

/-- A cellwise map transports independent boards and gives a one-sided
finite-size singularity bound if it preserves vanishing determinants on the
support of the source law. The map need not preserve nonsingularity. -/
theorem singular_mono_of_specialization (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (transport : MeasurePreserving f μ ν) (n : ℕ)
    (preserve : ∀ᵐ A ∂iidColumns μ n, A ∈ TieRates.singular n →
      (fun i j => f (A i j)) ∈ TieRates.singular n) : singular μ n ≤ singular ν n := by
  let F := fun (A : Fin n → Fin n → ℝ) i j => f (A i j)
  have mp : MeasurePreserving F (iidColumns μ n) (iidColumns ν n) :=
    measurePreserving_pi _ _ (fun _ : Fin n => measurePreserving_pi _ _ (fun _ : Fin n => transport))
  letI : IsProbabilityMeasure (iidColumns ν n) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  have H : TieRates.singular n ≤ᵐ[iidColumns μ n] F ⁻¹' TieRates.singular n := preserve
  exact (measure_mono_ae H).trans_eq
    (mp.measure_preimage (TieRates.singular_measurable n).nullMeasurableSet)

/-- For each fixed approximation level it is enough to have eventual
finite-size domination and a root limit. Threshold sizes may depend on the
level in both hypotheses. -/
theorem of_dominating_laws (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ ≠ Measure.dirac 0)
    (hb : 0 < base μ) (ν : ℕ → Measure ℝ) (g : ℕ → ℝ)
    (dom : ∀ m, ∀ᶠ n : ℕ in atTop, singular μ n ≤ singular (ν m) n)
    (sharp : ∀ m, Tendsto (nth (singular (ν m))) atTop (𝓝 (g m)))
    (approx : Tendsto g atTop (𝓝 (base μ))) :
    Tendsto (nth (singular μ)) atTop (𝓝 (base μ)) ∧
      Tendsto (root μ) atTop (𝓝 (TieRates.transformedBase (base μ))) := by
  suffices hs : Tendsto (nth (singular μ)) atTop (𝓝 (base μ)) from
    ⟨hs,(sharp_iff μ sym nz hb).mpr hs⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact (sing_lower μ hb.le).mono fun _ h => ha.trans_le h
  · intro b hb'
    obtain ⟨m,hm⟩ := (approx.eventually_lt_const hb').exists
    filter_upwards [dom m,(sharp m).eventually_lt_const hm] with n h hn
    exact (Real.rpow_le_rpow ((sing_probs μ).nonneg n) h (by positivity : 0 ≤ 1/(n:ℝ))).trans_lt hn

end GameUniqueness.SharpEquivalence

#print axioms GameUniqueness.SharpEquivalence.sharp_iff
#print axioms GameUniqueness.SharpEquivalence.singular_mono_of_specialization
#print axioms GameUniqueness.SharpEquivalence.of_dominating_laws
