import SmallAtomEntropyBounds
import SmallAtomSingularityBound
import TieAndSingularityRateEquivalence

namespace GameUniqueness.InformationLaw
open Real Filter MeasureTheory SharpTieLower RootRate SharpTieConverse
open scoped Topology

/-- Sizes may have different sets of common symbols. The fresh-cell test and
the all-common rectangle give a sharp rate if the excluded mass is large
enough on the scale 1/n. -/
theorem sharp (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ ≠ Measure.dirac 0)
    (ha : 0<base μ) (ha' : base μ<1)
    (many : Tendsto (fun n : ℕ => (n:ℝ)*(1-μ.real (SmallAtoms.heavy μ ((base μ)^n)))) atTop atTop) :
    Tendsto (nth (singular μ)) atTop (𝓝 (base μ)) ∧
    Tendsto (FairTieBase.root μ) atTop (𝓝 (TieRates.transformedBase (base μ))) := by
  suffices lim : Tendsto (nth (singular μ)) atTop (𝓝 (base μ)) from
    ⟨lim,(SharpEquivalence.sharp_iff μ sym nz ha).mpr lim⟩
  let a := base μ
  let B := fun n : ℕ => SmallAtoms.heavy μ (a^n)
  have sm (n : ℕ) : 0≤singular μ n := measureReal_nonneg
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [eventually_ge_atTop 2] with n hn
    apply hx.trans_le
    rw [nth,one_div,Real.le_rpow_inv_iff_of_pos ha.le (sm n)
      (Nat.cast_pos.mpr (show 0<n by omega)),Real.rpow_natCast]
    exact singular_lower μ n hn
  · intro x hx
    obtain ⟨b,hb,hi⟩ := exists_between (lt_min hx ha')
    have bl := hi.trans_le (min_le_left ..)
    have bu := hi.trans_le (min_le_right ..)
    have bp := ha.trans hb
    have xp := ha.trans hx
    have radius := InformationBudget.radius (m:=fun n => μ.real (B n))
      (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one) many ha hb bu
    have poly := tendsto_pow_const_mul_const_pow_of_lt_one 2 (div_nonneg ha.le bp.le)
      ((div_lt_one bp).mpr hb)
    have shrink := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg bp.le xp.le)
      ((div_lt_one xp).mpr bl)
    filter_upwards [eventually_gt_atTop (0:ℕ),radius,poly.eventually_le_const zero_lt_one,
      shrink.eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with n hn ⟨K,_,hs,hd⟩ p q
    have aq : 0≤a^n := pow_nonneg ha.le _
    have fin := SmallAtoms.finite_bound μ hn K (B n) (SmallAtoms.measurable_heavy μ aq)
      (a^n) aq (fun _ h => le_of_not_gt h)
    change (n:ℝ)^2*(a/b)^n≤1 at p
    rw [div_pow,←mul_div_assoc,div_le_iff₀ (pow_pos bp n),one_mul] at p
    change (b/x)^n<1/4 at q
    rw [div_pow,div_lt_div_iff₀ (pow_pos xp n) (by norm_num : (0:ℝ)<4),one_mul] at q
    rw [nth,one_div,Real.rpow_inv_lt_iff_of_pos (sm n) xp.le (Nat.cast_pos.mpr hn),
      Real.rpow_natCast]
    change (iidColumns μ n).real (TieRates.singular n) < _
    linarith only [fin,hs,hd,p,q]

end GameUniqueness.InformationLaw
#print axioms GameUniqueness.InformationLaw.sharp
