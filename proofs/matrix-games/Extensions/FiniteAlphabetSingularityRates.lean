import AlgebraicallyIndependentPayoffs

/-! Numerical interfaces to the published random-matrix bounds. No published
inequality is installed as an axiom. Each endpoint records its required input. -/

namespace GameUniqueness.LiteratureRates
open MeasureTheory Real Filter SharpTieLower RootRate SharpTieConverse
open scoped Topology

/-- The zero-threshold upper bound in Jain--Sah--Sawhney, Theorem 1.4.
The threshold in the board size may depend on the positive slack. -/
def JssBound (μ : Measure ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    singular μ n ≤ 2 * n * (μ.real {0})^n + (1 + ε)^n * (collision μ)^n

private theorem rate_of_upper (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : 0 < base μ)
    (upper : ∀ x : ℝ, base μ < x → ∀ᶠ n : ℕ in atTop, singular μ n < x^n) :
    Tendsto (nth (singular μ)) atTop (𝓝 (base μ)) := by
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
    filter_upwards [eventually_gt_atTop (0 : ℕ), upper x hx] with n hn bound
    rwa [nth, one_div, rpow_inv_lt_iff_of_pos (nonneg n) (hp.trans hx).le
      (Nat.cast_pos.mpr hn), rpow_natCast]

/-- The published two-term estimate implies the full singularity root limit,
also for nonsymmetric laws. Polynomial prefactors contribute no root loss. -/
theorem singular_of_jss (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : 0 < base μ) (H : JssBound μ) :
    Tendsto (nth (singular μ)) atTop (𝓝 (base μ)) := by
  apply rate_of_upper μ hp
  intro x hx
  obtain ⟨b,hab,hbx⟩ := exists_between hx
  have bp := hp.trans hab
  have xp := bp.trans hbx
  let ε := b / base μ - 1
  have ep : 0 < ε := sub_pos.mpr ((one_lt_div hp).mpr hab)
  have eqn : (1 + ε) * base μ = b := by
    dsimp [ε]
    field_simp
  have geom := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg bp.le xp.le)
    ((div_lt_one xp).mpr hbx)
  have poly := tendsto_pow_const_mul_const_pow_of_lt_one 1 (div_nonneg hp.le bp.le)
    ((div_lt_one bp).mpr hab)
  filter_upwards [H ε ep, poly.eventually_lt_const zero_lt_one,
    geom.eventually_lt_const (by norm_num : (0:ℝ)<1/3)] with n upper p r
  change (n:ℝ)^1 * (base μ / b)^n < 1 at p
  rw [pow_one, div_pow, ←mul_div_assoc, div_lt_iff₀ (pow_pos bp n), one_mul] at p
  change (b / x)^n < 1/3 at r
  rw [div_pow, div_lt_div_iff₀ (pow_pos xp n) (by norm_num : (0:ℝ)<3), one_mul] at r
  have z := pow_le_pow_left₀ (measureReal_nonneg : 0 ≤ μ.real {0})
    (le_max_left (μ.real {0}) (collision μ)) n
  have c := pow_le_pow_left₀ (show 0 ≤ collision μ from measureReal_nonneg)
    (le_max_right (μ.real {0}) (collision μ)) n
  change _ ≤ (base μ)^n at z c
  have small := (mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) n)).trans_lt p
  have big := mul_le_mul_of_nonneg_left c (pow_nonneg ((show (0:ℝ) < 1 by norm_num).trans
    (lt_add_of_pos_right 1 ep)).le n)
  rw [←mul_pow (1 + ε) (base μ), eqn] at big
  linarith only [upper, small, big, r]

/-- A symmetric finite law's tie limit from its own JSS upper estimate. -/
theorem ties_of_jss (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ ≠ Measure.dirac 0)
    (hp : 0 < base μ) (H : JssBound μ) :
    Tendsto (FairTieBase.root μ) atTop (𝓝 (TieRates.transformedBase (base μ))) :=
  (SharpEquivalence.sharp_iff μ sym nz hp).mpr (singular_of_jss μ hp H)

/-- The countable-alphabet reduction takes only the numerical JSS inequality
for each nondegenerate finite alphabet. No uniformity across alphabets is needed. -/
theorem independent_alphabet_of_jss
    (jss : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      (∃ S : Finset ℝ, ∀ᵐ x ∂ν, x ∈ S) → 0 < base ν → base ν < 1 → JssBound ν)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ ≠ Measure.dirac 0)
    (hp : 0 < base μ) (hu : base μ < 1) {a : ℕ → ℝ} (ha : AlgebraicIndependent ℚ a)
    (alphabet : ∀ᵐ x ∂μ, x = 0 ∨ ∃ k, x = a k ∨ x = -a k) :
    Tendsto (nth (singular μ)) atTop (𝓝 (base μ)) ∧
      Tendsto (FairTieBase.root μ) atTop (𝓝 (TieRates.transformedBase (base μ))) :=
  AlgebraicLaw.sharp (fun ν _ hfin hpos hlt =>
    singular_of_jss ν hpos (jss ν hfin hpos hlt)) μ sym nz hp hu ha alphabet

end GameUniqueness.LiteratureRates
