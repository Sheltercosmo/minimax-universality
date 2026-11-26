import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Lindeberg's tail criterion for projections with fixed finite-variance
inputs. The coefficients form a triangular array and may have either sign. -/

open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace GameUniqueness.WeightedLindeberg

noncomputable def tail (d ε t : ℝ) : ℝ := if ε < d * |t| then t^2 else 0

private theorem tail_nonneg (d ε t : ℝ) : 0 ≤ tail d ε t := by
  unfold tail
  split <;> positivity

private theorem tail_le_sq (d ε t : ℝ) : tail d ε t ≤ t^2 := by
  unfold tail
  split
  · exact le_rfl
  · exact sq_nonneg _

private theorem integrable_tail (μ : Measure ℝ) (h₂ : Integrable (fun t : ℝ => t^2) μ)
    (d ε : ℝ) : Integrable (tail d ε) μ := by
  exact h₂.indicator (measurableSet_lt measurable_const (measurable_const.mul continuous_abs.measurable))

/-- Square-integrability of the *fixed* source law is enough for this tail
limit; no third moment or finite-dimension uniform tail rate is used. -/
theorem tail_integral_tendsto_zero (μ : Measure ℝ) (h₂ : Integrable (fun t : ℝ => t^2) μ)
    {ε : ℝ} (he : 0 < ε) (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, tail (d n) ε t ∂μ) atTop (𝓝 0) := by
  have H := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ : ℝ => (0:ℝ))
    (fun t : ℝ => t^2) (fun n => (integrable_tail μ h₂ (d n) ε).aestronglyMeasurable)
    h₂ (fun n => ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (tail_nonneg ..)]
      exact tail_le_sq ..) (ae_of_all _ fun t => by
        have ht : Tendsto (fun n => d n * |t|) atTop (𝓝 0) := by simpa using hd.mul_const |t|
        apply tendsto_const_nhds.congr'
        filter_upwards [ht.eventually_lt_const he] with n hn
        simp [tail,not_lt.mpr hn.le])
  simpa only [integral_zero] using H

/-- The exact normalized weighted Lindeberg sum goes to zero for every fixed
threshold. In particular, this proves the Lindeberg input for each independent
fresh-row projection once its coefficient array is infinitesimal. -/
theorem weighted_lindeberg (μ : Measure ℝ) (h₂ : Integrable (fun t : ℝ => t^2) μ)
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (c : (n : ℕ) → ι n → ℝ)
    (hunit : ∀ n, ∑ i, (c n i)^2 = 1) (d : ℕ → ℝ)
    (hmax : ∀ n i, |c n i| ≤ d n) (hd : Tendsto d atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => ∑ i : ι n, ∫ t : ℝ,
      (if ε < |c n i * t| then (c n i * t)^2 else 0) ∂μ) atTop (𝓝 0) := by
  classical
  have eqn (a t : ℝ) : (if ε < |a*t| then (a*t)^2 else 0) = a^2 * tail |a| ε t := by
    simp only [tail,abs_mul,mul_pow]
    split <;> simp
  simp_rw [eqn,integral_const_mul]
  apply squeeze_zero (fun n => Finset.sum_nonneg fun i _ =>
    mul_nonneg (sq_nonneg _) (integral_nonneg (fun t => tail_nonneg ..))) _ (tail_integral_tendsto_zero μ h₂ he d hd)
  intro n
  calc
    _ ≤ ∑ i, (c n i)^2 * ∫ t, tail (d n) ε t ∂μ := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply integral_mono (integrable_tail μ h₂ _ _) (integrable_tail μ h₂ _ _)
      intro t
      unfold tail
      split_ifs with h h' h'
      · exact le_rfl
      · exact False.elim (h' (h.trans_le (mul_le_mul_of_nonneg_right (hmax n i) (abs_nonneg _))))
      · exact sq_nonneg _
      · exact le_rfl
    _ = _ := by rw [← Finset.sum_mul, hunit, one_mul]

/-- Uniform integrability of the empirical squared, dimension-rescaled
coordinates (the tail in W₂ convergence) forces every weight to be small. -/
theorem infinitesimal_of_empirical_tail {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (c : (n : ℕ) → ι n → ℝ)
    (hUI : ∀ η : ℝ, 0 < η → ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      ∑ i, (if K < (n:ℝ) * (c n i)^2 then (c n i)^2 else 0) ≤ η) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i, |c n i| ≤ ε := by
  intro ε hε
  obtain ⟨K,hK⟩ := hUI (ε^2) (sq_pos_of_pos hε)
  have hlim := tendsto_const_div_atTop_nhds_zero_nat K
  filter_upwards [hK,hlim.eventually_lt_const (sq_pos_of_pos hε), eventually_ge_atTop 1]
    with n htail hratio hn
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  intro i
  apply (sq_le_sq₀ (abs_nonneg _) hε.le).mp
  rw [sq_abs]
  by_cases hi : K < (n:ℝ) * (c n i)^2
  · have hsingle := Finset.single_le_sum (s := (Finset.univ : Finset (ι n)))
        (f := fun j => if K < (n:ℝ)*(c n j)^2 then (c n j)^2 else 0)
        (fun j _ => by dsimp only; split <;> positivity) (Finset.mem_univ i)
    simp only [if_pos hi] at hsingle
    exact hsingle.trans htail
  · have hx := (div_lt_iff₀ hn').mp hratio
    have hh := le_of_not_gt hi
    nlinarith

/-- Projection Lindeberg condition directly from the empirical quadratic
tail criterion, with the maximum coefficient constructed internally. -/
theorem weighted_lindeberg_of_empirical_tail (μ : Measure ℝ)
    (h₂ : Integrable (fun t : ℝ => t^2) μ)
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Nonempty (ι n)]
    (c : (n : ℕ) → ι n → ℝ) (hunit : ∀ n, ∑ i, (c n i)^2 = 1)
    (hUI : ∀ η : ℝ, 0 < η → ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      ∑ i, (if K < (n:ℝ) * (c n i)^2 then (c n i)^2 else 0) ≤ η)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => ∑ i : ι n, ∫ t : ℝ,
      (if ε < |c n i * t| then (c n i * t)^2 else 0) ∂μ) atTop (𝓝 0) := by
  classical
  let d (n : ℕ) := Finset.univ.sup' Finset.univ_nonempty (fun i => |c n i|)
  have hbound (n : ℕ) (i : ι n) : |c n i| ≤ d n :=
    Finset.le_sup' (fun j => |c n j|) (Finset.mem_univ i)
  apply weighted_lindeberg μ h₂ c hunit d hbound _ he
  apply Metric.tendsto_nhds.mpr
  intro a ha
  filter_upwards [infinitesimal_of_empirical_tail c hUI (a/2) (by positivity)] with n hn
  have hl : 0 ≤ d n := (abs_nonneg _).trans (hbound n (Classical.arbitrary (ι n)))
  have hu : d n ≤ a/2 := Finset.sup'_le _ _ (fun i _ => hn i)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hl]
  linarith

end GameUniqueness.WeightedLindeberg
