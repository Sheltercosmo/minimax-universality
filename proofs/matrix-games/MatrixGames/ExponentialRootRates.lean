import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace GameUniqueness.RootRate
open Filter Real
open scoped Topology

noncomputable def nth (f : ℕ → ℝ) (n : ℕ) := (f n)^(1/(n:ℝ))
noncomputable def rate (f : ℕ → ℝ) := limsup (nth f) atTop

structure Probabilities (f : ℕ → ℝ) : Prop where
  nonneg : ∀ n,0≤f n
  le_one : ∀ n,f n≤1

variable {f : ℕ → ℝ}

theorem upper_bounded (h : Probabilities f) : atTop.IsBoundedUnder (·≤·) (nth f) := by
  refine ⟨1,?_⟩
  change ∀ᶠ n : ℕ in atTop, nth f n≤1
  exact .of_forall fun n => rpow_le_one (h.nonneg n) (h.le_one n) (by positivity)

theorem lower_bounded (h : Probabilities f) : atTop.IsBoundedUnder (·≥·) (nth f) := by
  refine ⟨0,?_⟩
  change ∀ᶠ n : ℕ in atTop, 0≤nth f n
  exact .of_forall fun n => rpow_nonneg (h.nonneg n) _

theorem bounds (h : Probabilities f) : 0≤rate f ∧ rate f≤1 := by
  have hi (n) : nth f n≤1 := rpow_le_one (h.nonneg n) (h.le_one n) (by positivity)
  have lo (n) : 0≤nth f n := rpow_nonneg (h.nonneg n) _
  exact ⟨le_limsup_of_le (upper_bounded h) (fun b p => by obtain ⟨k,hk⟩ := p.exists; exact (lo k).trans hk),
    limsup_le_of_le (isCoboundedUnder_le_of_le _ lo) (.of_forall hi)⟩

theorem power_of_lt (h : Probabilities f) {b : ℝ} (hfb : rate f<b) (hb : b≤1) :
    ∃ C>0, ∀ n : ℕ, f n≤C*b^n := by
  have hp := (bounds h).1.trans_lt hfb
  obtain ⟨M,H⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hfb (upper_bounded h))
  refine ⟨1+(b^(M+1))⁻¹,by positivity,fun n => ?_⟩
  by_cases hh : M+1≤n
  · have hn : 0<n := by omega
    have p := H n (by omega)
    change (f n)^(1/(n:ℝ))<b at p
    rw [one_div,rpow_inv_lt_iff_of_pos (h.nonneg _) hp.le (Nat.cast_pos.mpr hn),rpow_natCast] at p
    exact p.le.trans (le_mul_of_one_le_left (pow_nonneg hp.le _) (by have := inv_pos.mpr (pow_pos hp (M+1)); linarith))
  · have l := pow_le_pow_of_le_one hp.le hb (show n≤M+1 by omega)
    have h' := mul_le_mul_of_nonneg_left l (inv_nonneg.mpr (pow_nonneg hp.le (M+1)))
    rw [inv_mul_cancel₀ (pow_pos hp _).ne'] at h'
    exact (h.le_one n).trans (h'.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hp.le n)))

theorem upper_of_power (h : Probabilities f) {C b : ℝ} (hC : 0<C) (hb : 0≤b)
    (bound : ∀ n : ℕ,f n≤C*b^n) : rate f≤b := by
  apply (limsup_le_iff (isCoboundedUnder_le_of_le _ (fun n => (show 0≤nth f n from rpow_nonneg (h.nonneg n) _))) (upper_bounded h)).mpr
  intro a ha
  have hp := hb.trans_lt ha
  have cv := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb hp.le) ((div_lt_one hp).mpr ha)
  filter_upwards [cv.eventually_lt_const (inv_pos.mpr hC),eventually_gt_atTop (0:ℕ)] with n small pos
  change (f n)^(1/(n:ℝ))<a
  rw [one_div,rpow_inv_lt_iff_of_pos (h.nonneg n) hp.le (Nat.cast_pos.mpr pos),rpow_natCast]
  apply (bound n).trans_lt
  rw [div_pow] at small
  have s := (div_lt_iff₀ (pow_pos hp n)).mp small
  have u := mul_lt_mul_of_pos_left s hC
  simpa only [←mul_assoc,mul_inv_cancel₀ hC.ne',one_mul] using u

end GameUniqueness.RootRate
