import MatrixGames.MixedLawSingularityAndTieRates
import MatrixGames.ExponentialRootRates

namespace GameUniqueness.InformationBudget
open Real Filter MeasureTheory AtomicBridge SharpTieLower
open scoped Classical Topology

/-- Entropy cost of short circuits, and cost of a square of cells
all lying in the high-mass part of a dimension-dependent law. -/
theorem radius {m : ℕ → ℝ} (hm : ∀ n, 0 ≤ m n) (hle : ∀ n, m n ≤ 1)
    (many : Tendsto (fun n : ℕ => (n:ℝ)*(1-m n)) atTop atTop)
    {a b : ℝ} (ha : 0<a) (hab : a<b) (hb : b<1) :
    ∀ᶠ n : ℕ in atTop, ∃ K : ℕ, K≤n ∧
      ((maskBall (∅ : Finset (Fin n)) K).card:ℝ)^2*a^(n-K) ≤ b^n ∧
      (4:ℝ)^n*(m n)^(K*K) ≤ b^n := by
  let ρ := (log b-log a)/4
  have hb0 := ha.trans hab
  have hρ : 0<ρ := div_pos (sub_pos.mpr (Real.log_lt_log ha hab)) (by norm_num)
  have hla : 0< -log a := neg_pos.mpr (Real.log_neg ha (hab.trans hb))
  obtain ⟨δ₀,hδ₀,ent⟩ := small_entropy ρ hρ
  let δ := min δ₀ (min 1 (ρ/(-log a)))
  have hδ : 0<δ := lt_min hδ₀ (lt_min zero_lt_one (div_pos hρ hla))
  have hδ₁ : δ≤1 := (min_le_right ..).trans (min_le_left ..)
  have hδl : δ*(-log a)≤ρ := (le_div_iff₀ hla).mp ((min_le_right ..).trans (min_le_right ..))
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have scale := many.const_mul_atTop (show 0<δ^2/4 by positivity)
  filter_upwards [(ht.const_mul_atTop hδ).eventually_ge_atTop 2,
    scale.eventually_ge_atTop (log 4-log b)] with n H₁ H₂
  let K := ⌊δ*n⌋₊
  have hn0 : 0≤(n:ℝ) := Nat.cast_nonneg _
  have hk₁ : (K:ℝ)≤δ*n := Nat.floor_le (by positivity)
  have hk₂ : δ*n < (K:ℝ)+1 := Nat.lt_floor_add_one _
  have hkn : K≤n := by exact_mod_cast hk₁.trans ((mul_le_mul_of_nonneg_right hδ₁ hn0).trans_eq (one_mul _))
  refine ⟨K,hkn,?_,?_⟩
  · have hcard := ent n K ∅ (hk₁.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hn0))
    have hpow : a^(n-K) = exp (((n:ℝ)-K)*log a) := by
      rw [←Nat.cast_sub hkn,Real.exp_nat_mul,Real.exp_log ha]
    have hbase : b^n = exp ((n:ℝ)*log b) := by rw [Real.exp_nat_mul,Real.exp_log hb0]
    rw [hpow,hbase]
    have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
    apply (mul_le_mul_of_nonneg_right sq (Real.exp_pos _).le).trans
    rw [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
    have hcost : (K:ℝ)*(-log a) ≤ ρ*n := by
      apply (mul_le_mul_of_nonneg_right hk₁ hla.le).trans
      nlinarith only [mul_le_mul_of_nonneg_right hδl hn0]
    dsimp [ρ] at hcost ⊢
    have hg := mul_le_mul_of_nonneg_right (Real.log_lt_log ha hab).le hn0
    norm_num
    nlinarith only [hcost,hg]
  · have H : 2≤δ*(n:ℝ) := H₁
    have lo : δ*n ≤ 2*(K:ℝ) := by linarith
    have sq := mul_self_le_mul_self (by positivity : 0 ≤ δ*(n:ℝ)) lo
    have p : 0 ≤ 1-m n := sub_nonneg.mpr (hle n)
    have cost := mul_le_mul_of_nonneg_right sq p
    change log 4-log b ≤ δ^2/4*((n:ℝ)*(1-m n)) at H₂
    have need := mul_le_mul_of_nonneg_right H₂ hn0
    have hpow : m n ≤ exp (-(1-m n)) := by linarith [add_one_le_exp (-(1-m n))]
    calc
      _ ≤ 4^n*(exp (-(1-m n)))^(K*K) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hm n) hpow _) (by positivity)
      _ = exp ((n:ℝ)*log 4 + (K:ℝ)*K*(-(1-m n))) := by
        rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num : 0<(4:ℝ))]
        congr 1
        rw [←Real.exp_nat_mul]
        push_cast
        rfl
      _ ≤ exp ((n:ℝ)*log b) := Real.exp_le_exp.mpr (by nlinarith only [cost,need])
      _ = _ := by rw [Real.exp_nat_mul,Real.exp_log hb0]

end GameUniqueness.InformationBudget