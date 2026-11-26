import MatrixGames.AtomicNullVectorRectangles
import MatrixGames.HammingBallEntropy
import MatrixGames.MixedSingularityAndTieDecay

namespace GameUniqueness.MixedSharpBudget
open Real Filter MeasureTheory Set AtomicBridge SharpTieLower
open scoped Topology ENNReal Classical

/-- Both obstructions fit any strictly larger exponential base by choosing a
small positive linear support cutoff. -/
theorem radius {m a b : ℝ} (hm : 0≤m) (hm' : m<1) (ha : 0<a) (hab : a<b) (hb : b<1) :
    ∀ᶠ n : ℕ in atTop, ∃ K : ℕ, K≤n ∧
      ((maskBall (∅ : Finset (Fin n)) K).card:ℝ)^2 * a^(n-K) ≤ b^n ∧
      (4:ℝ)^n*m^(K*K) ≤ b^n := by
  let ρ := (log b-log a)/4
  have hb0 := ha.trans hab
  have hρ : 0<ρ := div_pos (sub_pos.mpr (Real.log_lt_log ha hab)) (by norm_num)
  have hla : 0< -log a := neg_pos.mpr (Real.log_neg ha (hab.trans hb))
  obtain ⟨δ₀,hδ₀,ent⟩ := small_entropy ρ hρ
  let δ := min δ₀ (min 1 (ρ/(-log a)))
  have hδ : 0<δ := lt_min hδ₀ (lt_min zero_lt_one (div_pos hρ hla))
  have hδ₁ : δ≤1 := (min_le_right ..).trans (min_le_left ..)
  have hδl : δ*(-log a)≤ρ := (le_div_iff₀ hla).mp ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨D,hD⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hm hm').eventually_le_const
    (by positivity : 0<b/4)).exists
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(ht.const_mul_atTop hδ).eventually_ge_atTop 2,
    (ht.const_mul_atTop (mul_pos hδ hδ)).eventually_ge_atTop (4*(D:ℝ))] with n H₁ H₂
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
  · change 2≤δ*(n:ℝ) at H₁
    change 4*(D:ℝ) ≤ (δ*δ)*(n:ℝ) at H₂
    have hlow : δ*n≤2*(K:ℝ) := by linarith
    have hsq : D*n ≤ K*K := by
      have hh := mul_self_le_mul_self (by positivity : 0≤δ*(n:ℝ)) hlow
      have mul := mul_le_mul_of_nonneg_right H₂ hn0
      exact_mod_cast (show (D:ℝ)*n ≤ (K:ℝ)*K by nlinarith only [hh,mul])
    calc
      _ ≤ (4:ℝ)^n * m^(D*n) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hm hm'.le hsq) (by positivity)
      _ = (4*m^D)^n := by rw [mul_pow,pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith [hD]) n

theorem base_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : 0<(atomMass μ).toReal)
    (hd : (atomMass μ).toReal<1) : 0<base μ ∧ base μ<1 ∧ μ≠Measure.dirac 0 := by
  have hfin := measure_ne_top μ (atomSet μ)
  have ne : (atomSet μ).Nonempty := by
    by_contra! h
    simp [atomMass,h] at hp
  obtain ⟨x,hx⟩ := ne
  have atom : 0<μ {x} := hx
  have diag : (μ {x})*(μ {x}) ≤ (μ.prod μ) {z : ℝ×ℝ | z.1=z.2} := by
    rw [←Measure.prod_prod]
    apply measure_mono
    rintro ⟨_,_⟩ ⟨hx,hy⟩; exact hx.trans hy.symm
  have hc : 0<collision μ := ENNReal.toReal_pos ((pos_iff_ne_zero.mpr (mul_ne_zero atom.ne' atom.ne')).trans_le diag).ne' (measure_ne_top _ _)
  have top : μ.real {0}≤(atomMass μ).toReal := ENNReal.toReal_mono hfin (singleton_le_atomMass μ 0)
  have topc : collision μ≤(atomMass μ).toReal := by
    apply ENNReal.toReal_mono hfin
    apply fresh_test_le _ _ (measurableSet_eq_fun measurable_fst measurable_snd)
    intro y
    have he : Prod.mk y ⁻¹' {z : ℝ×ℝ | z.1=z.2} = {y} := by ext; simp [eq_comm]
    rw [he]; exact singleton_le_atomMass μ y
  refine ⟨hc.trans_le (le_max_right ..),max_lt (top.trans_lt hd) (topc.trans_lt hd),?_⟩
  intro he
  have hz : μ.real {0}=1 := by simp [he,measureReal_def]
  linarith

end GameUniqueness.MixedSharpBudget
