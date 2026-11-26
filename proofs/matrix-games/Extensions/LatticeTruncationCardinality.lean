import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval

/-! Size of the rank-one integer progression containing an exponentially
truncated alphabet, with the asymptotic quantifiers from BVW, Theorem 2.2. -/
namespace GameUniqueness.LatticeProgression
open Real Filter

noncomputable def interval (r : ℝ) (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(⌈r^n⌉₊ : ℤ)) (⌈r^n⌉₊ : ℤ)

theorem contains {r : ℝ} {n : ℕ} {j : ℤ} (bound : |(j : ℝ)| ≤ r^n) :
    j ∈ interval r n := by
  have h := abs_le.mp (bound.trans (Nat.le_ceil _))
  apply Finset.mem_Icc.mpr
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem cardinality (r : ℝ) (n : ℕ) : (interval r n).card = 2 * ⌈r^n⌉₊ + 1 := by
  unfold interval
  rw [Int.card_Icc]
  omega

/-- Every fixed positive power coefficient eventually works. This is the
precise upper-bound meaning of an alphabet of cardinality at most n^(o(n)). -/
theorem cardinality_bound {r : ℝ} (hr : 1 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((interval r n).card : ℝ) ≤ (n:ℝ)^(ε*n) := by
  have grow := (tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [grow.eventually_ge_atTop (5*r),eventually_ge_atTop (1:ℕ)] with n large hn
  have rp : 0 ≤ r := zero_le_one.trans hr
  have rn := pow_nonneg rp n
  have one := one_le_pow₀ hr (n:=n)
  have ceil := Nat.ceil_lt_add_one rn
  have five : (5:ℝ) ≤ 5^n := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) hn)
  rw [cardinality]
  push_cast
  calc
    _ ≤ 5*r^n := by linarith
    _ ≤ 5^n*r^n := mul_le_mul_of_nonneg_right five rn
    _ = (5*r)^n := (mul_pow ..).symm
    _ ≤ ((n:ℝ)^ε)^n := pow_le_pow_left₀ (by positivity) large n
    _ = _ := by rw [←rpow_natCast, ←rpow_mul (Nat.cast_nonneg n)]

end GameUniqueness.LatticeProgression
