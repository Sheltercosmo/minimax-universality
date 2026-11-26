import MatrixGames.FairSignTieLowerRate

/-! Inversion of the diagonal binomial transform by the negative-binomial
generating function. This does not assume a limiting singularity exponent. -/
namespace GameUniqueness.SharpTieConverse
open MeasureTheory Real Filter FairTieBase
open scoped Topology

/-- A uniform bound on every binomial coefficient times v(k) controls
the exponential rate of v(k), also along sparse exceptional subsequences. -/
theorem invert_binomial (v : ℕ → ℝ) {D x y : ℝ} (hD : 0<D) (hx : 1<x) (hy : x<y)
    (bound : ∀ n k : ℕ, (n.choose k:ℝ)*v k ≤ D*x^n) :
    ∃ C>0, ∀ k : ℕ, v k ≤ C*(y-1)^k := by
  let z := 1/y
  have yp : 0<y := by linarith
  have hp : 0<z := by dsimp [z]; positivity
  have ht : z<1 := (div_lt_one yp).mpr (hx.trans hy)
  have u : 0<x*z := mul_pos (by linarith) hp
  have t : x*z<1 := by dsimp [z]; rw [mul_one_div]; exact (div_lt_one yp).mpr hy
  let C := D*(1-z)/(1-x*z)
  have hC : 0<C := div_pos (mul_pos hD (sub_pos.mpr ht)) (sub_pos.mpr t)
  refine ⟨C,hC,fun k => ?_⟩
  have P (n : ℕ) : ((n+k).choose k:ℝ)*z^n*(v k*z^k) ≤ D*(x*z)^n := by
    have h := mul_le_mul_of_nonneg_right (bound (n+k) k) (pow_nonneg hp.le (n+k))
    have hk : (x*z)^k≤1 := pow_le_one₀ u.le t.le
    calc
      _ = ((n+k).choose k:ℝ)*v k*z^(n+k) := by rw [pow_add]; ring
      _ ≤ D*x^(n+k)*z^(n+k) := h
      _ = (D*(x*z)^n)*(x*z)^k := by rw [pow_add,pow_add,mul_pow,mul_pow]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hk
  have l := (hasSum_choose_mul_geometric_of_norm_lt_one k (by simpa [Real.norm_eq_abs,abs_of_pos hp] using ht : ‖z‖<1)).mul_right (v k*z^k)
  have r := (hasSum_geometric_of_lt_one u.le t).mul_left D
  have s := l.summable.tsum_le_tsum P r.summable
  rw [l.tsum_eq,r.tsum_eq] at s
  have zz : 0<1-z := sub_pos.mpr ht
  have den : 0<1-x*z := sub_pos.mpr t
  have h : v k*z^k ≤ (D/(1-x*z))*(1-z)^(k+1) := by
    apply (div_le_iff₀ (pow_pos zz _)).mp
    simpa only [div_eq_mul_inv,one_mul,mul_comm ((1-z)^(k+1))⁻¹] using s
  apply (mul_le_mul_iff_of_pos_right (pow_pos hp k)).mp
  calc
    _ ≤ _ := h
    _ = C*(y-1)^k*z^k := by
      rw [mul_assoc C,←mul_pow,pow_succ (1-z),show (y-1)*z=1-z by dsimp [z]; field_simp]
      dsimp [C]; ring

noncomputable def singular (μ : Measure ℝ) (k : ℕ) := (iidColumns μ k).real (TieRates.singular k)

/-- Converse power-rate inequality. Any tie bound with base x²/4
forces a singularity bound with every base (y−1)² for y>x. -/
theorem transfer (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ≠Measure.dirac 0)
    {D x y : ℝ} (hD : 0<D) (hx : 1<x) (hy : x<y)
    (h : ∀ n : ℕ, ties μ n ≤ D*(x^2/4)^n) :
    ∃ C>0, ∀ k : ℕ, singular μ k ≤ C*((y-1)^2)^k := by
  obtain ⟨B,hB,each⟩ := SharpTieLower.individual μ sym nz
  have xp : 0<x := by linarith
  let K := B*D*(x^2/4)
  have positive : 0<K := by dsimp [K]; positivity
  have step (n k : ℕ) : (n.choose k:ℝ)*sqrt (singular μ k) ≤ sqrt K*x^n := by
    have e := each n 0 k
    simp only [Nat.add_zero] at e
    have p : (n.choose k:ℝ)^2*singular μ k ≤ B*(4^n*ties μ (n+1)) := by simpa [ties,singular] using e
    have t := p.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h (n+1)) (by positivity)) hB.le)
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,sq_sqrt (show 0≤singular μ k from measureReal_nonneg),sq_sqrt positive.le]
    apply t.trans_eq
    rw [pow_succ (x^2/4) n,div_pow, pow_right_comm x n 2]
    dsimp [K]; field_simp; ring
  obtain ⟨C,hC,H⟩ := invert_binomial _ (sqrt_pos.mpr positive) hx hy step
  refine ⟨C^2,by positivity,fun k => ?_⟩
  have b := pow_le_pow_left₀ (sqrt_nonneg (singular μ k)) (H k) 2
  rwa [sq_sqrt (show 0≤singular μ k from measureReal_nonneg),mul_pow,pow_right_comm (y-1) k 2] at b

end GameUniqueness.SharpTieConverse
