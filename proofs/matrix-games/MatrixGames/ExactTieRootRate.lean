import MatrixGames.InverseBinomialTieTransform
import MatrixGames.ExponentialRootRates

/-! Exact equality of upper exponential rates whenever the entry law has a
positive collision or zero-atom probability. In particular, the singularity
root sequence need not converge for the transfer. -/
namespace GameUniqueness.SharpTieRate
open MeasureTheory Real Filter RootRate FairTieBase SharpTieConverse
open scoped Topology

theorem limsup_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ≠Measure.dirac 0)
    (hb : 0<SharpTieLower.base μ) :
    limsup (root μ) atTop = TieRates.transformedBase (rate (singular μ)) := by
  classical
  let s := rate (singular μ)
  let q := rate (ties μ)
  let L := TieRates.transformedBase
  have hs : Probabilities (singular μ) := by
    haveI (k : ℕ) : IsProbabilityMeasure (iidColumns μ k) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
    exact ⟨fun _ => measureReal_nonneg,fun _ => measureReal_le_one⟩
  have ht : Probabilities (ties μ) := by
    haveI (k : ℕ) : IsProbabilityMeasure (iidColumns μ k) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
    constructor <;> intro n <;> unfold ties <;> split
    · exact measureReal_nonneg
    · exact le_rfl
    · exact measureReal_le_one
    · norm_num
  obtain ⟨s0,s1⟩ := bounds hs
  obtain ⟨q0,q1⟩ := bounds ht
  change 0≤s at s0
  change s≤1 at s1
  change 0≤q at q0
  change q≤1 at q1
  have qr : 1/4<q := by
    have r := (FairTieBase.liminf_lower μ sym nz hb).trans (liminf_le_limsup (upper_bounded ht) (lower_bounded ht))
    change (1+sqrt (SharpTieLower.base μ))^2/4 ≤ q at r
    nlinarith only [r,sqrt_pos.mpr hb,sq_nonneg (sqrt (SharpTieLower.base μ))]
  have hL (b : ℝ) : 0<L b := by dsimp [L,TieRates.transformedBase]; positivity
  change q=L s
  apply le_antisymm
  · apply le_of_not_gt
    intro H
    have ss : s<1 := lt_of_le_of_ne s1 (by
      intro eq
      have val : L s=1 := by rw [eq]; norm_num [L,TieRates.transformedBase]
      rw [val] at H
      exact (not_lt_of_ge q1) H)
    have continuity : Continuous L := by
      change Continuous (fun x : ℝ => (1+sqrt x)^2/4)
      fun_prop
    obtain ⟨δ,hδ,near⟩ := Metric.continuousAt_iff.mp (continuity.continuousAt (x:=s)) (q-L s) (sub_pos.mpr H)
    obtain ⟨b,lo,hi⟩ := exists_between (lt_min ss (lt_add_of_pos_right _ hδ))
    have b1 := hi.trans_le (min_le_left ..)
    have d : dist b s<δ := by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr lo)]; linarith only [hi.trans_le (min_le_right ..)]
    have l := near d
    rw [Real.dist_eq,abs_lt] at l
    have lt : L b<q := by linarith only [l.2]
    obtain ⟨C,hC,H⟩ := power_of_lt hs lo b1.le
    apply (not_le_of_gt lt)
    apply upper_of_power ht (show 0<4*C by positivity) (hL b).le
    intro n
    by_cases hn : 0<n
    · have z := SharpTieUpper.transfer μ sym hC.le (s0.trans lo.le) b1.le H hn hn
      have eq : (((1+sqrt b)/2)^n:ℝ)*((1+sqrt b)/2)^n=(L b)^n := by
        rw [←mul_pow]; congr 1; dsimp [L,TieRates.transformedBase]; ring
      rw [mul_assoc,eq] at z
      simpa [ties,hn,RectangularBand.iid,iidColumns] using z
    · have zero : n=0 := by omega
      subst n
      simpa [ties] using (show (0:ℝ)≤4*C by positivity)
  · apply le_of_not_gt
    intro H
    let w := 2*sqrt q
    have wp : 1<w := by
      have := sq_sqrt q0
      have := sqrt_nonneg q
      dsimp [w]; nlinarith
    have ws : w<1+sqrt s := by
      have z := sq_sqrt q0
      apply lt_of_not_ge
      intro opposite
      have z' := pow_le_pow_left₀ (show 0≤1+sqrt s by positivity) opposite 2
      change q < (1+sqrt s)^2/4 at H
      dsimp [w] at z'
      nlinarith
    obtain ⟨y,wy,ys⟩ := exists_between ws
    obtain ⟨x,wx,xy⟩ := exists_between wy
    have xlo := wp.trans wx
    have xhi : x<2 := (xy.trans ys).trans_le (by linarith only [sqrt_le_one.mpr s1])
    have qx : q<x^2/4 := by
      have v := mul_self_lt_mul_self (by dsimp [w]; positivity : 0≤w) wx
      dsimp [w] at v
      nlinarith only [v,sq_sqrt q0]
    obtain ⟨D,hD,bb⟩ := power_of_lt ht qx (by nlinarith [mul_self_lt_mul_self (by linarith : 0≤x) xhi])
    obtain ⟨B,hB,H⟩ := SharpTieConverse.transfer μ sym nz hD xlo xy bb
    have up : s≤(y-1)^2 := upper_of_power hs hB (sq_nonneg _) H
    have rr : y-1 < sqrt s := by linarith
    have z := mul_self_lt_mul_self (show 0≤y-1 by linarith only [wp,wy]) rr
    nlinarith only [sq_sqrt s0,up,z]

/-- A single atom suffices for the upper-root identity, even when the
remaining mass is continuous or spread over infinitely many atoms. -/
theorem of_atom (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ≠Measure.dirac 0)
    (a : ℝ) (ha : 0<μ.real {a}) :
    limsup (root μ) atTop = TieRates.transformedBase (rate (singular μ)) := by
  apply limsup_eq μ sym nz
  apply lt_of_lt_of_le _ (le_max_right _ _)
  have sub : ({a}:Set ℝ) ×ˢ ({a}:Set ℝ) ⊆ {w : ℝ×ℝ | w.1=w.2} := fun _ h => h.1.trans h.2.symm
  have low := measureReal_mono (μ:=μ.prod μ) sub
  rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul] at low
  exact (mul_pos ha ha).trans_le low

end GameUniqueness.SharpTieRate
