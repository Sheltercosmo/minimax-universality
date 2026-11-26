import MatrixGames.LatticeShellNet

/-! Tensorization of a fixed-radius interval probability by binning the
absolute row deviations. The counting cost is exponential in the number of
rows with a dimension-independent base. -/
namespace GameUniqueness.LatticeRowTensor
open Filter Set Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal

theorem tensor (ν : Measure ℝ) [IsProbabilityMeasure ν] (s : ℕ) {r L θ : ℝ}
    (hr : 0<r) (hL : 0<L) (hθ : 0≤θ)
    (hit : ∀ z : ℝ, ν.real {x | |x-z|≤r}≤θ) (y : ℝ) :
    (Measure.pi fun _ : Fin s => ν).real {z | ∑ i, |z i-y| ≤ s*L*r} ≤ (exp 1*(1+L)*(2*θ))^s := by
  classical
  let P := Measure.pi fun _ : Fin s => ν
  let B := ⌊s*L⌋₊
  let T := univ.filter fun p : Fin s → Fin (B+1) => (∑ i, ((p i).val:ℝ)) ≤ s*L
  let ball := fun a : ℝ => {x : ℝ | |x-a|≤r}
  let window := fun j : Fin (B+1) => ball (y+j.val*r) ∪ ball (y-j.val*r)
  let E := fun p : Fin s → Fin (B+1) => Set.univ.pi fun i => window (p i)
  have cost (j) : ν.real (window j)≤2*θ := by
    apply (measureReal_union_le _ _).trans
    have h := add_le_add (hit (y+j.val*r)) (hit (y-j.val*r))
    simpa only [two_mul] using h
  have bound (p) : P.real (E p)≤(2*θ)^s := by
    change ((Measure.pi fun _ : Fin s => ν) (Set.univ.pi fun i => window (p i))).toReal ≤ _
    rw [Measure.pi_pi,ENNReal.toReal_prod]
    calc ∏ i, (ν (window (p i))).toReal ≤ ∏ _ : Fin s, 2*θ :=
          prod_le_prod (fun _ _ => ENNReal.toReal_nonneg) (fun i _ => cost (p i))
         _ = _ := by simp
  have cover : {z : Fin s → ℝ | ∑ i, |z i-y| ≤ s*L*r} ⊆ ⋃ p ∈ T, E p := by
    intro z hz
    let m := fun i => ⌊|z i-y|/r⌋₊
    have abs_sum : ∑ i, |z i-y| ≤ s*L*r := hz
    have sz (i : Fin s) : m i ≤ B := by
      apply Nat.floor_le_floor
      apply (div_le_iff₀ hr).mpr
      exact (single_le_sum (f:=fun i => |z i-y|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans abs_sum
    let p := fun i => (⟨m i,Nat.lt_succ_of_le (sz i)⟩ : Fin (B+1))
    have low (i) : ((m i):ℝ)≤|z i-y|/r := Nat.floor_le (div_nonneg (abs_nonneg _) hr.le)
    have sm : (∑ i, ((p i).val:ℝ))≤s*L := by
      apply (sum_le_sum (fun i _ => low i)).trans
      rw [←sum_div]
      exact (div_le_iff₀ hr).mpr abs_sum
    refine mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨mem_filter.mpr ⟨mem_univ _,sm⟩,?_⟩⟩
    intro i _
    have lo := (le_div_iff₀ hr).mp (low i)
    have hi := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (|z i-y|/r))
    change |z i-y| < ((m i:ℝ)+1)*r at hi
    rcases le_total y (z i) with plus|minus
    · rw [abs_of_nonneg (sub_nonneg.mpr plus)] at hi lo
      exact Or.inl (show |z i-(y+(m i:ℝ)*r)|≤r from abs_le.mpr ⟨by linarith,by linarith⟩)
    · rw [abs_of_nonpos (sub_nonpos.mpr minus)] at hi lo
      exact Or.inr (show |z i-(y-(m i:ℝ)*r)|≤r from abs_le.mpr ⟨by linarith,by linarith⟩)
  have card := LatticeShellNet.code_count T hL (fun p hp => (mem_filter.mp hp).2)
  have h := ((measureReal_mono (μ:=P) cover).trans (measureReal_biUnion_finset_le _ _)).trans
    (sum_le_sum (fun p _ => bound p))
  rw [sum_const,nsmul_eq_mul] at h
  apply h.trans
  rw [mul_pow (exp 1*(1+L)) (2*θ)]
  exact mul_le_mul_of_nonneg_right card (pow_nonneg (by positivity : 0≤2*θ) _)

end GameUniqueness.LatticeRowTensor
