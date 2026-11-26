import MatrixGames.JointLimitFromStrategyShape

/-! Changes of reference side within a square-root neighborhood of a square. -/
namespace GameUniqueness.CriticalScaling
open Real Filter MeasureTheory ProbabilityTheory Set PoissonBridge
open scoped Topology

noncomputable def affine (s t u : ℝ) (x : ℝ×ℝ) : ℝ×ℝ := (s*x.1+t,u*x.2)
theorem continuous_affine (s t u : ℝ) : Continuous (affine s t u) := by unfold affine; fun_prop

theorem affine_laws (P : ℕ → ProbabilityMeasure (ℝ×ℝ)) (Q : ProbabilityMeasure (ℝ×ℝ))
    (weak : Tendsto P atTop (𝓝 Q))
    (tight : ∀ η>0, ∃ B : ℝ, ∀ᶠ i : ℕ in atTop, (P i : Measure (ℝ×ℝ)).real {x | B<‖x‖}≤η)
    (S T U : ℕ → ℝ) (s t u : ℝ) (hs : Tendsto S atTop (𝓝 s)) (ht : Tendsto T atTop (𝓝 t))
    (hu : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun i => (P i).map (continuous_affine (S i) (T i) (U i)).measurable.aemeasurable)
      atTop (𝓝 (Q.map (continuous_affine s t u).measurable.aemeasurable)) := by
  let A := fun i => (P i).map (continuous_affine s t u).measurable.aemeasurable
  let B := fun i => (P i).map (continuous_affine (S i) (T i) (U i)).measurable.aemeasurable
  have orig := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P Q weak (continuous_affine s t u)
  let e := homeomorph_probabilityMeasure_levyProkhorov (Ω:=ℝ×ℝ)
  apply e.symm.continuous.continuousAt.tendsto.comp ((e.continuous.continuousAt.tendsto.comp orig).congr_dist ?_)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := tight (ε/2) (half_pos hε)
  let R := max K 0
  have Hs := ((hs.sub_const s).abs.mul_const R).add (ht.sub_const t).abs
  have Hu := (hu.sub_const u).abs.mul_const R
  simp only [sub_self,abs_zero,zero_mul,add_zero] at Hs Hu
  filter_upwards [hK,Hs.eventually_lt_const (half_pos hε),Hu.eventually_lt_const (half_pos hε)] with i small SX UX
  have p : MeasurePreserving (affine s t u) (P i : Measure (ℝ×ℝ)) (A i : Measure (ℝ×ℝ)) :=
    ⟨(continuous_affine ..).measurable,rfl⟩
  have q : MeasurePreserving (affine (S i) (T i) (U i)) (P i : Measure (ℝ×ℝ)) (B i : Measure (ℝ×ℝ)) :=
    ⟨(continuous_affine ..).measurable,rfl⟩
  have small' : (P i : Measure (ℝ×ℝ)).real {x | ε/2 < dist (affine s t u x) (affine (S i) (T i) (U i) x)} ≤ ε/2 := by
    apply (measureReal_mono ?_).trans small
    intro x hit
    by_contra bound
    have hb : ‖x‖≤K := le_of_not_gt bound
    have a : |x.1|≤R := (le_max_left |x.1| |x.2|).trans (hb.trans (le_max_left K 0))
    have b : |x.2|≤R := (le_max_right |x.1| |x.2|).trans (hb.trans (le_max_left K 0))
    apply (not_lt_of_ge (a:=ε/2) ?_) hit
    rw [dist_comm]
    change max |S i*x.1+T i-(s*x.1+t)| |U i*x.2-u*x.2| ≤ ε/2
    rw [show S i*x.1+T i-(s*x.1+t)=(S i-s)*x.1+(T i-t) by ring,←sub_mul]
    apply max_le
    · apply (abs_add_le ..).trans
      rw [abs_mul]
      exact (add_le_add_right (mul_le_mul_of_nonneg_left a (abs_nonneg _)) _).trans SX.le
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left b (abs_nonneg _)).trans UX.le
  have bd := levy_coupling (P i : Measure (ℝ×ℝ)) p q (ε/2) (ε/2) (half_pos hε).le (half_pos hε).le small'
  rw [max_self] at bd
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact bd.trans_lt (half_lt_self hε)

structure Dimensions (M R C : ℕ → ℕ) (a b : ℝ) : Prop where
  grow : Tendsto (fun i => min (R i) (C i)) atTop atTop
  ratio : Tendsto (fun i => sqrt (min (R i) (C i):ℕ)/sqrt (M i)) atTop (𝓝 1)
  inverse : Tendsto (fun i => (M i:ℝ)/(min (R i) (C i):ℕ)) atTop (𝓝 1)
  center : Tendsto (fun i => ((min (R i) (C i):ℕ)-(M i:ℝ))/sqrt (M i)) atTop (𝓝 (min a b))
  rows : Tendsto (fun i => ((R i-min (R i) (C i):ℕ):ℝ)/sqrt (min (R i) (C i):ℕ)) atTop (𝓝 (a-min a b))
  cols : Tendsto (fun i => ((C i-min (R i) (C i):ℕ):ℝ)/sqrt (min (R i) (C i):ℕ)) atTop (𝓝 (b-min a b))

theorem dimensions (M R C : ℕ → ℕ) (a b : ℝ) (grow : Tendsto M atTop atTop)
    (pos : ∀ i,0<M i) (pr : ∀ i,0<R i) (pc : ∀ i,0<C i)
    (r : Tendsto (fun i => ((R i:ℝ)-(M i:ℝ))/sqrt (M i)) atTop (𝓝 a))
    (c : Tendsto (fun i => ((C i:ℝ)-(M i:ℝ))/sqrt (M i)) atTop (𝓝 b)) :
    Dimensions M R C a b := by
  let N := fun i => min (R i) (C i)
  have npos (i) : 0<(N i:ℝ) := by exact_mod_cast lt_min (pr i) (pc i)
  have mpos (i) : 0<(M i:ℝ) := by exact_mod_cast pos i
  let Z := fun i => ((N i:ℝ)-(M i:ℝ))/sqrt (M i)
  have center : Tendsto Z atTop (𝓝 (min a b)) := by
    apply (r.min c).congr'
    apply Filter.Eventually.of_forall
    intro i
    dsimp only [Z,N]
    rw [Nat.cast_min]
    rcases le_total (R i) (C i) with l|l
    · have j : (R i:ℝ)≤C i := by exact_mod_cast l
      rw [min_eq_left j,min_eq_left (div_le_div_of_nonneg_right (sub_le_sub_right j _) (sqrt_nonneg _))]
    · have j : (C i:ℝ)≤R i := by exact_mod_cast l
      rw [min_eq_right j,min_eq_right (div_le_div_of_nonneg_right (sub_le_sub_right j _) (sqrt_nonneg _))]
  have roots : Tendsto (fun i => sqrt (M i)) atTop atTop :=
    by simpa [Real.sqrt_eq_rpow,Function.comp_def] using
        (tendsto_rpow_atTop (by norm_num : 0<1/(2:ℝ))).comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow)
  have ratio : Tendsto (fun i => (N i:ℝ)/(M i:ℝ)) atTop (𝓝 1) := by
    have h := (center.div_atTop roots).const_add 1
    rw [add_zero] at h
    apply h.congr' (.of_forall fun i => ?_)
    dsimp only [Z]
    rw [div_div,←sq,sq_sqrt (mpos i).le]
    field_simp [(mpos i).ne'] <;> ring
  have sratio : Tendsto (fun i => sqrt (N i)/sqrt (M i)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,Real.sqrt_div (npos _).le,Real.sqrt_one] using Real.continuous_sqrt.continuousAt.tendsto.comp ratio
  have growth : Tendsto N atTop atTop := tendsto_atTop.mpr fun k => by
    filter_upwards [ratio.eventually_const_lt (by norm_num : (1:ℝ)/2<1),grow.eventually_ge_atTop (2*k)] with i h H
    have v := (lt_div_iff₀ (mpos i)).mp h
    have w : 2*(k:ℝ)≤M i := by exact_mod_cast H
    exact_mod_cast (show (k:ℝ)≤N i by linarith only [v,w])
  have inv : Tendsto (fun i => (M i:ℝ)/(N i:ℝ)) atTop (𝓝 1) := by
    simpa using ratio.inv₀ one_ne_zero
  have side (K : ℕ → ℕ) (g : ℝ) (big : ∀ i,N i≤K i)
      (side_lim : Tendsto (fun i => ((K i:ℝ)-(M i:ℝ))/sqrt (M i)) atTop (𝓝 g)) :
      Tendsto (fun i => ((K i-N i:ℕ):ℝ)/sqrt (N i)) atTop (𝓝 (g-min a b)) := by
    have h := (side_lim.sub center).div sratio one_ne_zero
    rw [div_one] at h
    apply h.congr' (.of_forall fun i => ?_)
    dsimp only [Z]
    rw [Nat.cast_sub (big i)]
    field_simp [(sqrt_pos.mpr (mpos i)).ne',(sqrt_pos.mpr (npos i)).ne'] <;> ring
  exact ⟨growth,sratio,inv,center,side R a (fun _ => min_le_left ..) r,
    side C b (fun _ => min_le_right ..) c⟩

end GameUniqueness.CriticalScaling
