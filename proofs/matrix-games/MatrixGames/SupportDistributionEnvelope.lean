import MatrixGames.FixedBoardScoreCLT
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Shape-free bounds on the fluctuations of the genuine optimal support. -/
namespace GameUniqueness.PoissonBridge
open Filter Set MeasureTheory ProbabilityTheory ActualSupport Selector ActualDeletion
open scoped Topology NNReal

noncomputable def centeredSupport {n : ℕ} (z : Flat n n) : ℝ :=
  ((K (readBoard z):ℝ)-(n:ℝ)/2)/Real.sqrt n

theorem support_bracket (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (n : ℕ) (hn : 0<n) (z : Flat n n) :
    let X := stateScores n (boardState μ z)
    min X.1 X.2 ≤ centeredSupport z ∧ centeredSupport z ≤ max X.1 X.2 := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let φ := fun f : ℝ => ((K (readBoard z):ℝ)+(n:ℝ)*f-n)/Real.sqrt n
  have mono : Monotone φ := fun x y h => div_le_div_of_nonneg_right
    (sub_le_sub_right (add_le_add_left (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) _) _) (Real.sqrt_nonneg _)
  have eq : φ (1/2) = centeredSupport z := by dsimp [φ,centeredSupport]; ring
  rw [←eq]
  change min (φ _) (φ _) ≤ φ _ ∧ φ _ ≤ max (φ _) (φ _)
  rcases MedianSupport.scores_bracket μ sym (readBoard z) with ⟨hf,hg⟩|⟨hg,hf⟩
  · exact ⟨(min_le_left ..).trans (mono hf),(mono hg).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (mono hg),(mono hf).trans (le_max_left ..)⟩

private theorem square_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (S : Set ℝ) (hm : MeasurableSet S)
    (hbd : gaussianReal 0 (1/4) (frontier S)=0) :
    Tendsto (fun n : ℕ => (law μ (n+1) (n+1)).real
      {z | stateScores (n+1) (boardState μ z) ∈ S ×ˢ S}) atTop (𝓝 (((gaussianReal 0 (1/4)).real S)^2)) := by
  have bd : gaussianPair (1/4) (frontier (S ×ˢ S))=0 := by
    rw [frontier_prod_eq,gaussianPair]
    apply measure_union_null
    · rw [Measure.prod_prod,hbd,mul_zero]
    · rw [Measure.prod_prod,hbd,zero_mul]
  have lim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (iid_fixed_score_clt μ sym) bd
  have L := (ENNReal.tendsto_toReal (measure_ne_top (gaussianPair (1/4)) (S ×ˢ S))).comp lim
  have eq : (gaussianPair (1/4)).real (S ×ˢ S) = ((gaussianReal 0 (1/4)).real S)^2 := by
    rw [gaussianPair,measureReal_prod_prod,pow_two]
  rw [←eq]
  apply L.congr' (.of_forall fun n => ?_)
  change (((law μ (n+1) (n+1)).map _ ) (S ×ˢ S)).toReal = _
  have hm' : Measurable (fun z : Flat (n+1) (n+1) => stateScores (n+1) (boardState μ z)) :=
    (measurable_stateScores _).comp (measurable_boardState μ _)
  rw [Measure.map_apply hm' (hm.prod hm)]
  rfl

/-- Without knowing the optimal strategy's shape, the complete joint score
limit bounds every subsequential support CDF between the CDFs of the
maximum and minimum of two independent N(0,1/4) variables. -/
theorem iid_support_cdf_envelope (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (x ε : ℝ) (he : 0<ε) :
    let p := (gaussianReal 0 (1/4)).real (Iic x)
    ∀ᶠ n : ℕ in atTop,
      let F := (law μ (n+1) (n+1)).real {z | centeredSupport z ≤ x}
      p^2-ε ≤ F ∧ F ≤ 1-(1-p)^2+ε := by
  let γ := gaussianReal 0 (1/4)
  let p := γ.real (Iic x)
  have hpt : γ {x}=0 := gaussianReal_absolutelyContinuous 0 (by norm_num : (1/4:ℝ≥0)≠0) (measure_singleton x)
  have low := square_probability μ sym (Iic x) measurableSet_Iic (by rwa [frontier_Iic])
  have up := square_probability μ sym (Ioi x) measurableSet_Ioi (by rwa [frontier_Ioi])
  have pc : γ.real (Ioi x) = 1-p := by rw [←compl_Iic,measureReal_compl measurableSet_Iic,measureReal_univ_eq_one]
  change Tendsto _ _ (𝓝 (γ.real (Ioi x)^2)) at up
  rw [pc] at up
  filter_upwards [low.eventually_const_lt (show p^2-ε<p^2 by linarith),
    up.eventually_const_lt (show (1-p)^2-ε<(1-p)^2 by linarith)] with n hn hu
  let P := law μ (n+1) (n+1)
  let Z := fun z : Flat (n+1) (n+1) => stateScores (n+1) (boardState μ z)
  let E := {z : Flat (n+1) (n+1) | centeredSupport z≤x}
  have mE : MeasurableSet E := by
    have hm : Measurable (readBoard (R := Fin (n+1)) (C := Fin (n+1))) := by unfold readBoard; fun_prop
    exact measurableSet_le (((Measurable.of_discrete : Measurable (fun n : ℕ => (n:ℝ))).comp
      (measurable_K.comp hm)).sub_const _ |>.div_const _) measurable_const
  have sl : {z | Z z ∈ Iic x ×ˢ Iic x} ⊆ E := by
    intro z hz
    exact (support_bracket μ sym _ (Nat.succ_pos n) z).2.trans (max_le hz.1 hz.2)
  have sh : {z | Z z ∈ Ioi x ×ˢ Ioi x} ⊆ Eᶜ := by
    intro z hz
    exact not_le.mpr ((lt_min hz.1 hz.2).trans_le (support_bracket μ sym _ (Nat.succ_pos n) z).1)
  change p^2-ε≤P.real E ∧ P.real E≤1-(1-p)^2+ε
  refine ⟨hn.le.trans (measureReal_mono sl),?_⟩
  have H := hu.le.trans (measureReal_mono (μ := P) sh)
  rw [measureReal_compl mE,measureReal_univ_eq_one] at H
  linarith

end GameUniqueness.PoissonBridge
