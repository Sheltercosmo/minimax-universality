import MatrixGames.RectangularGaussianLikelihood

/-! Local projection estimates on a varying iid law determine the actual
support and value once remote approximately feasible directions are rare. -/
namespace GameUniqueness.TriangularTransfer
open MeasureTheory ProbabilityTheory Real Filter Set ActualSupport ActualDeletion
  PoissonBridge JointGameLimit ValueFromShape FeasibleShape ScoreInversion
open scoped Topology ENNReal NNReal

/-- A coupling with a fixed limit law, with no rate of convergence. -/
structure Model (μ : Measure ℝ) (ν : ℕ → Measure ℝ) (σ : ℝ) where
  symmetric : MeasurePreserving (fun x : ℝ => -x) μ μ
  second : Integrable (fun x : ℝ => x^2) μ
  positive : 0 < σ
  variance : ∫ x : ℝ, x^2 ∂μ = σ^2
  symmetricRows : ∀ n, MeasurePreserving (fun x : ℝ => -x) (ν n) (ν n)
  coupling : ℕ → Measure (ℝ×ℝ)
  probability : ∀ n, IsProbabilityMeasure (coupling n)
  fst : ∀ n, MeasurePreserving Prod.fst (coupling n) (ν n)
  snd : ∀ n, MeasurePreserving Prod.snd (coupling n) μ
  difference : ∀ n, MemLp (fun w : ℝ×ℝ => w.1 - w.2) 2 (coupling n)
  cost : Tendsto (fun n => ∫ w : ℝ×ℝ, (w.1-w.2)^2 ∂coupling n) atTop (𝓝 0)

def Rare (ν : ℕ → Measure ℝ) : Prop := ∀ η>0, ∃ b>0,
  Tendsto (fun n : ℕ => (law (ν n) (n+1) (n+1)).real (bad n η b)) atTop (𝓝 0)

def CompactPass (ν : ℕ → Measure ℝ) (σ : ℝ) : Prop := ∀ R ε : ℝ, 0<ε → ∃ η>0,
  ∀ᶠ n : ℕ in atTop, ∀ w : Fin (n+1) → ℝ, IsStrategy w → Close w η →
    ∀ y ∈ Icc (-R) R, |centeredPass (ν n) w y - slope ⟨σ^2,sq_nonneg _⟩*y| < ε

private theorem bounded_value {N : ℕ} (hn : 0<N) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (z : Flat N N)
    (a R err B η : ℝ) (hR : 0<R) (big : 2*B+err < a*R)
    (score : ‖scoreMap μ N z‖ ≤ B)
    (negative : ∀ w : Fin N → ℝ, IsStrategy w → Close w η →
      |centeredPass μ w (-R) - a*(-R)| < err)
    (winP : 0<scaledValue z → Close (Selector.p (readBoard z)) η)
    (winQ : scaledValue z<0 → Close (Selector.q (readBoard z)) η) :
    |scaledValue z| ≤ R := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  have up (w : Fin N → ℝ) : 0≤centeredPass μ w R :=
    (ModerateShape.centered_signs μ sym hn w R hR).1.trans (pass_mono μ w hR.le)
  have d := abs_sub ((scoreMap μ N z).1) ((scoreMap μ N z).2)
  have sub : |diffScore μ z|≤2*B := by
    change |(scoreMap μ N z).1 - (scoreMap μ N z).2| ≤ 2*B
    have dl := norm_fst_le (scoreMap μ N z)
    have dr := norm_snd_le (scoreMap μ N z)
    rw [Real.norm_eq_abs] at dl dr
    linarith only [d,dl,dr,score]
  rw [diff_eq_threshold μ hn] at sub
  have opt := Selector.optimal (readBoard z)
  by_contra! fail
  rcases lt_abs.mp fail with high|low
  · have down := (abs_lt.mp (negative _ opt.1.1 (winP (hR.trans high)))).2
    have mono := threshold_mono μ z high.le
    rw [threshold_eq μ sym] at mono
    linarith only [big,up (Selector.q (readBoard z)),down,mono,(abs_le.mp sub).2]
  · have down := (abs_lt.mp (negative _ opt.2.1 (winQ (by linarith)))).2
    have mono := threshold_mono μ z (show scaledValue z≤ -R by linarith)
    rw [threshold_eq μ sym z (-R),neg_neg] at mono
    linarith only [big,up (Selector.p (readBoard z)),down,mono,(abs_le.mp sub).1]

theorem approximate_in_probability (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    [∀ n, NoAtoms (ν n)] (sym : ∀ n, MeasurePreserving (fun x : ℝ => -x) (ν n) (ν n))
    (σ : ℝ) (hσ : 0<σ) (geom : Rare ν) (localPass : CompactPass ν σ)
    (ε δ : ℝ) (he : 0<ε) (hd : 0<δ) :
    ∀ᶠ n : ℕ in atTop, let N := n+1
      (law (ν n) N N).real {z | ε < dist (decode (scoreMap (ν n) N z)) (pairStat N σ z)} ≤ δ := by
  classical
  let c := (2+π)*sqrt 2
  have hc : 0<c := by dsimp [c]; positivity
  let err := ε/c
  have herr : 0<err := div_pos he hc
  let a := slope ⟨σ^2,sq_nonneg _⟩
  have hnz : (⟨σ^2,sq_nonneg _⟩ : ℝ≥0) ≠ 0 := by
    intro hh
    exact (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal hh)
  have ha : 0<a := div_pos (gaussianPDFReal_pos _ _ _ hnz) (sqrt_pos.mpr pi_pos)
  obtain ⟨B,tight⟩ := RectangularGaussian.eventual_tight _ _ (triangular_fixed_clt ν sym)
    (δ/3) (by positivity)
  let R := (2*|B|+err+1)/a
  have hR : 0<R := div_pos (by positivity) ha
  have big : 2*B+err < a*R := by
    dsimp only [R]; rw [mul_div_cancel₀ _ ha.ne']; linarith [le_abs_self B]
  obtain ⟨η,hη,good⟩ := localPass R err herr
  obtain ⟨b,hb,rare⟩ := geom η hη
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have grow' : Tendsto (fun n : ℕ => sqrt (n+1:ℕ)) atTop atTop := by
    simpa only [sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0 < 1/(2:ℝ))).comp grow
  filter_upwards [tight,good,rare.eventually_lt_const (show 0<δ/3 by positivity),
    (grow'.const_mul_atTop hb).eventually_ge_atTop R] with n t ok small floor
  let N := n+1
  let P := law (ν n) N N
  haveI : IsProbabilityMeasure P := by dsimp [P,law]; infer_instance
  let S := bad n η b
  let T := {z : Flat N N | B<‖scoreMap (ν n) N z‖}
  have sn : (sqrt N)^2=(N:ℝ) := sq_sqrt (Nat.cast_nonneg _)
  have cap (r : ℝ) (w : Fin N → ℝ) (hw : IsStrategy w) (bound : (N:ℝ)*r≤R) :
      r≤b*Residual.length₂ w := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<N by positivity)
    have h1 := mul_le_mul_of_nonneg_left (norm_floor w hw) (mul_nonneg hb.le (sqrt_nonneg N))
    calc
      (N:ℝ)*r ≤ R := bound
      _ ≤ b*sqrt N := floor
      _ ≤ (b*sqrt N)*(sqrt N*Residual.length₂ w) := by simpa only [mul_one] using h1
      _ = _ := by linear_combination b*Residual.length₂ w*sn
  have cover : {z | ε < dist (decode (scoreMap (ν n) N z)) (pairStat N σ z)} ⊆
      (S ∪ reflected ⁻¹' S) ∪ T := by
    intro z h
    by_contra out
    have col : z ∉ S := fun h => out (Or.inl (Or.inl h))
    have row : reflected z ∉ S := fun h => out (Or.inl (Or.inr h))
    have sc : ‖scoreMap (ν n) N z‖≤B := le_of_not_gt fun h => out (Or.inr h)
    have opt := Selector.optimal (readBoard z)
    have pp := reflected_row opt.1
    have cq (h : scaledValue z≤R) := recover hη col opt.2 (cap _ _ opt.2.1 h)
    have cp (h : -(scaledValue z)≤R) := recover hη row pp
      (cap (-Selector.v (readBoard z)) _ pp.1 (by simpa only [scaledValue,mul_neg] using h))
    have sm := bounded_value (Nat.succ_pos n) (ν n) (sym n) z a R err B η hR big sc
      (fun w hw h => ok w hw h (-R) ⟨le_rfl,by linarith⟩)
      (fun y => cp (by linarith)) (fun y => cq (by linarith))
    have q := ok _ opt.2.1 (cq ((le_abs_self _).trans sm)) (scaledValue z) (abs_le.mp sm)
    have p := ok _ opt.1.1 (cp ((neg_le_abs _).trans sm)) (-(scaledValue z)) (abs_le.mp (by rwa [abs_neg]))
    have bound := JointGameLimit.approximate (sym n) (Nat.succ_pos n) z σ hσ err ⟨q.le,p.le⟩
    change ε < _ at h
    exact not_lt_of_ge (bound.trans_eq (show c*err=ε by dsimp [err]; field_simp)) h
  have refL : P.real (reflected ⁻¹' S) ≤ P.real S :=
    ENNReal.toReal_mono (measure_ne_top _ _) ((reflected_pres (ν n) N (sym n)).measure_preimage_le S)
  have eqT : P.real T = (boardScoreLaw (ν n) N).toMeasure.real {x | B<‖x‖} := by
    change _ = ((P.map (scoreMap (ν n) N)) _).toReal
    rw [Measure.map_apply (scoreMap_meas ..) (measurableSet_lt measurable_const measurable_norm)]
    rfl
  apply ((measureReal_mono (μ := P) cover).trans ((measureReal_union_le _ _).trans
    (add_le_add_right (measureReal_union_le _ _) _))).trans
  change P.real S < δ/3 at small
  rw [eqT]
  linarith only [small,refL,t]

theorem joint (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    [∀ n, NoAtoms (ν n)] (sym : ∀ n, MeasurePreserving (fun x : ℝ => -x) (ν n) (ν n))
    (σ : ℝ) (hσ : 0<σ) (geom : Rare ν) (localPass : CompactPass ν σ) :
    Tendsto (fun n : ℕ => pairLaw (ν n) (n+1) σ) atTop (𝓝 target) := by
  let Q : ProbabilityMeasure (ℝ×ℝ) := ⟨gaussianPair (1/4),inferInstance⟩
  let L := fun n : ℕ => (boardScoreLaw (ν n) (n+1)).map continuous_decode.measurable.aemeasurable
  have base := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (fun n : ℕ => boardScoreLaw (ν n) (n+1)) Q
    (triangular_fixed_clt ν sym) continuous_decode
  have eqn : Q.map continuous_decode.measurable.aemeasurable = target := by
    apply Subtype.ext
    exact decode_gaussian
  rw [eqn] at base
  let e := homeomorph_probabilityMeasure_levyProkhorov (Ω := ℝ×ℝ)
  apply e.symm.continuous.continuousAt.tendsto.comp ((e.continuous.continuousAt.tendsto.comp base).congr_dist ?_)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [approximate_in_probability ν sym σ hσ geom localPass (ε/2) (ε/2) (half_pos he) (half_pos he)] with n h
  let N := n+1
  let P := law (ν n) N N
  haveI : IsProbabilityMeasure P := by dsimp [P,law]; infer_instance
  have pm : MeasurePreserving (scoreMap (ν n) N) P (boardScoreLaw (ν n) N).toMeasure := ⟨scoreMap_meas _ _,rfl⟩
  have m : MeasurePreserving decode (boardScoreLaw (ν n) N).toMeasure (L n).toMeasure := ⟨continuous_decode.measurable,rfl⟩
  have q : MeasurePreserving (pairStat N σ) P (pairLaw (ν n) N σ).toMeasure := ⟨pairStat_measurable ..,rfl⟩
  have bd := levy_coupling P (m.comp pm) q (ε/2) (ε/2) (half_pos he).le (half_pos he).le h
  rw [max_self] at bd
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact bd.trans_lt (half_lt_self he)

end GameUniqueness.TriangularTransfer
