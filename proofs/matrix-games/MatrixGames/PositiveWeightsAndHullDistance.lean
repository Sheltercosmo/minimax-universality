import MatrixGames.SymmetricMatrixGameTheorem

/-! Positive-support empirical weights and the conditional law of the distance from the
origin to a random row projection of the column hull. -/
namespace GameUniqueness.PositiveCorollaries
open MeasureTheory ProbabilityTheory Filter Set Real ActualDeletion ActualSupport
open scoped BigOperators Topology NNReal ENNReal BoundedContinuousFunction

noncomputable def activeMean {N : ℕ} (w : Fin N → ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ i ∈ support w, f ((N:ℝ)*w i))/(support w).card

noncomputable def foldedMean (f : ℝ → ℝ) := ∫ z, f (sqrt (2*π)*|z|) ∂gaussianReal 0 1

private theorem active_comparison {N : ℕ} (hN : 0<N) (w : Fin N → ℝ) (hw : IsStrategy w)
    (δ : ℝ) (hδ : δ≤1/8) (cl : SimplexShape.close w δ)
    (frac : |((support w).card:ℝ)/N-1/2| ≤ δ)
    (f : ℝ →ᵇ ℝ) (fz : f 0=0) (fl : LipschitzWith 1 f) (fb : ‖f‖≤1) :
    |activeMean w f-foldedMean f| ≤ 8*δ := by
  classical
  let K := (support w).card
  let r := (K:ℝ)/N
  let g := fun z : ℝ => f (sqrt (2*π)*max z 0)
  let G := gaussianReal 0 1
  have gm : Measurable g := f.continuous.measurable.comp (show Measurable (fun z : ℝ => sqrt (2*π)*max z 0) by fun_prop)
  have gi : Integrable g G := (integrable_const ‖f‖).mono' gm.aestronglyMeasurable (.of_forall fun _ => f.norm_coe_le_norm _)
  have gp : (∫ z, g (-z) ∂G) = ∫ z,g z ∂G := by
    rw [←integral_map measurable_neg.aemeasurable gm.aestronglyMeasurable,GaussianBridge.gaussian_neg.map_eq]
  have gni : Integrable (fun z => g (-z)) G := (GaussianBridge.gaussian_neg.integrable_comp gm.aestronglyMeasurable).2 gi
  have gz (z : ℝ) : f (sqrt (2*π)*|z|) = g z+g (-z) := by
    by_cases h : 0≤z
    · simp [g,abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h),fz]
    · have h' := le_of_not_ge h
      simp [g,abs_of_nonpos h',max_eq_right h',max_eq_left (neg_nonneg.mpr h'),fz]
  have fold : foldedMean f=(∫ z,g z ∂G)+(∫ z,g z ∂G) := by
    unfold foldedMean
    simp_rw [gz]
    rw [integral_add gi gni,gp]
  have fold_bound : |foldedMean f| ≤ 1 := by
    unfold foldedMean
    rw [←Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const (1:ℝ))
      (ae_of_all _ fun z => (f.norm_coe_le_norm _).trans fb)).trans_eq (by simp)
  obtain ⟨P,idx,gauss,cost⟩ := cl
  let M := (P : Measure (Fin N×ℝ))
  let X := fun i : Fin N => f ((N:ℝ)*w i)
  have xm : Measurable X := Measurable.of_discrete
  have pm : MeasurePreserving Prod.fst M (M.map Prod.fst) := ⟨measurable_fst,rfl⟩
  have pg : MeasurePreserving Prod.snd M G := ⟨measurable_snd,gauss⟩
  have xi : Integrable (fun z : Fin N×ℝ => X z.1) M := (pm.integrable_comp xm.aestronglyMeasurable).2 Integrable.of_finite
  have zi : Integrable (fun z : Fin N×ℝ => g z.2) M := (pg.integrable_comp gm.aestronglyMeasurable).2 gi
  have ix : (∫ z : Fin N×ℝ, X z.1 ∂M)=(∑ i,X i)/N := by
    rw [←integral_map (f:=X) measurable_fst.aemeasurable xm.aestronglyMeasurable,integral_fintype _ Integrable.of_finite]
    simp only [M,idx,smul_eq_mul,←Finset.mul_sum,div_eq_inv_mul]
  have iz : (∫ z : Fin N×ℝ, g z.2 ∂M)=∫ z,g z ∂G := by
    rw [←integral_map (f:=g) measurable_snd.aemeasurable gm.aestronglyMeasurable,pg.map_eq]
  have ci : Integrable (fun z : Fin N×ℝ => |(N:ℝ)*w z.1-sqrt (2*π)*max z.2 0|) M := by
    have meas : Measurable (fun z : ℝ => sqrt (2*π)*max z 0) := by fun_prop
    have zi' : Integrable (fun z : ℝ => sqrt (2*π)*max z 0) G := by
      have hz := (GaussianBridge.gaussian_second.1)
      have lp : MemLp (id : ℝ→ℝ) 2 G := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 hz
      apply Integrable.const_mul
      apply (lp.integrable one_le_two).norm.mono' ((measurable_id.max measurable_const).aestronglyMeasurable)
      exact .of_forall fun z => by simp only [Real.norm_eq_abs,id_eq,abs_of_nonneg (le_max_right z 0)]; exact max_le (le_abs_self _) (abs_nonneg _)
    have xi' : Integrable (fun z : Fin N×ℝ => (N:ℝ)*w z.1) M :=
      (pm.integrable_comp (measurable_of_finite (fun i => (N:ℝ)*w i)).aestronglyMeasurable).2 Integrable.of_finite
    exact (xi'.sub ((pg.integrable_comp meas.aestronglyMeasurable).2 zi')).abs
  have compare : |(∑ i,X i)/N - ∫ z,g z ∂G| ≤ δ := by
    rw [←ix,←iz,←integral_sub xi zi]
    apply (norm_integral_le_integral_norm _).trans ((integral_mono (xi.sub zi).norm ci ?_).trans cost)
    intro z
    simpa [X,g,Real.dist_eq,Real.norm_eq_abs] using fl.dist_le_mul ((N:ℝ)*w z.1) (sqrt (2*π)*max z.2 0)
  have sumEq : (∑ i ∈ support w, X i)=∑ i,X i := by
    apply Finset.sum_subset (Finset.subset_univ _) 
    intro i _ hi
    have h : w i=0 := le_antisymm (le_of_not_gt (fun pos => hi (by simpa [support] using pos))) (hw.1 i)
    simp [X,h,fz]
  have hNr : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have df : |r-1/2| ≤ δ := frac
  have hr : 1/4≤r := by linarith [(abs_le.mp df).1]
  have hk : (K:ℝ)≠0 := by intro h; simp [r,h] at hr; norm_num at hr
  have ex : r * activeMean w f=(∑ i,X i)/N := by
    change (K:ℝ)/N*((∑ i ∈ support w,X i)/K)=_
    rw [sumEq]; field_simp; ring
  have cf : |r*activeMean w f - foldedMean f/2| ≤ δ := by
    rw [ex,fold]; convert compare using 2; ring
  have q := abs_add_le (r*activeMean w f-foldedMean f/2) ((1/2-r)*foldedMean f)
  have extra : |(1/2-r)*foldedMean f| ≤ δ := by
    rw [abs_mul,abs_sub_comm]
    simpa using mul_le_mul df fold_bound (abs_nonneg _) ((abs_nonneg _).trans df)
  have B : r*|activeMean w f-foldedMean f| ≤ 2*δ := by
    rw [←abs_of_pos (show 0<r by linarith),←abs_mul]
    convert q.trans ((add_le_add cf extra).trans_eq (by ring : δ+δ=2*δ)) using 2; ring
  linarith only [B,mul_le_mul_of_nonneg_right hr (abs_nonneg (activeMean w f-foldedMean f))]

/-- Uniform bounded Lipschitz convergence for the empirical law on the positive coordinates
of every exact optimizer, counting each active coordinate once. -/
theorem active_weights (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2) (ε : ℝ) (he : 0<ε) :
    ∃ C>0, ∃ c>0, ∀ᶠ n : ℕ in atTop, (law μ (n+1) (n+1)).real
      {z | ∃ w, (RowOptimalAt (readBoard z) (Selector.v (readBoard z)) w ∨
                 ColOptimalAt (readBoard z) (Selector.v (readBoard z)) w) ∧
            ∃ f : ℝ →ᵇ ℝ, f 0=0 ∧ LipschitzWith 1 f ∧ ‖f‖≤1 ∧ ε≤|activeMean w f-foldedMean f|} ≤
      C*exp (-c*(n+1)) := by
  let δ := min (ε/16) (1/8)
  have hd : 0<δ := lt_min (by positivity) (by norm_num)
  have H := IidTheory.of_iid μ sym h₂ σ hσ var
  obtain ⟨C,hC,c,hc,sh⟩ := H.simplex_weights δ hd
  obtain ⟨d,hd',D,hD,su⟩ := H.all_supports δ hd
  refine ⟨C+D,add_pos hC hD,min c d,lt_min hc hd',?_⟩
  filter_upwards [sh,su] with n bh bk
  let N := n+1
  let P := law μ N N
  apply (measureReal_mono (μ:=law μ (n+1) (n+1)) ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add bh bk).trans ?_))
  · rintro z ⟨w,hw,f,fz,fl,fb,fail⟩
    by_contra nh
    have nots := (not_or.mp nh).1
    have notk := (not_or.mp nh).2
    change ¬(∃ w, _ ∧ _) at nots
    have cl : SimplexShape.close w δ := by
      by_contra no
      exact nots ⟨w,hw,fun h => no h.1⟩
    have opt := Selector.optimal (readBoard z)
    have occ : SupportRange.occurs z (support w).card := hw.elim
      (fun h => ⟨_,_,_,h,opt.2,Or.inl rfl⟩) (fun h => ⟨_,_,_,opt.1,h,Or.inr rfl⟩)
    have intr := SupportRange.mem_interval occ
    have small : (1/2-δ)*N ≤ (SupportRange.smallest z:ℝ) := le_of_not_gt (fun h => notk (Or.inr (Or.inl h)))
    have big : (SupportRange.largest z:ℝ) ≤ (1/2+δ)*N := le_of_not_gt (fun h => notk (Or.inr (Or.inr h)))
    have nn : 0<(N:ℝ) := by exact_mod_cast Nat.succ_pos n
    have frac : |((support w).card:ℝ)/N-1/2| ≤ δ := by
      have a : (SupportRange.smallest z:ℝ) ≤ (support w).card := by exact_mod_cast intr.1
      have b : ((support w).card:ℝ) ≤ SupportRange.largest z := by exact_mod_cast intr.2
      apply abs_le.mpr
      constructor
      · have := (le_div_iff₀ nn).mpr (small.trans a); linarith
      · have := (div_le_iff₀ nn).mpr (b.trans big); linarith
    have good := active_comparison (Nat.succ_pos n) w (hw.elim And.left And.left)
      δ (min_le_right ..) cl frac f fz fl fb
    linarith [min_le_left (ε/16) (1/8)]
  · have nn : 0 ≤ (n:ℝ)+1 := by positivity
    have e₁ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left c d)) nn)
    have e₂ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right c d)) nn)
    push_cast
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left e₁ hC.le) (mul_le_mul_of_nonneg_left e₂ hD.le)

/-- Distance zero is membership of the origin in the convex hull of the retained
column projections, including an empty set of retained rows. -/
theorem outside_iff {r c : ℕ} (hr : 0<r) (hc : 0<c) (s : Fin r → Bool) (b : RectangularBand.Board r c) :
    0 < RectangularBand.bandDistance hr hc s b ↔
      (0 : Fin r → ℝ) ∉ convexHull ℝ (Set.range (fun j : Fin c => fun i : Fin r => if s i then 0 else b j i)) := by
  classical
  let col (j : Fin c) (i : Fin r) : ℝ := if s i then 0 else b j i
  let L : (Fin c → ℝ) →ₗ[ℝ] (Fin r → ℝ) := ∑ j : Fin c, (LinearMap.proj j).smulRight (col j)
  have linear (q : Fin c → ℝ) (i : Fin r) : L q i=∑ j, q j*col j i := by
    simp [L,LinearMap.sum_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hull : convexHull ℝ (range col)=L '' stdSimplex ℝ (Fin c) := by
    rw [←convexHull_basis_eq_stdSimplex, LinearMap.image_convexHull, ←Set.range_comp]
    apply congrArg (fun v : Fin c → Fin r → ℝ => convexHull ℝ (range v))
    funext j i
    simp [Function.comp_def,linear]
  change 0<RectangularBand.bandDistance hr hc s b ↔ (0 : Fin r → ℝ) ∉ convexHull ℝ (range col)
  rw [hull,←not_le]
  apply not_congr
  change b ∈ (RectangularBand.bandDistance hr hc s) ⁻¹' Iic 0 ↔ _
  rw [RectangularBand.bandDistance_sublevel hr hc s le_rfl]
  constructor
  · rintro ⟨q,hq,h⟩
    refine ⟨q,hq,?_⟩
    funext i
    rw [linear]
    cases hi : s i
    · have eqn := abs_nonpos_iff.mp (h i hi)
      simpa [col,hi,mul_comm] using eqn
    · simp [col,hi]
  · rintro ⟨q,hq,eqn⟩
    refine ⟨q,hq,fun i hi => ?_⟩
    have e := congrFun eqn i
    rw [linear] at e
    have zero : (∑ j, b j i*q j)=0 := by simpa [col,hi,mul_comm] using e
    rw [zero,abs_zero]

/-- Distribution of the sup-norm distance to the convex hull after a uniform row mask. -/
noncomputable def hullDistanceLaw (μ : Measure ℝ) (n : ℕ) : Measure ℝ :=
  ((2:ℝ≥0)^(n+1))⁻¹ • ∑ s : Fin (n+1) → Bool, (RectangularBand.iid μ (n+1) (n+1)).map
    (RectangularBand.bandDistance (Nat.succ_pos n) (Nat.succ_pos n) s)

private theorem hull_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (n : ℕ) :
    hullDistanceLaw μ n = (iidColumns μ (n+1)).map (fun b => max (boardValue (Nat.succ_pos n) b) 0) := by
  unfold hullDistanceLaw
  rw [←RectangularBand.iid_positive_value_bandDistance_law μ sym]
  rw [←mul_smul,inv_mul_cancel₀ (by positivity),one_smul]
  rfl

private theorem hull_tail_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (σ : ℝ) (hσ : 0<σ) (n : ℕ) {t : ℝ} (ht : 0≤t) :
    (hullDistanceLaw μ n).real (Ioi (t*σ/(n+1:ℕ)))=(valueLaw μ 0 σ n : Measure ℝ).real (Ioi t) := by
  rw [hull_eq μ sym n]
  change ((iidColumns μ (n+1)).map _).real _=((iidColumns μ (n+1)).map _).real _
  rw [map_measureReal_apply ((measurable_boardValue _).max measurable_const) measurableSet_Ioi,
    map_measureReal_apply ((measurable_const.mul ((measurable_boardValue _).sub_const 0)).div_const σ) measurableSet_Ioi]
  congr 1
  ext b
  change t*σ/(n+1:ℕ)<max (boardValue _ b) 0 ↔ t<(n+1:ℕ)*(boardValue _ b-0)/σ
  have hn : 0<((n+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [lt_max_iff,or_iff_left (not_lt_of_ge (div_nonneg (mul_nonneg ht hσ.le) hn.le)),
    div_lt_iff₀ hn,lt_div_iff₀ hσ,sub_zero,mul_comm (boardValue _ b)]

private theorem folded_tail (t : ℝ) (ht : 0≤t) :
    (gaussianReal 0 1).real {z : ℝ | t<(π/2)*|z|}=2*(targetValueLaw : Measure ℝ).real (Ioi t) := by
  let G := gaussianReal 0 1
  let A := {z : ℝ | t<(π/2)*z}
  have m : MeasurableSet A := (measurable_const_mul (π/2)) measurableSet_Ioi
  have n : G.real (Neg.neg ⁻¹' A)=G.real A := congrArg ENNReal.toReal
    (GaussianBridge.gaussian_neg.measure_preimage m.nullMeasurableSet)
  have dis : Disjoint A (Neg.neg ⁻¹' A) := by
    apply disjoint_left.mpr
    intro z hz hneg
    change t<(π/2)*z at hz
    change t<(π/2)*(-z) at hneg
    linarith
  have eqn : {z : ℝ | t<(π/2)*|z|}= A ∪ Neg.neg ⁻¹' A := by
    ext z
    change t<(π/2)*|z| ↔ t<(π/2)*z ∨ t<(π/2)*(-z)
    rw [←abs_of_pos (half_pos pi_pos),←abs_mul,lt_abs]
    simp only [abs_of_pos (half_pos pi_pos),mul_neg,neg_lt]
  change G.real _=2*(G.map (fun z : ℝ => (π/2)*z)).real (Ioi t)
  rw [eqn,measureReal_union dis (measurable_neg m),n,map_measureReal_apply (measurable_const_mul _) measurableSet_Ioi]
  change G.real A+G.real A=2*G.real A
  ring

private theorem target_tail_zero : (targetValueLaw : Measure ℝ).real (Ioi 0)=1/2 := by
  have h := folded_tail 0 le_rfl
  have eqn : {z : ℝ | 0<(π/2)*|z|}=({0}:Set ℝ)ᶜ := by
    ext z
    simp [mul_pos_iff_of_pos_left (half_pos pi_pos)]
  letI : NoAtoms (gaussianReal 0 1) := ⟨fun x => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton x)⟩
  rw [eqn,measureReal_compl (measurableSet_singleton _),measureReal_univ_eq_one] at h
  simp [measureReal_def] at h
  change ((targetValueLaw : Measure ℝ) (Ioi 0)).toReal=1/2
  linarith

/-- The limiting outside probability and every conditional upper tail of the scaled distance
on the outside event. These tails specify the half-normal law on the positive half-line. -/
theorem outside_half_normal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2) :
    Tendsto (fun n => (hullDistanceLaw μ n).real (Ioi 0)) atTop (𝓝 (1/2)) ∧
    ∀ t : ℝ, 0≤t → Tendsto (fun n => (hullDistanceLaw μ n).real (Ioi (t*σ/(n+1:ℕ))) /
      (hullDistanceLaw μ n).real (Ioi 0)) atTop (𝓝 ((gaussianReal 0 1).real {z : ℝ | t<(π/2)*|z|})) := by
  have H := (UniversalGame.value μ sym h₂ σ hσ var).weak
  have T (t : ℝ) (ht : 0≤t) : Tendsto (fun n => (hullDistanceLaw μ n).real (Ioi (t*σ/(n+1:ℕ)))) atTop
      (𝓝 ((targetValueLaw : Measure ℝ).real (Ioi t))) := by
    simp_rw [hull_tail_eq μ sym σ hσ _ ht]
    apply (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    apply ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' H
    rw [frontier_Ioi]
    change ((gaussianReal 0 1).map (fun z : ℝ => π/2*z)) {t}=0
    rw [Measure.map_apply (measurable_const_mul _) (measurableSet_singleton _)]
    apply gaussianReal_absolutelyContinuous 0 one_ne_zero
    apply Set.Subsingleton.measure_zero
    intro x hx y hy
    change π/2*x=t at hx
    change π/2*y=t at hy
    exact mul_left_cancel₀ (half_pos pi_pos).ne' (hx.trans hy.symm)
  have T₀ := T 0 le_rfl
  simp only [zero_mul,zero_div,target_tail_zero] at T₀
  refine ⟨T₀,fun t ht => ?_⟩
  rw [folded_tail t ht]
  convert (T t ht).div T₀ (by norm_num : (1/2:ℝ)≠0) using 2
  ring

end GameUniqueness.PositiveCorollaries
