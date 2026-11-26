import MatrixGames.RectangularSupportLikelihood
import MatrixGames.VarianceNormalizedGameLimits
import MatrixGames.SubgaussianPayoffBounds
import MatrixGames.FiniteVarianceDirectionExclusion
import MatrixGames.RectangularGaussianTilt
namespace GameUniqueness.RectangularGaussian
open Real PoissonBridge Filter Topology MeasureTheory ProbabilityTheory ActualDeletion ActualSupport
open RectangularDrift JointGameLimit
open scoped NNReal ENNReal BoundedContinuousFunction
/-- Sequential critical limit for the exact Radon--Nikodym density itself.
The two state coordinates here are computed on the smaller square. -/
theorem critical_row_density (N d : ℕ → ℕ) (z : ℕ → State) (δ a : ℝ)
    (large : Tendsto N atTop atTop)
    (dims : Tendsto (fun i => (d i:ℝ)/sqrt (N i)) atTop (𝓝 δ))
    (center : Tendsto (fun i => (z i).2/(N i:ℝ)) atTop (𝓝 (1/2)))
    (scores : Tendsto (fun i => ambientScore (N i) (z i).2 (z i).1.1) atTop (𝓝 a)) :
    Tendsto (fun i => (RectangularDrift.likelihood (N i) (d i) 0 (z i)).toReal)
      atTop (𝓝 (exp (2*δ*a-δ^2/2))) := by
  let q := fun i => 1-(z i).2/(N i:ℝ)
  let S := fun i => ambientScore (N i) (z i).2 (z i).1.1
  have qlim : Tendsto q atTop (𝓝 (1/2)) := by convert tendsto_const_nhds.sub center using 2; norm_num
  have roots : Tendsto (fun i => sqrt (N i)) atTop atTop := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0<1/(2:ℝ))).comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp large)
  have S0 : Tendsto (fun i => S i/sqrt (N i)) atTop (𝓝 0) := scores.div_atTop roots
  have fpos : ∀ᶠ i in atTop, 0<q i+S i/sqrt (N i) :=
    (qlim.add S0).eventually_const_lt (by norm_num)
  have H := log_up_critical N d q S δ a large dims qlim scores
  apply (Real.continuous_exp.continuousAt.tendsto.comp H).congr'
  filter_upwards [large.eventually_gt_atTop 0,center.eventually_lt_const (by norm_num : (1/2:ℝ)<1),fpos]
    with i hn hk hF
  have hnr : (0:ℝ)<N i := by exact_mod_cast hn
  have k : (z i).2 ≤ N i := by
    have h := (div_lt_iff₀ hnr).mp hk
    rw [one_mul] at h
    exact_mod_cast h.le
  have f : q i+S i/sqrt (N i)=((z i).1.1:ℝ) := by
    dsimp [q,S,ambientScore]
    rw [div_div,←sq,Real.sq_sqrt hnr.le]
    field_simp
  rw [f] at hF
  have fp : 0<(z i).1.1 := hF
  change exp (log (DeletionTail.up (N i) (d i) (q i) (q i+S i/sqrt (N i)))) = _
  rw [f,←row_likelihood_eq_up hn _ k fp,Real.exp_log]
  simp only [RectangularDrift.likelihood,Nat.add_zero,pow_zero,mul_one,ENNReal.toReal_div,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.coe_toReal,ENNReal.toReal_natCast]
  have cp : 0<(N i).choose (z i).2 := Nat.choose_pos k
  have cp' : 0<(N i+d i).choose (z i).2 := Nat.choose_pos (by omega)
  positivity
private def swap (z : State) : State := ((z.1.2.1,z.1.1,z.1.2.2),z.2)

noncomputable def tilt (a b : ℝ) (x : ℝ×ℝ) : ℝ :=
  exp (2*a*x.1+2*b*x.2-(a^2+b^2)/2)

theorem continuous_tilt (a b : ℝ) : Continuous (tilt a b) := by unfold tilt; fun_prop

private theorem centered (N : ℕ → ℕ) (grow : Tendsto N atTop atTop) (z : ℕ → State)
    (br : ∀ i, min ((z i).1.1:ℝ) ((z i).1.2.1:ℝ) ≤ 1/2 ∧ 1/2 ≤ max ((z i).1.1:ℝ) ((z i).1.2.1:ℝ))
    (x : ℝ×ℝ) (scores : Tendsto (fun i => stateScores (N i) (z i)) atTop (𝓝 x)) :
    Tendsto (fun i => (z i).2/(N i:ℝ)) atTop (𝓝 (1/2)) := by
  have roots : Tendsto (fun i => sqrt (N i)) atTop atTop := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0<1/(2:ℝ))).comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow)
  let q := fun i => 1-(z i).2/(N i:ℝ)
  have dev (f : ℕ → ℝ≥0) {a : ℝ} (lim : Tendsto (fun i => ambientScore (N i) (z i).2 (f i)) atTop (𝓝 a)) :
      Tendsto (fun i => (f i:ℝ)-q i) atTop (𝓝 0) := by
    apply (lim.div_atTop roots).congr'
    filter_upwards [grow.eventually_gt_atTop 0] with i hi
    have hn : (0:ℝ)<N i := by exact_mod_cast hi
    dsimp only [ambientScore,q]; rw [div_div,←sq,Real.sq_sqrt hn.le]; field_simp; ring
  have df := dev (fun i => (z i).1.1) (a:=x.1) (continuous_fst.continuousAt.tendsto.comp scores)
  have dg := dev (fun i => (z i).1.2.1) (a:=x.2) (continuous_snd.continuousAt.tendsto.comp scores)
  have qcv : Tendsto q atTop (𝓝 (1/2)) := by
    have lo := (tendsto_const_nhds (x:=(1:ℝ)/2)).sub (df.max dg)
    have hi := (tendsto_const_nhds (x:=(1:ℝ)/2)).sub (df.min dg)
    simp only [max_self,min_self,sub_zero] at lo hi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
    · intro i; dsimp; rw [max_sub_sub_right]; linarith only [(br i).2]
    · intro i; dsimp; rw [min_sub_sub_right]; linarith only [(br i).1]
  convert (tendsto_const_nhds (x:=(1:ℝ))).sub qcv using 2
  · dsimp [q]; ring
  · norm_num

theorem local_density (N r s : ℕ → ℕ) (grow : Tendsto N atTop atTop) (a b : ℝ)
    (ra : Tendsto (fun i => (r i:ℝ)/sqrt (N i)) atTop (𝓝 a))
    (sb : Tendsto (fun i => (s i:ℝ)/sqrt (N i)) atTop (𝓝 b))
    (z : ℕ → State)
    (br : ∀ i, min ((z i).1.1:ℝ) ((z i).1.2.1:ℝ) ≤ 1/2 ∧ 1/2 ≤ max ((z i).1.1:ℝ) ((z i).1.2.1:ℝ))
    (x : ℝ×ℝ) (scores : Tendsto (fun i => stateScores (N i) (z i)) atTop (𝓝 x)) :
    Tendsto (fun i => (RectangularDrift.likelihood (N i) (r i) (s i) (z i)).toReal) atTop (𝓝 (tilt a b x)) := by
  have c := centered N grow z br x scores
  have f := critical_row_density N r z a x.1 grow ra c (continuous_fst.continuousAt.tendsto.comp scores)
  have g := critical_row_density N s (swap ∘ z) b x.2 grow sb c (continuous_snd.continuousAt.tendsto.comp scores)
  have re : exp (2*a*x.1-a^2/2)*exp (2*b*x.2-b^2/2)=tilt a b x := by
    unfold tilt; rw [←Real.exp_add]; congr 1; ring
  rw [←re]
  apply (f.mul g).congr'
  filter_upwards [grow.eventually_gt_atTop 0,c.eventually_lt_const (by norm_num : (1/2:ℝ)<1)] with i hn hk
  have Np : (0:ℝ)<N i := by exact_mod_cast hn
  have k : (z i).2≤N i := by have h := (div_lt_iff₀ Np).mp hk; rw [one_mul] at h; exact_mod_cast h.le
  have C : (0:ℝ)<(N i).choose (z i).2 := by exact_mod_cast Nat.choose_pos k
  dsimp only [Function.comp_apply,swap,RectangularDrift.likelihood,Nat.add_zero,pow_zero,mul_one,
    ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_pow,ENNReal.coe_toReal]
  field_simp [C.ne']; ring

theorem uniform_density (N r s : ℕ → ℕ) (grow : Tendsto N atTop atTop) (a b : ℝ)
    (ra : Tendsto (fun i => (r i:ℝ)/sqrt (N i)) atTop (𝓝 a))
    (sb : Tendsto (fun i => (s i:ℝ)/sqrt (N i)) atTop (𝓝 b))
    (B ε : ℝ) (he : 0<ε) : ∀ᶠ i in atTop, ∀ z : State,
    min (z.1.1:ℝ) (z.1.2.1:ℝ) ≤ 1/2 → 1/2 ≤ max (z.1.1:ℝ) (z.1.2.1:ℝ) →
    ‖stateScores (N i) z‖ ≤ B →
    dist (tilt a b (stateScores (N i) z)) (RectangularDrift.likelihood (N i) (r i) (s i) z).toReal ≤ ε := by
  by_contra h
  rw [eventually_atTop] at h
  push_neg at h
  choose J large z lo hi box bad using h
  let X := fun i => stateScores (N (J i)) (z i)
  have bounded i : X i ∈ Metric.closedBall 0 B := by simpa [Real.dist_eq,dist_zero_right] using box i
  obtain ⟨x,_,v,mv,cv⟩ := (isCompact_closedBall _ _).tendsto_subseq bounded
  have step : Tendsto (J ∘ v) atTop atTop := (tendsto_atTop_mono large tendsto_id).comp mv.tendsto_atTop
  have L := local_density (N ∘ J ∘ v) (r ∘ J ∘ v) (s ∘ J ∘ v) (grow.comp step) a b
    (ra.comp step) (sb.comp step) (z ∘ v) (fun i => ⟨lo _,hi _⟩) x cv
  have H := ((continuous_tilt a b).continuousAt.tendsto.comp cv).dist L
  rw [dist_self] at H
  obtain ⟨i,lt⟩ := (H.eventually_lt_const he).exists
  exact (not_lt.mpr lt.le) (bad (v i))

private noncomputable def cutoff (j : ℕ) : (ℝ×ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => min 1 (max (‖x‖-j) 0),by fun_prop⟩ 1 (by
    intro x y
    change |min 1 (max (‖x‖-j) 0)-min 1 (max (‖y‖-j) 0)|≤1
    rw [abs_le]; constructor <;> have h (x : ℝ×ℝ) : 0≤min 1 (max (‖x‖-j) 0) :=
      le_min zero_le_one (le_max_right ..)
      <;> linarith [h x,h y,min_le_left 1 (max (‖x‖-j) 0),min_le_left 1 (max (‖y‖-j) 0)])

theorem eventual_tight (P : ℕ → ProbabilityMeasure (ℝ×ℝ)) (Q : ProbabilityMeasure (ℝ×ℝ))
    (weak : Tendsto P atTop (𝓝 Q)) (δ : ℝ) (hd : 0<δ) :
    ∃ B : ℝ, ∀ᶠ i in atTop, (P i:Measure (ℝ×ℝ)).real {x | B<‖x‖} ≤δ := by
  have bounds (n : ℕ) (x : ℝ×ℝ) : 0≤cutoff n x ∧ cutoff n x≤1 :=
    ⟨le_min zero_le_one (le_max_right ..),min_le_left ..⟩
  have cv : Tendsto (fun j => ∫ x, cutoff j x ∂(Q:Measure (ℝ×ℝ))) atTop (𝓝 0) := by
    have H := tendsto_integral_of_dominated_convergence (μ:=(Q:Measure (ℝ×ℝ)))
      (fun _ => (1:ℝ)) (fun j => (cutoff j).continuous.measurable.aestronglyMeasurable)
      (integrable_const 1) (fun j => .of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (bounds j x).1]; exact (bounds j x).2)
      (f:=fun _ => (0:ℝ)) (.of_forall fun x => by
        apply tendsto_const_nhds.congr'
        filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop ‖x‖] with j hj
        change 0 = min 1 (max (‖x‖-j) 0)
        simp [max_eq_right (sub_nonpos.mpr hj)])
    simpa using H
  obtain ⟨j,hj⟩ := (cv.eventually_lt_const hd).exists
  refine ⟨(j:ℝ)+1,?_⟩
  have H := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak (cutoff j)
  filter_upwards [H.eventually_lt_const hj] with i hi
  apply le_trans _ hi.le
  have h := mul_meas_ge_le_integral_of_nonneg (μ := (P i:Measure (ℝ×ℝ)))
    (.of_forall fun x => (bounds j x).1) ((cutoff j).integrable (μ:=(P i:Measure (ℝ×ℝ)))) 1
  rw [one_mul] at h
  apply (measureReal_mono (μ:=(P i:Measure (ℝ×ℝ))) ?_).trans h
  intro x hx
  change 1≤min 1 (max (‖x‖-j) 0)
  exact le_min le_rfl ((by change (j:ℝ)+1<‖x‖ at hx; linarith : (1:ℝ)≤‖x‖-j).trans (le_max_left ..))

noncomputable def augmented (μ : Measure ℝ) (n r s : ℕ) (σ : ℝ) (z : Flat n n) :=
  (pairStat n σ z, (RectangularDrift.likelihood n r s (boardState μ z)).toReal)

theorem augmented_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] (n r s : ℕ) (σ : ℝ) :
    Measurable (augmented μ n r s σ) :=
  (pairStat_measurable n σ).prodMk
    (ENNReal.measurable_toReal.comp ((measurable_likelihood n r s).comp (measurable_boardState μ n)))

noncomputable def augmentedLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (n r s : ℕ) (σ : ℝ) :
    ProbabilityMeasure ((ℝ×ℝ)×ℝ) :=
  ⟨(law μ n n).map (augmented μ n r s σ),isProbabilityMeasure_map (augmented_meas ..).aemeasurable⟩

noncomputable def update (a b : ℝ) (x : ℝ×ℝ) := (decode x,tilt a b x)

theorem continuous_update (a b : ℝ) : Continuous (update a b) :=
  continuous_decode.prodMk (continuous_tilt a b)

noncomputable def normal : ProbabilityMeasure (ℝ×ℝ) := ⟨gaussianPair (1/4),inferInstance⟩

noncomputable def augmentedTarget (a b : ℝ) : ProbabilityMeasure ((ℝ×ℝ)×ℝ) :=
  normal.map (continuous_update a b).measurable.aemeasurable

/-- An array version of the likelihood transfer. The two required square
estimates can come from a vanishing smoothing of an atomic reference law. -/
theorem augmented_of_approx (ν : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] [∀ i, NoAtoms (ν i)]
    (sym : ∀ i, MeasurePreserving (fun x : ℝ => -x) (ν i) (ν i))
    (σ : ℝ) (N r s : ℕ → ℕ) (pos : ∀ i,0<N i) (grow : Tendsto N atTop atTop) (a b : ℝ)
    (ra : Tendsto (fun i => (r i:ℝ)/sqrt (N i)) atTop (𝓝 a))
    (sb : Tendsto (fun i => (s i:ℝ)/sqrt (N i)) atTop (𝓝 b))
    (weak : Tendsto (fun i => boardScoreLaw (ν i) (N i)) atTop (𝓝 normal))
    (approx : ∀ ε δ : ℝ, 0<ε → 0<δ → ∀ᶠ i in atTop,
      (law (ν i) (N i) (N i)).real {z | ε < dist (decode (scoreMap (ν i) (N i) z))
        (pairStat (N i) σ z)} ≤δ) :
    Tendsto (fun i => augmentedLaw (ν i) (N i) (r i) (s i) σ) atTop (𝓝 (augmentedTarget a b)) := by
  let L := fun i => (boardScoreLaw (ν i) (N i)).map (continuous_update a b).measurable.aemeasurable
  have base : Tendsto L atTop (𝓝 (augmentedTarget a b)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ normal weak (continuous_update a b)
  let e := homeomorph_probabilityMeasure_levyProkhorov (Ω := (ℝ×ℝ)×ℝ)
  apply e.symm.continuous.continuousAt.tendsto.comp ((e.continuous.continuousAt.tendsto.comp base).congr_dist ?_)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let u := ε/3
  have hu : 0<u := by dsimp [u]; positivity
  obtain ⟨B,tail⟩ := eventual_tight _ normal weak u hu
  have appr := approx u u hu hu
  filter_upwards [tail,uniform_density N r s grow a b ra sb B u hu,appr] with i ti lik di
  let n := N i
  letI : Nonempty (Fin n) := ⟨⟨0,pos i⟩⟩
  let P := law (ν i) n n
  haveI : IsProbabilityMeasure P := by dsimp [P,law]; infer_instance
  have pm : MeasurePreserving (scoreMap (ν i) n) P (boardScoreLaw (ν i) n).toMeasure := ⟨scoreMap_meas ..,rfl⟩
  have mm : MeasurePreserving (update a b) (boardScoreLaw (ν i) n).toMeasure (L i).toMeasure :=
    ⟨(continuous_update a b).measurable,rfl⟩
  have qq : MeasurePreserving (augmented (ν i) n (r i) (s i) σ) P (augmentedLaw (ν i) n (r i) (s i) σ).toMeasure :=
    ⟨augmented_meas ..,rfl⟩
  let E := {z : Flat n n | B<‖scoreMap (ν i) n z‖}
  have small : P.real E ≤u := by
    have h := pm.measure_preimage (s:={x : ℝ×ℝ | B<‖x‖}) (measurableSet_lt measurable_const measurable_norm).nullMeasurableSet
    exact (congrArg ENNReal.toReal h).le.trans ti
  have bad : P.real {z | u < dist ((update a b ∘ scoreMap (ν i) n) z) (augmented (ν i) n (r i) (s i) σ z)} ≤ u+u := by
    apply (measureReal_mono (μ:=P) (s₂ := E ∪ {z | u<dist (decode (scoreMap (ν i) n z)) (pairStat n σ z)}) ?_).trans
      ((measureReal_union_le _ _).trans (add_le_add small di))
    intro z hz
    by_contra h
    have bound : ‖scoreMap (ν i) n z‖≤B := le_of_not_gt fun H => h (Or.inl H)
    have prox : dist (decode (scoreMap (ν i) n z)) (pairStat n σ z) ≤ u := le_of_not_gt fun H => h (Or.inr H)
    have br := MedianSupport.scores_bracket (ν i) (sym i) (readBoard z)
    have both : min ((boardState (ν i) z).1.1:ℝ) ((boardState (ν i) z).1.2.1:ℝ) ≤ 1/2 ∧
        1/2 ≤ max ((boardState (ν i) z).1.1:ℝ) ((boardState (ν i) z).1.2.1:ℝ) := by
      rcases br with ⟨lo,hi⟩|⟨lo,hi⟩
      · exact ⟨(min_le_left ..).trans lo,hi.trans (le_max_right ..)⟩
      · exact ⟨(min_le_right ..).trans lo,hi.trans (le_max_left ..)⟩
    have close := lik (boardState (ν i) z) both.1 both.2 bound
    exact (not_lt_of_ge (max_le prox close)) (show u<max _ _ from hz)
  have bnd := levy_coupling P (mm.comp pm) qq u (u+u) hu.le (by positivity) bad
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  apply bnd.trans_lt
  dsimp only [u]; exact max_lt (by linarith) (by linarith)

/-- At critical increments, both statistics on the original smaller square
and the exact rectangular likelihood have this joint weak limit. -/
theorem square_augmented (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2)
    (N r s : ℕ → ℕ) (pos : ∀ i,0<N i) (grow : Tendsto N atTop atTop) (a b : ℝ)
    (ra : Tendsto (fun i => (r i:ℝ)/sqrt (N i)) atTop (𝓝 a))
    (sb : Tendsto (fun i => (s i:ℝ)/sqrt (N i)) atTop (𝓝 b)) :
    Tendsto (fun i => augmentedLaw μ (N i) (r i) (s i) σ) atTop (𝓝 (augmentedTarget a b)) := by
  let j := fun i => N i-1
  have idn (i) : j i+1=N i := by dsimp [j]; have := pos i; omega
  have jgrow : Tendsto j atTop atTop := tendsto_atTop.mpr fun k => by
    filter_upwards [grow.eventually_ge_atTop (k+1)] with i hi
    dsimp [j]; omega
  have weak : Tendsto (fun i => boardScoreLaw μ (N i)) atTop (𝓝 normal) := by
    apply ((iid_fixed_score_clt μ sym).comp jgrow).congr'
    exact .of_forall fun i => congrArg (boardScoreLaw μ) (idn i)
  have hd : (AtomicBridge.atomMass μ).toReal<1 := by rw [PayoffLaws.atomMass_zero]; simp
  have shape := QuantitativeShape.in_probability μ (FeasibleShape.of_exclusion μ sym h₂
    (var ▸ sq_pos_of_pos hσ) hd (FiniteVarianceGeometry.exclusion μ sym h₂ σ hσ var))
  apply augmented_of_approx (fun _ => μ) (fun _ => sym) σ N r s pos grow a b ra sb weak
  intro ε δ he hd'
  have approx := approximate_in_probability μ sym h₂ σ hσ var hd shape ε δ he hd'
  filter_upwards [jgrow.eventually approx] with i hi
  change (law μ (j i+1) (j i+1)).real {z | ε<dist (decode (scoreMap μ (j i+1) z))
      (pairStat (j i+1) σ z)}≤δ at hi
  rw [idn i] at hi
  exact hi

end GameUniqueness.RectangularGaussian
