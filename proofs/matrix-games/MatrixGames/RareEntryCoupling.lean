import MatrixGames.TightConstraintsUnderSmoothing
import MatrixGames.ValueDistributionFromScores
import MatrixGames.ResidualMatrixNormBounds
import MatrixGames.AtomicValueCLT
import MatrixGames.FiniteVarianceDirectionExclusion

/-! Quantitative indistinguishability for coupled rare changes in iid entries. -/
namespace GameUniqueness.SlowRate
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {I : Type*} [Fintype I] {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {X Y : Ω → ℝ}

private abbrev board (X : Ω → ℝ) (z : I → Ω) := fun i => X (z i)

omit [IsProbabilityMeasure P] in
private theorem board_preserve (mx : MeasurePreserving X P μ) :
    MeasurePreserving (board (I:=I) X) (Measure.pi fun _ : I => P) (Measure.pi fun _ : I => μ) :=
  measurePreserving_pi _ _ fun _ => mx

/-- The entire finite sample stays equal except on an event with probability
at most the number of cells times the single-cell disagreement probability. -/
theorem iid_disagreement (mx : Measurable X) (my : Measurable Y) :
    (Measure.pi fun _ : I => P).real {z | board X z ≠ board Y z} ≤
      (Fintype.card I : ℝ)*P.real {z | X z ≠ Y z} := by
  let D := {z | X z ≠ Y z}
  have md : MeasurableSet D := (measurableSet_eq_fun mx my).compl
  have cover : {z : I → Ω | board X z ≠ board Y z} ⊆ ⋃ i : I, {z | z i ∈ D} := by
    intro z h
    by_contra hn
    apply h
    funext i
    by_contra hi
    exact hn (mem_iUnion.mpr ⟨i,hi⟩)
  apply (measureReal_mono cover).trans ((measureReal_iUnion_fintype_le _).trans _)
  have h (i : I) : (Measure.pi fun _ : I => P).real {z | z i ∈ D} = P.real D := by
    exact congrArg ENNReal.toReal ((Residual.iid_coordinate P i).measure_preimage md.nullMeasurableSet)
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact le_rfl

/-- Every bounded measurable board test incurs at most its oscillation times
the union bound. In particular indicators cost one, including at an atom. -/
theorem bounded_test (mx : MeasurePreserving X P μ) (my : MeasurePreserving Y P ν)
    (F : (I → ℝ) → ℝ) (mF : Measurable F) {a b : ℝ} (hb : a≤b) (bd : ∀ z, F z ∈ Icc a b) :
    |(∫ z, F z ∂(Measure.pi fun _ : I => μ)) - (∫ z, F z ∂(Measure.pi fun _ : I => ν))| ≤
      (b-a)*(Fintype.card I : ℝ)*P.real {z | X z ≠ Y z} := by
  let Q := Measure.pi fun _ : I => P
  let D := {z : I → Ω | board X z ≠ board Y z}
  have bx := board_preserve (I:=I) mx
  have by' := board_preserve (I:=I) my
  have md : MeasurableSet D := (measurableSet_eq_fun bx.measurable by'.measurable).compl
  have hX : Integrable (fun z : I → Ω => F (board X z)) Q :=
    memLp_one_iff_integrable.mp (MemLp.of_bound (mF.comp bx.measurable).aestronglyMeasurable (max |a| |b|)
      (.of_forall fun z => by
        rw [Real.norm_eq_abs,abs_le]
        exact ⟨le_trans (neg_le_neg (le_max_left |a| |b|)) ((neg_abs_le a).trans (bd _).1),
          (bd _).2.trans ((le_abs_self b).trans (le_max_right ..))⟩))
  have hY : Integrable (fun z : I → Ω => F (board Y z)) Q :=
    memLp_one_iff_integrable.mp (MemLp.of_bound (mF.comp by'.measurable).aestronglyMeasurable (max |a| |b|)
      (.of_forall fun z => by
        rw [Real.norm_eq_abs,abs_le]
        exact ⟨le_trans (neg_le_neg (le_max_left |a| |b|)) ((neg_abs_le a).trans (bd _).1),
          (bd _).2.trans ((le_abs_self b).trans (le_max_right ..))⟩))
  have eqx : (∫ z, F z ∂(Measure.pi fun _ : I => μ)) = ∫ z, F (board X z) ∂Q := by
    rw [←bx.map_eq,integral_map bx.measurable.aemeasurable mF.aestronglyMeasurable]
  have eqy : (∫ z, F z ∂(Measure.pi fun _ : I => ν)) = ∫ z, F (board Y z) ∂Q := by
    rw [←by'.map_eq,integral_map by'.measurable.aemeasurable mF.aestronglyMeasurable]
  rw [eqx,eqy,←integral_sub hX hY]
  calc
    _ ≤ ∫ z, |F (board X z)-F (board Y z)| ∂Q := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=Q) (fun z : I→Ω => F (board X z)-F (board Y z))
    _ ≤ ∫ z, D.indicator (fun _ => b-a) z ∂Q := by
      apply integral_mono (hX.sub hY).abs ((integrable_const _).indicator md)
      intro z
      change |F (board X z)-F (board Y z)| ≤ D.indicator (fun _ => b-a) z
      by_cases hz : z ∈ D
      · rw [Set.indicator_of_mem hz,abs_le]
        exact ⟨by linarith [(bd (board X z)).1,(bd (board Y z)).2],
          by linarith [(bd (board Y z)).1,(bd (board X z)).2]⟩
      · have eq : board X z = board Y z := not_ne_iff.mp hz
        simp [eq,hz]
    _ = (b-a)*Q.real D := by rw [integral_indicator_const _ md,smul_eq_mul,mul_comm]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (iid_disagreement mx.measurable my.measurable) (sub_nonneg.mpr hb)

theorem event_probability (mx : MeasurePreserving X P μ) (my : MeasurePreserving Y P ν)
    (D : Set (I → ℝ)) (mD : MeasurableSet D) :
    |(Measure.pi fun _ : I => μ).real D - (Measure.pi fun _ : I => ν).real D| ≤
      (Fintype.card I : ℝ)*P.real {z | X z ≠ Y z} := by
  let F := D.indicator (fun _ => (1:ℝ))
  have bd (z) : F z ∈ Icc 0 1 := by
    by_cases hz : z∈D <;> simp [F,hz]
  have h := bounded_test mx my F (measurable_const.indicator mD) zero_le_one bd
  simpa [F,integral_indicator_const _ mD] using h

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- Adding exactly the same independent Gaussian in each coupled pair preserves
the disagreement probability and gives the actual Gaussian-convolved marginals. -/
theorem smoothed_coupling (mx : MeasurePreserving X P μ) (my : MeasurePreserving Y P ν) (ε : ℝ) :
    ∃ X' Y' : Ω × ℝ → ℝ,
      MeasurePreserving X' (P.prod (gaussianReal 0 1)) (SmoothedTightWitness.smoothed μ ε) ∧
      MeasurePreserving Y' (P.prod (gaussianReal 0 1)) (SmoothedTightWitness.smoothed ν ε) ∧
      (P.prod (gaussianReal 0 1)).real {z | X' z ≠ Y' z} = P.real {z | X z ≠ Y z} := by
  let noise := fun p : ℝ × ℝ => p.1+ε*p.2
  have hn : Measurable noise := measurable_fst.add (measurable_const.mul measurable_snd)
  let γ := gaussianReal 0 1
  have mx' : MeasurePreserving noise (μ.prod γ) (SmoothedTightWitness.smoothed μ ε) := ⟨hn,rfl⟩
  have my' : MeasurePreserving noise (ν.prod γ) (SmoothedTightWitness.smoothed ν ε) := ⟨hn,rfl⟩
  refine ⟨_,_,mx'.comp (mx.prod (MeasurePreserving.id γ)),my'.comp (my.prod (MeasurePreserving.id γ)),?_⟩
  have he : {z | (noise ∘ Prod.map X id) z ≠ (noise ∘ Prod.map Y id) z} =
      Prod.fst ⁻¹' {z | X z ≠ Y z} := by ext z; simp [noise,Function.comp_def]
  rw [he,measureReal_def,measureReal_def]
  have hfst : MeasurePreserving Prod.fst (P.prod (gaussianReal 0 1)) P := ⟨measurable_fst,by simp⟩
  exact congrArg ENNReal.toReal (hfst.measure_preimage (measurableSet_eq_fun mx.measurable my.measurable).compl.nullMeasurableSet)

/-- Uniform in the threshold, with both raw values taken on actual iid games. -/
theorem smoothed_value_cdf (mx : MeasurePreserving X P μ) (my : MeasurePreserving Y P ν)
    (ε t : ℝ) (n : ℕ) :
    let E := {z : ActualDeletion.Flat n n | ScoreInversion.scaledValue z ≤ t}
    |(ActualDeletion.law (SmoothedTightWitness.smoothed μ ε) n n).real E -
      (ActualDeletion.law (SmoothedTightWitness.smoothed ν ε) n n).real E| ≤
      (n:ℝ)^2 * P.real {z | X z ≠ Y z} := by
  obtain ⟨f,g,hf,hg,eq⟩ := smoothed_coupling mx my ε
  have mV : Measurable (fun z : ActualDeletion.Flat n n => ScoreInversion.scaledValue z) :=
    measurable_const.mul (Selector.measurable_v.comp
      (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => measurable_pi_apply (i,j)))
  simpa [eq,Fintype.card_prod,pow_two] using
    event_probability hf hg _ (measurableSet_le mV measurable_const : MeasurableSet {z | ScoreInversion.scaledValue z ≤ t})

/-- At stage k the finite model depends only on the already selected masses,
listed newest first. The next dimension is chosen before its rare mass. -/
theorem diagonal_cost (rate gap : ℕ → ℝ) (hr : Tendsto rate atTop (𝓝 0)) (hg : ∀ k, 0<gap k)
    (cost : ℕ→ℕ→ℝ) (nonneg : ∀ k n, 0≤cost k n)
    (target : ℝ) (finite : ℕ → List ℝ → ℕ → ℝ)
    (model : ∀ k pre, Tendsto (finite k pre) atTop (𝓝 (target+gap k))) :
    ∃ (n : ℕ→ℕ) (p : ℕ→ℝ) (pre : ℕ→List ℝ),
      StrictMono n ∧ pre 0=[] ∧ (∀ k, pre (k+1)=p k::pre k) ∧
      (∀ k, 0<p k ∧ p k ≤ (1/2:ℝ)^((k+1)^2)) ∧
      ∀ k : ℕ, ((k:ℝ)+1)*rate (n k) ≤ gap k/4 ∧
        |finite k (pre k) (n k)-(target+gap k)| ≤ gap k/4 ∧
        cost k (n k) * (∑' j : ℕ, p (k+j)) ≤ gap k/4 := by
  have chooseN (k : ℕ) (pre : List ℝ) (m : ℕ) : ∃ n : ℕ, m<n ∧
      ((k:ℝ)+1)*rate n ≤ gap k/4 ∧
      |finite k pre n-(target+gap k)| ≤ gap k/4 := by
    have hlim : Tendsto (fun n => ((k:ℝ)+1)*rate n) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hr (a:=(k:ℝ)+1)
    refine (Filter.Eventually.and (eventually_gt_atTop m)
      ((hlim.eventually_le_const (by linarith [hg k] : 0<gap k/4)).and ?_)).exists
    exact (Metric.tendsto_nhds.mp (model k pre) (gap k/4) (by linarith [hg k])).mono
      fun n hn => by simpa [Real.dist_eq] using hn.le
  let val (k : ℕ) (old : ℝ) (n : ℕ) :=
    min (old/2) (min ((gap k/8)/max 1 (cost k n)) ((1/2:ℝ)^((k+1)^2)))
  let st : ℕ → List ℝ × ℕ × ℝ := Nat.rec ([],0,1/2) fun k s =>
    let n := (chooseN k s.1 s.2.1).choose
    let p := val k s.2.2 n
    (p::s.1,n,p)
  let n := fun k => (st (k+1)).2.1
  let p := fun k => (st (k+1)).2.2
  let pre := fun k => (st k).1
  have hn (k) : (st k).2.1<n k ∧ ((k:ℝ)+1)*rate (n k) ≤ gap k/4 ∧
      |finite k (pre k) (n k)-(target+gap k)| ≤ gap k/4 := (chooseN k (st k).1 (st k).2.1).choose_spec
  have hv (k : ℕ) : p k = val k (st k).2.2 (n k) := rfl
  have pos (k : ℕ) : 0<(st k).2.2 := by
    induction k with
    | zero => norm_num [st]
    | succ k ih =>
      change 0<p k
      rw [hv]; dsimp [val]
      exact lt_min (by positivity) (lt_min (div_pos (by linarith [hg k]) ((lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left (1:ℝ) _)))) (by positivity))
  have hdec (k : ℕ) : p (k+1) ≤ p k * (1/2:ℝ) := by
    rw [hv (k+1)]
    exact (min_le_left ..).trans_eq (by change p k / 2 = _; ring)
  have tail (k j : ℕ) : p (k+j) ≤ p k*(1/2:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,←mul_assoc]
      exact (hdec (k+j)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  have sumtail (k : ℕ) : (∑' j : ℕ, p (k+j)) ≤ 2*p k := by
    have hg' : Summable (fun j : ℕ => (1/2:ℝ)^j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hs := Summable.of_nonneg_of_le (fun j => (pos (k+j+1)).le) (tail k) (hg'.mul_left (p k))
    have h := hs.tsum_le_tsum (tail k) (hg'.mul_left (p k))
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)] at h
    norm_num at h
    linarith
  refine ⟨n,p,pre,strictMono_nat_of_lt_succ (fun k => (hn (k+1)).1),rfl,fun _ => rfl,
    fun k => ⟨pos (k+1),?_⟩,fun k => ⟨(hn k).2.1,(hn k).2.2,?_⟩⟩
  · rw [hv]; exact (min_le_right ..).trans (min_le_right ..)
  · have hbudget : p k ≤ (gap k/8)/max 1 (cost k (n k)) := by
      rw [hv]; exact (min_le_right ..).trans (min_le_left ..)
    have hmax : 0<max 1 (cost k (n k)) := (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left (1:ℝ) _))
    have hcost := (le_div_iff₀ hmax).mp hbudget
    have hsq := mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) (cost k (n k))) (pos (k+1)).le
    have hab := mul_le_mul_of_nonneg_left (sumtail k) (nonneg k (n k))
    change p k * cost k (n k) ≤ _ at hsq
    linarith

theorem diagonal_budget (rate gap : ℕ → ℝ) (hr : Tendsto rate atTop (𝓝 0)) (hg : ∀ k, 0<gap k)
    (target : ℝ) (finite : ℕ → List ℝ → ℕ → ℝ)
    (model : ∀ k pre, Tendsto (finite k pre) atTop (𝓝 (target+gap k))) :
    ∃ (n : ℕ→ℕ) (p : ℕ→ℝ) (pre : ℕ→List ℝ),
      StrictMono n ∧ pre 0=[] ∧ (∀ k, pre (k+1)=p k::pre k) ∧
      (∀ k, 0<p k ∧ p k ≤ (1/2:ℝ)^((k+1)^2)) ∧
      ∀ k : ℕ, ((k:ℝ)+1)*rate (n k) ≤ gap k/4 ∧
        |finite k (pre k) (n k)-(target+gap k)| ≤ gap k/4 ∧
        (n k:ℝ)^2 * (∑' j : ℕ, p (k+j)) ≤ gap k/4 :=
  diagonal_cost rate gap hr hg (fun _ n => (n:ℝ)^2) (fun _ n => sq_nonneg (n:ℝ)) target finite model

/-- A single limiting board law whose CDF differs from each partial model by its
coupling budget has unbounded error/rate on the selected subsequence. -/
theorem diverges_on_schedule (rate gap : ℕ → ℝ) (hr : ∀ n, 0<rate n) (n : ℕ→ℕ)
    (target : ℝ) (partialCDF fullCDF : ℕ→ℝ)
    (small : ∀ k : ℕ, ((k:ℝ)+1)*rate (n k) ≤ gap k/4)
    (hpartial : ∀ k, |partialCDF k-(target+gap k)| ≤ gap k/4)
    (coupled : ∀ k, |fullCDF (n k)-partialCDF k| ≤ gap k/4) :
    Tendsto (fun k => |fullCDF (n k)-target|/rate (n k)) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun k : ℕ => (k:ℝ)) _ tendsto_natCast_atTop_atTop
  intro k
  rw [le_div_iff₀ (hr (n k))]
  apply le_trans _ (le_abs_self _)
  have h1 := (abs_le.mp (hpartial k)).1
  have h2 := (abs_le.mp (coupled k)).1
  nlinarith [small k,hr (n k)]

/-- The finite-stage CDF target at π/2 in the original payoff units. -/
noncomputable def cdfTarget (σ : ℝ) : ℝ := (gaussianReal 0 1).real (Iic (1/σ))

theorem cdfTarget_gap {σ : ℝ} (hs : 0<σ) (hs' : σ<1) : cdfTarget 1 < cdfTarget σ := by
  let γ := gaussianReal 0 1
  have ht : 1 < 1/σ := (lt_div_iff₀ hs).mpr (by simpa using hs')
  have hm : 0 < γ (Ioc 1 (1/σ)) := by
    apply pos_iff_ne_zero.mpr
    intro hz
    have hvol := gaussianReal_absolutelyContinuous' (0:ℝ) (v:=1) (by norm_num) hz
    have hle : 1/σ ≤ 1 := by simpa [Real.volume_Ioc,ENNReal.ofReal_eq_zero] using hvol
    exact (not_le_of_gt ht) hle
  have hpos := ENNReal.toReal_pos hm.ne' (measure_ne_top γ _)
  have he : γ.real (Ioc 1 (1/σ)) = γ.real (Iic (1/σ))-γ.real (Iic 1) := by
    rw [←Iic_diff_Iic,measureReal_diff (Iic_subset_Iic.mpr ht.le) measurableSet_Iic]
  change 0<γ.real (Ioc 1 (1/σ)) at hpos
  rw [he] at hpos
  simpa [cdfTarget,γ] using (sub_pos.mp hpos)

/-- The partial laws used in the diagonal construction satisfy the required
finite-stage convergence by the unconditional iid game theorem. -/
theorem finite_model_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : ℝ) (hs : 0<σ)
    (sym : MeasurePreserving (fun x:ℝ => -x) μ μ) (h₂ : Integrable (fun x:ℝ => x^2) μ)
    (var : (∫ x:ℝ,x^2 ∂μ)=σ^2) :
    Tendsto (fun k : ℕ => (ActualDeletion.law μ (k+1) (k+1)).real
      {z | ScoreInversion.scaledValue z ≤ Real.pi/2}) atTop (𝓝 (cdfTarget σ)) := by
  have hv : 0<∫ x:ℝ,x^2 ∂μ := by rw [var]; positivity
  have h := AtomicValueCLT.raw_cdf μ sym h₂ hv (FiniteVarianceGeometry.exclusion μ sym h₂ σ hs var) (Real.pi/2)
  let a := Real.pi*σ/2
  have ha : 0<a := by dsimp [a]; positivity
  have m : (gaussianReal 0 1).map (a*·) = gaussianReal 0 ⟨Real.pi^2*(∫ x:ℝ,x^2 ∂μ)/4, by positivity⟩ := by
    rw [gaussianReal_map_const_mul,mul_zero]
    congr 1
    apply NNReal.coe_injective
    change a^2*1=Real.pi^2*(∫ x:ℝ,x^2 ∂μ)/4
    rw [var]; dsimp [a]; ring
  rw [←m,measureReal_def,Measure.map_apply (measurable_const_mul _) measurableSet_Iic] at h
  have he : (a*·) ⁻¹' Iic (Real.pi/2) = Iic (1/σ) := by
    ext x
    change a*x≤Real.pi/2 ↔ x≤1/σ
    rw [le_div_iff₀ hs]
    dsimp [a]
    constructor
    · intro hh
      by_contra! bad
      have big := mul_lt_mul_of_pos_left bad Real.pi_pos
      linarith only [show Real.pi * (x*σ) ≤ Real.pi*1 by linarith only [hh],big]
    · intro hh
      have bound := mul_le_mul_of_nonneg_left hh Real.pi_pos.le
      linarith only [bound]
  simpa only [he,cdfTarget,measureReal_def] using h

end GameUniqueness.SlowRate
