import MatrixGames.ExtremeSupportGapWitness
import MatrixGames.AtomlessnessOfGameValue
import MatrixGames.VanishingTieProbability
import MatrixGames.AttainedSupportRange
import Mathlib.Tactic

/-! The sharp zero-row witness for the diameter of the optimal support
sizes. Boards are stored by columns, as in iidColumns and boardValue. -/
open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology
namespace GameUniqueness.SharpSupportWitness

def minor {n : ℕ} (b : Fin (n+1) → Fin (n+1) → ℝ) : Fin n → Fin n → ℝ :=
  fun j i => b j.castSucc i.succ

/-- Add a positive amount to every column weight, then normalize. All
strictly dominated row payoffs remain strict, and the constant first row
preserves its payoff exactly. -/
theorem perturb_column {R C : Type*} [Fintype R] [Fintype C] [Nonempty C]
    (A : R → C → ℝ) (a : ℝ) (i₀ : R) (q₀ : C → ℝ) (h₀ : IsStrategy q₀)
    (row : ∀ j, A i₀ j=a) (strict : ∀ i ≠ i₀, rowPay A q₀ i<a) :
    ∃ q, (∀ j, 0 < q j) ∧ ColOptimalAt A a q ∧ ∀ i ≠ i₀, rowPay A q i < a := by
  let f := fun (i : R) (t : ℝ) => ∑ j, (A i j-a)*(q₀ j+t)
  have ht (i : R) : ∀ᶠ t : ℝ in 𝓝 0, i ≠ i₀ → f i t < 0 := by
    by_cases hi : i = i₀
    · exact Eventually.of_forall fun _ h => False.elim (h hi)
    have hf0 : f i 0 < 0 := by
      simpa [f,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,h₀.2,rowPay,sub_lt_zero]
        using (show rowPay A q₀ i-a < 0 from sub_neg.mpr (strict i hi))
    have hcf : Continuous (f i) := by dsimp [f]; fun_prop
    exact (hcf.continuousAt.eventually_lt_const hf0).mono fun _ h _ => h
  have H : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ≠ i₀, f i t<0 :=
    (eventually_all.2 ht).filter_mono nhdsWithin_le_nhds
  have positive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,htpos,hfi⟩ := (positive.and H).exists
  let x := fun j => q₀ j+t
  let s := ∑ j, x j
  have hx (j) : 0 < x j := add_pos_of_nonneg_of_pos (h₀.1 j) htpos
  have hs : 0 < s := Finset.sum_pos' (fun j _ => (hx j).le)
    ⟨Classical.arbitrary C, Finset.mem_univ _,hx _⟩
  let q := fun j => x j/s
  have hq : IsStrategy q := ⟨fun j => (div_pos (hx j) hs).le,
    by dsimp only [q]; rw [←Finset.sum_div,div_self hs.ne']⟩
  have hh (i) (hi : i≠i₀) : rowPay A q i<a := by
    have h := hfi i hi
    change (∑ j, (A i j-a)*x j) < 0 at h
    simp_rw [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum] at h
    change (∑ j, A i j*(x j/s)) < a
    simp_rw [←mul_div_assoc,←Finset.sum_div]
    exact (div_lt_iff₀ hs).2 (by dsimp [s]; linarith)
  refine ⟨q,fun j => div_pos (hx j) hs,⟨hq,fun i => ?_⟩,hh⟩
  rcases eq_or_ne i i₀ with rfl | hi
  · simp [rowPay,row,←Finset.mul_sum,hq.2]
  · exact (hh i hi).le

private theorem witness_columns {n : ℕ} (hn : 0 < n) (b : Fin (n+1) → Fin (n+1) → ℝ) (a : ℝ)
    (hrow : ∀ j, b j 0 = a) (hmin : boardValue hn (minor b) < a) :
    ∃ q q', ColOptimalAt (fun i j => b j i) a q ∧ (∀ j, 0 < q j) ∧
      (∀ i ≠ 0, rowPay (fun i j => b j i) q i < a) ∧
      ColOptimalAt (fun i j => b j i) a q' ∧ q' (Fin.last n) = 0 := by
  classical
  obtain ⟨_,qB,_,hB⟩ := boardValue_spec hn (minor b)
  let q₀ : Fin (n+1) → ℝ := Fin.snoc qB 0
  have hq₀ : IsStrategy q₀ := by
    constructor
    · exact Fin.lastCases (by simp [q₀]) (fun j => by simpa [q₀] using hB.1.1 j)
    · simp [q₀,Fin.sum_univ_castSucc,hB.1.2]
  have hstrict (i : Fin (n+1)) (hi : i ≠ 0) : rowPay (fun i j => b j i) q₀ i < a := by
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq.mpr hi
    have h := (hB.2 k).trans_lt hmin
    simpa [minor,rowPay,q₀,Fin.sum_univ_castSucc] using h
  obtain ⟨q,positive,hq,hs⟩ := perturb_column (fun i j => b j i) a 0 q₀ hq₀ hrow hstrict
  refine ⟨q,q₀,hq,positive,hs,⟨hq₀,fun i => ?_⟩,by simp [q₀]⟩
  rcases eq_or_ne i 0 with rfl | hi
  · simp [rowPay,hrow,←Finset.mul_sum,hq₀.2]
  · exact (hstrict _ hi).le

/-- The free last column can contain arbitrary values. On the specified
event the row player has a pure optimum and the column player a full-support
optimum, with strict slack on every nonzero row index. -/
theorem witness {n : ℕ} (hn : 0 < n) (b : Fin (n+1) → Fin (n+1) → ℝ) (a : ℝ)
    (hrow : ∀ j, b j 0 = a) (hmin : boardValue hn (minor b) < a) :
    boardValue (Nat.zero_lt_succ n) b = a ∧
    ∃ p q, RowOptimalAt (fun i j => b j i) a p ∧ ColOptimalAt (fun i j => b j i) a q ∧
      (support p).card = 1 ∧ (support q).card = n+1 ∧
      ∀ i ≠ 0, rowPay (fun i j => b j i) q i < a := by
  classical
  obtain ⟨q,_,hq,positive,hs,_,_⟩ := witness_columns hn b a hrow hmin
  have hp : RowOptimalAt (fun i j => b j i) a (pureAction 0) :=
    ⟨isStrategy_pureAction _,fun j => by simp [colPay,pureAction,ite_mul,hrow]⟩
  obtain ⟨p',q',hp',hq'⟩ := boardValue_spec (Nat.zero_lt_succ n) b
  refine ⟨saddle_value_unique hp' hq' hp hq,pureAction 0,q,hp,hq,?_,?_,hs⟩
  · have he : support (pureAction (0 : Fin (n+1))) = {0} := by
      ext j; by_cases h : j = 0 <;> simp [support,pureAction,h]
    simp [he]
  · have he : support q = Finset.univ := by ext j; simp [support,positive j]
    simp [he]

/-- On every board in the witness event, the pure first row is the
unique optimal row strategy and there are two different optimal column
strategies. -/
theorem witness_strategy_uniqueness {n : ℕ} (hn : 0 < n) (b : Fin (n+1) → Fin (n+1) → ℝ) (a : ℝ)
    (hrow : ∀ j, b j 0 = a) (hmin : boardValue hn (minor b) < a) :
    (∀ p, RowOptimalAt (fun i j => b j i) a p ↔ p = pureAction 0) ∧
      ∃ q q', ColOptimalAt (fun i j => b j i) a q ∧ ColOptimalAt (fun i j => b j i) a q' ∧ q ≠ q' := by
  classical
  obtain ⟨q,q',hq,positive,hs,hq',hz⟩ := witness_columns hn b a hrow hmin
  constructor
  · intro p
    constructor
    · intro hp
      have hzero (i : Fin (n+1)) (hi : i≠0) : p i=0 := by
        by_contra h
        have hpos := lt_of_le_of_ne (hp.1.1 i) (Ne.symm h)
        have ht := (complementary_slackness hp hq).1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpos⟩)
        exact (hs i hi).ne (Finset.mem_filter.mp ht).2
      have h0 : p 0 = 1 := by
        have hsum := hp.1.2
        rw [Fin.sum_univ_succ] at hsum
        simpa [fun i : Fin n => hzero _ i.succ_ne_zero] using hsum
      funext i
      rcases eq_or_ne i 0 with rfl | hi
      · simpa [pureAction] using h0
      · simpa [pureAction,hi] using hzero i hi
    · rintro rfl
      exact ⟨isStrategy_pureAction _,fun j => by simp [colPay,pureAction,ite_mul,hrow]⟩
  · refine ⟨q,q',hq,hq',fun he => ?_⟩
    exact (positive (Fin.last n)).ne' ((congrFun he _).trans hz)

private theorem chart {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun b : Fin (n+1) → Fin (n+1) → ℝ => (fun j => b j 0,minor b))
      (iidColumns μ (n+1)) ((Measure.pi (fun _ : Fin (n+1) => μ)).prod (iidColumns μ n)) := by
  let Q := Measure.pi (fun _ : Fin n => μ)
  let R := Measure.pi (fun _ : Fin (n+1) => μ)
  letI : IsProbabilityMeasure (iidColumns μ n) := by unfold iidColumns; infer_instance
  have splitRow : MeasurePreserving (fun x : Fin (n+1) → ℝ => (x 0,fun i : Fin n => x i.succ))
      R (μ.prod Q) := by
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0
  have splitAll := measurePreserving_pi (f := fun (_ : Fin (n+1)) (x : Fin (n+1) → ℝ) =>
    (x 0,fun i : Fin n => x i.succ)) (fun _ => R) (fun _ => μ.prod Q) (fun _ => splitRow)
  have reorganize := measurePreserving_arrowProdEquivProdArrow ℝ (Fin n → ℝ) (Fin (n+1))
    (fun _ => μ) (fun _ => Q)
  have splitLast := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => Q) (Fin.last n)
  have sndMP : MeasurePreserving Prod.snd (Q.prod (iidColumns μ n)) (iidColumns μ n) :=
    ⟨measurable_snd,by simp [Q]⟩
  have lastMP : MeasurePreserving (fun x : Fin (n+1) → Fin n → ℝ => fun j : Fin n => x j.castSucc)
      (Measure.pi fun _ : Fin (n+1) => Q) (iidColumns μ n) := by
    convert sndMP.comp splitLast using 1
    funext x j
    change x j.castSucc = x ((Fin.last n).succAbove j)
    rw [Fin.succAbove_last_apply]
  exact ((MeasurePreserving.id R).prod lastMP).comp (reorganize.comp splitAll)

/-- Exact factorization of the zero-row/minor-value event; equally valid
at every specified atom and without symmetry or moment assumptions. -/
theorem witness_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 0 < n) (a : ℝ) :
    iidColumns μ (n+1) {b | (∀ j, b j 0=a) ∧ boardValue hn (minor b)<a} =
      μ {a}^(n+1) * iidColumns μ n ((boardValue hn) ⁻¹' Iio a) := by
  let S := Set.univ.pi (fun _ : Fin (n+1) => ({a}:Set ℝ))
  let D := (boardValue hn) ⁻¹' Iio a
  letI : IsProbabilityMeasure (iidColumns μ n) := by unfold iidColumns; infer_instance
  have hs : MeasurableSet S := MeasurableSet.univ_pi (fun _ => measurableSet_singleton _)
  have hd : MeasurableSet D := (measurable_boardValue hn) measurableSet_Iio
  have H := (chart (n := n) μ).measure_preimage (hs.prod hd).nullMeasurableSet
  have he : {b : Fin (n+1) → Fin (n+1) → ℝ | (∀ j, b j 0=a) ∧ boardValue hn (minor b)<a} =
      (fun b : Fin (n+1) → Fin (n+1) → ℝ => (fun j => b j 0,minor b)) ⁻¹' (S ×ˢ D) := by
    ext b
    simp [S,D,Set.mem_pi]
  rw [he,H,Measure.prod_prod,Measure.pi_pi]
  simp [D]

theorem sharp_support_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 0 < n) (a : ℝ) :
    μ {a}^(n+1)*iidColumns μ n ((boardValue hn) ⁻¹' Iio a) ≤
      iidColumns μ (n+1) {b | boardValue (Nat.zero_lt_succ n) b = a ∧
        ∃ p q, RowOptimalAt (fun i j => b j i) a p ∧ ColOptimalAt (fun i j => b j i) a q ∧
          (support p).card = 1 ∧ (support q).card = n+1 ∧
          ∀ i ≠ 0, rowPay (fun i j => b j i) q i < a} := by
  rw [←witness_probability μ hn a]
  exact measure_mono (fun b hb => witness hn b a hb.1 hb.2)

/-- At a nontrivial zero atom, the probability of this particular
maximal support gap witness is asymptotic to one half of the zero-row
probability. No second moment is needed. -/
theorem normalized_witness_tendsto_half (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nonzero : μ ≠ Measure.dirac 0)
    (hp : 0 < μ.real {0}) :
    Tendsto (fun n : ℕ => (iidColumns μ (n+2)).real
      {b | (∀ j, b j 0=0) ∧ boardValue (Nat.zero_lt_succ n) (minor b)<0} / (μ.real {0})^(n+2))
      atTop (𝓝 (1/2)) := by
  have approx := (tendsto_const_nhds (x := (1:ℝ))).sub (TieDecay.iid_tie_tendsto_zero μ sym nonzero)
  have conv := approx.div_const 2
  simp only [sub_zero] at conv
  refine conv.congr' (Eventually.of_forall fun n => ?_)
  let hn := Nat.zero_lt_succ n
  let S := {b | 0 < boardValue hn b}
  have hm : MeasurableSet S := (measurable_boardValue hn) measurableSet_Ioi
  have he : RankGame.reflected ⁻¹' S = (boardValue hn) ⁻¹' Iio 0 := by
    ext b; simp [S,RankGame.reflected_value]
  have hpre := (AtomlessValue.reflected_iid μ sym (n+1)).measure_preimage hm.nullMeasurableSet
  rw [he] at hpre
  have neg := congrArg ENNReal.toReal hpre
  change (1 - (iidColumns μ (n+1)).real {b | boardValue hn b = 0})/2 =
    ((iidColumns μ (n+2)) _).toReal / (μ.real {0})^(n+2)
  rw [←AtomlessValue.symmetric_positive_prob μ sym hn,witness_probability μ hn,
    ENNReal.toReal_mul,ENNReal.toReal_pow]
  change (iidColumns μ (n+1)).real S =
    (μ.real {0})^(n+2) * _ / (μ.real {0})^(n+2)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hp.ne')]
  exact neg.symm

/-- Every exception event containing the strict witness has exponential
decay rate at most minus the logarithm of the zero-atom mass. -/
theorem exponential_rate_cap (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nonzero : μ ≠ Measure.dirac 0)
    (hp : 0 < μ.real {0}) (E : (n : ℕ) → Set (Fin (n+2) → Fin (n+2) → ℝ))
    (includes : ∀ᶠ n : ℕ in atTop, {b | (∀ j, b j 0=0) ∧ boardValue (Nat.zero_lt_succ n) (minor b)<0} ⊆ E n)
    (c K : ℝ) (upper : ∀ᶠ n : ℕ in atTop,
      (iidColumns μ (n+2)).real (E n) ≤ K*Real.exp (-c*(n+2))) : c ≤ -Real.log (μ.real {0}) := by
  by_contra! hrate
  let p := μ.real {0}
  have hbase : 1 < p*Real.exp c := by
    rw [←Real.exp_log (show 0<p from hp),←Real.exp_add,Real.one_lt_exp_iff]
    change -Real.log p < c at hrate
    linarith
  have hg := (tendsto_pow_atTop_atTop_of_one_lt hbase).comp (tendsto_add_atTop_nat 2)
  have lo := (normalized_witness_tendsto_half μ sym nonzero hp).eventually_const_lt
    (show (1:ℝ)/4 < 1/2 by norm_num)
  obtain ⟨n,hi,hn,hn',hn''⟩ := (includes.and (lo.and (upper.and (hg.eventually_gt_atTop (4*K))))).exists
  haveI : IsProbabilityMeasure (iidColumns μ (n+2)) := by unfold iidColumns; infer_instance
  have hpow : 0<p^(n+2) := pow_pos hp _
  have H := (lt_div_iff₀ hpow).mp hn
  have hlow := (H.trans_le (measureReal_mono (μ := iidColumns μ (n+2)) hi)).trans_le hn'
  have hex : Real.exp (-c*(n+2)) = ((Real.exp c)^(n+2))⁻¹ := by
    rw [←Real.exp_nat_mul,←Real.exp_neg]; congr 1; push_cast; ring
  rw [hex,←div_eq_mul_inv] at hlow
  have hh := (lt_div_iff₀ (pow_pos (Real.exp_pos c) (n+2))).mp hlow
  change 4*K < (p*Real.exp c)^(n+2) at hn''
  rw [mul_pow] at hn''
  linarith

/-- For every fixed proposed width M, the actual Borel event that the range
of all optimal support sizes exceeds M cannot decay exponentially faster
than the zero-atom rate. This statement uses the flat iid board law. -/
theorem support_width_rate_cap (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nonzero : μ ≠ Measure.dirac 0)
    (hp : 0 < μ.real {0}) (M : ℕ) (c K : ℝ)
    (upper : ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin (n+2) × Fin (n+2) => μ).real
        {b | SupportRange.smallest b + M < SupportRange.largest b} ≤ K*Real.exp (-c*(n+2))) :
    c ≤ -Real.log (μ.real {0}) := by
  let E := fun n => {b : Fin (n+2) → Fin (n+2) → ℝ |
    SupportRange.smallest (fun ij => b ij.2 ij.1) + M < SupportRange.largest (fun ij => b ij.2 ij.1)}
  apply exponential_rate_cap μ sym nonzero hp E _ c K
  · filter_upwards [upper] with n hh
    have move : MeasurePreserving (fun (b : Fin (n+2) → Fin (n+2) → ℝ) (ij : Fin (n+2) × Fin (n+2)) => b ij.2 ij.1)
        (iidColumns μ (n+2)) (Measure.pi fun _ : Fin (n+2) × Fin (n+2) => μ) :=
      (iidColumns_flatten μ (n+2)).comp (iidColumns_transpose μ (n+2))
    have eqμ := move.measure_preimage (SupportRange.measurable_bad_width M).nullMeasurableSet
    exact (congrArg ENNReal.toReal eqμ).le.trans hh
  · filter_upwards [eventually_ge_atTop M] with n hn
    intro b hb
    obtain ⟨_,p,q,hr,hc,hs,hs',_⟩ := witness (Nat.zero_lt_succ n) b 0 hb.1 hb.2
    let f : SupportRange.Board (n+2) := fun ij => b ij.2 ij.1
    have small := (SupportRange.mem_interval (b := f) (k := 1) ⟨0,p,q,hr,hc,Or.inl hs⟩).1
    have large := (SupportRange.mem_interval (b := f) (k := n+2) ⟨0,p,q,hr,hc,Or.inr hs'⟩).2
    change SupportRange.smallest f + M < SupportRange.largest f
    omega

end GameUniqueness.SharpSupportWitness
