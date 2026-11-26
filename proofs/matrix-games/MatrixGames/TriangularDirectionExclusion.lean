import MatrixGames.RowDeletionExclusion
import MatrixGames.FiniteVarianceDirectionExclusion

/-! Stability of the feasible-direction exclusion under an arbitrary sequence of
mean-square couplings. Deleting a small fraction of rows on the reference
board produces a linear expected clipped loss, which survives changing the law. -/
namespace GameUniqueness.TriangularGeometry
open MeasureTheory ProbabilityTheory Real Filter Set Finset Shape Residual GaussianExclusion
  ActualSupport ActualDeletion RowDeletionExclusion FeasibleShape
open scoped Topology BigOperators

private theorem outside_loss {n : ℕ} {η b δ : ℝ} (hb : 0<b) (hδ : 0<δ)
    (sh : (directions n η).Nonempty) {z : Flat (n+1) (n+1)}
    (hz : z ∉ badAfter n η b ⌊δ*(n+1:ℕ)⌋₊) :
    (δ*(n+1:ℕ))*b ≤ worstLoss (directions n η) b (readBoard z) := by
  classical
  apply le_csInf (sh.image _)
  rintro _ ⟨x,hx,rfl⟩
  let T := Finset.univ.filter (fun i => b<rowPay (readBoard z) x i)
  have big : ⌊δ*(n+1:ℕ)⌋₊<T.card := by
    apply lt_of_not_ge
    intro le
    exact hz ⟨x,hx.1,hx.2.1,hx.2.2,T,le,fun i hi => le_of_not_gt fun p =>
      hi (mem_filter.mpr ⟨mem_univ _,p⟩)⟩
  have card := (Nat.floor_lt (mul_nonneg hδ.le (Nat.cast_nonneg _))).mp big
  calc
    _ ≤ (T.card:ℝ)*b := mul_le_mul_of_nonneg_right card.le hb.le
    _ = ∑ i∈T, clip b (rowPay (readBoard z) x i) := by
      have hh (i) (hi : i∈T) : clip b (rowPay (readBoard z) x i)=b :=
        min_eq_left ((Finset.mem_filter.mp hi).2.le.trans (le_max_left _ _))
      simp [Finset.sum_congr rfl hh]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      (fun i _ _ => le_min hb.le (le_max_right _ _))

private theorem mean {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] {η b δ : ℝ}
    (hb : 0<b) (hδ : 0<δ) (sh : (directions n η).Nonempty)
    (rare : (law μ (n+1) (n+1)).real (badAfter n η b ⌊δ*(n+1:ℕ)⌋₊) ≤ 1/2) :
    (δ*(n+1:ℕ))*b/2 ≤ ∫ z, worstLoss (directions n η) b (readBoard z) ∂law μ (n+1) (n+1) := by
  let N := n+1
  let P := law μ N N
  let H := fun z : Flat N N => worstLoss (directions n η) b (readBoard z)
  let d := δ*(N:ℝ)*b
  have dp : 0≤d := by dsimp [d]; positivity
  have meas : Measurable H := (BoundedDifferences.worstLoss_measurable _ hb.le).comp (by unfold readBoard; fun_prop)
  have hi : Integrable H P := (integrable_const ((N:ℝ)*b)).mono' meas.aestronglyMeasurable
    (.of_forall fun z => (by simpa [H,Real.norm_eq_abs] using BoundedDifferences.worstLoss_bounded _ sh hb.le (readBoard z)))
  let A := {z | H z<d}
  have hm : MeasurableSet A := measurableSet_lt meas measurable_const
  have sub : A ⊆ badAfter n η b ⌊δ*(n+1:ℕ)⌋₊ := by
    intro z hz
    by_contra outside
    exact (not_lt_of_ge (outside_loss hb hδ sh outside)) hz
  have pr : P.real A≤1/2 := (measureReal_mono (μ:=P) sub).trans rare
  have pl : 1/2≤P.real Aᶜ := by rw [measureReal_compl hm,measureReal_univ_eq_one]; linarith
  have nn (z) : 0≤H z := by
    apply le_csInf (sh.image _)
    rintro _ ⟨x,_,rfl⟩
    exact Finset.sum_nonneg fun _ _ => le_min hb.le (le_max_right _ _)
  have cmp := integral_mono (μ:=P) ((integrable_const d).indicator hm.compl) hi
    (fun z => by
      by_cases hz : z∈Aᶜ
      · rw [indicator_of_mem hz]; exact le_of_not_gt hz
      · rw [indicator_of_not_mem hz]; exact nn z)
  rw [integral_indicator_const d hm.compl,smul_eq_mul] at cmp
  change d/2≤_
  exact le_trans (by simpa [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_right pl dp) cmp

private theorem transfer (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (sμ : MeasurePreserving (fun x : ℝ => -x) μ μ) (sν : MeasurePreserving (fun x : ℝ => -x) ν ν)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (P : Measure (ℝ×ℝ)) [IsProbabilityMeasure P]
    (hx : MeasurePreserving Prod.fst P ν) (hy : MeasurePreserving Prod.snd P μ)
    (hd : MemLp (fun w : ℝ×ℝ => w.1-w.2) 2 P)
    (N : ℕ) (S : Set (Fin N → ℝ)) (sh : S.Nonempty) (hu : ∀ x∈S, energy x≤1) {D : ℝ} (hD : 0≤D) :
    |(∫ z, worstLoss S D (readBoard z) ∂law ν N N)-(∫ z, worstLoss S D (readBoard z) ∂law μ N N)| ≤
      3*N*sqrt (∫ w : ℝ×ℝ, (w.1-w.2)^2 ∂P) := by
  let Δ := fun w : ℝ×ℝ => w.1-w.2
  have md : Measurable Δ := measurable_fst.sub measurable_snd
  let ξ := P.map Δ
  letI : IsProbabilityMeasure ξ := isProbabilityMeasure_map md.aemeasurable
  have hL : MemLp id 2 ξ := (memLp_map_measure_iff measurable_id.aestronglyMeasurable md.aemeasurable).2 hd
  have hy2 : MemLp (fun w : ℝ×ℝ => w.2) 2 P :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 h₂).comp_measurePreserving hy
  have hyi := hy2.integrable (by norm_num)
  have hxi : Integrable (fun w : ℝ×ℝ => w.1) P :=
    (hd.integrable (by norm_num) |>.add hyi).congr (.of_forall fun w => sub_add_cancel ..)
  have center : (∫ x : ℝ,x ∂ξ)=0 := by
    change (∫ x, id x ∂P.map Δ)=0
    rw [integral_map md.aemeasurable measurable_id.aestronglyMeasurable]
    change (∫ w : ℝ×ℝ,w.1-w.2 ∂P)=0
    rw [integral_sub hxi hyi]
    have a := PayoffLaws.mean_zero ν sν
    have b := PayoffLaws.mean_zero μ sμ
    change (∫ x, id x ∂ν)=0 at a
    change (∫ x, id x ∂μ)=0 at b
    rw [←hx.map_eq,integral_map measurable_fst.aemeasurable measurable_id.aestronglyMeasurable] at a
    rw [←hy.map_eq,integral_map measurable_snd.aemeasurable measurable_id.aestronglyMeasurable] at b
    simpa only [id_eq] using sub_eq_zero.mpr (a.trans b.symm)
  apply FiniteVarianceApproximation.coupled_worstLoss P Prod.fst Prod.snd ν μ ξ hx hy ⟨md,rfl⟩
    hL center (sqrt_nonneg _) _ N S sh hu hD
  rw [sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact le_of_eq (integral_map md.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable)

theorem exponential (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2)
    (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    (sν : ∀ n, MeasurePreserving (fun x : ℝ => -x) (ν n) (ν n))
    (P : ℕ → Measure (ℝ×ℝ)) [∀ n, IsProbabilityMeasure (P n)]
    (hx : ∀ n, MeasurePreserving Prod.fst (P n) (ν n)) (hy : ∀ n, MeasurePreserving Prod.snd (P n) μ)
    (hD : ∀ n, MemLp (fun w : ℝ×ℝ => w.1-w.2) 2 (P n))
    (hcost : Tendsto (fun n => ∫ w : ℝ×ℝ, (w.1-w.2)^2 ∂P n) atTop (𝓝 0)) :
    ∀ η>0, ∃ g>0, ∃ c>0, ∀ᶠ n : ℕ in atTop,
      (law (ν n) (n+1) (n+1)).real (bad n η g) ≤ exp (-c*(n+1)) := by
  intro η hη
  obtain ⟨b,hb,δ,hδ,c,hc,C,_,r⟩ := of_exclusion μ sym (FiniteVarianceGeometry.exclusion μ sym h₂ σ hσ var) η hη
  let g := δ*b/8
  have hg : 0<g := by dsimp [g]; positivity
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have v := (tendsto_exp_neg_atTop_nhds_zero.comp (grow.const_mul_atTop hc)).const_mul C
  have z : Tendsto (fun n : ℕ => C*exp (-c*(n+1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_succ,neg_mul,mul_zero] using v
  have t := hcost.sqrt
  rw [sqrt_zero] at t
  refine ⟨g,hg,g^2/(2*b^2),by positivity,?_⟩
  filter_upwards [r,z.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    t.eventually_lt_const (show 0<g/3 by positivity)] with n hn hsmall hdiff
  let N := n+1
  by_cases sh : (directions n η).Nonempty
  · have lo := mean μ hb hδ sh (hn.trans hsmall.le)
    have tr := transfer μ (ν n) sym (sν n) h₂ (P n) (hx n) (hy n) (hD n)
      N (directions n η) sh (fun x h => h.2.1.le) hb.le
    have err := mul_le_mul_of_nonneg_left hdiff.le (show 0≤3*(N:ℝ) by positivity)
    have H : (N:ℝ)*(g+g) ≤ ∫ z, worstLoss (directions n η) b (readBoard z) ∂law (ν n) N N := by
      have cf : (δ*(N:ℝ))*b/2=4*((N:ℝ)*g) := by dsimp [g]; ring
      rw [cf] at lo
      linarith only [lo,(abs_le.mp tr).1,err,mul_nonneg (Nat.cast_nonneg N) hg.le]
    have eq : bad n η g = {z | ∃ x∈directions n η, ∀ i, rowPay (readBoard z) x i≤g} := by
      ext z; simp only [bad,directions,Set.mem_setOf_eq,and_assoc]
    rw [eq]
    apply (small_prob (ν n) (Nat.succ_pos n) (directions n η) g b hg hb sh H).trans_eq
    congr 1; dsimp [N]; push_cast; ring
  · have e : bad n η g=∅ := Set.not_nonempty_iff_eq_empty.mp
        (fun ⟨_,x,h,u,s,_⟩ => sh ⟨x,h,u,s⟩)
    rw [e,measureReal_empty]
    exact (exp_pos _).le

theorem rare (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2)
    (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    (sν : ∀ n, MeasurePreserving (fun x : ℝ => -x) (ν n) (ν n))
    (P : ℕ → Measure (ℝ×ℝ)) [∀ n, IsProbabilityMeasure (P n)]
    (hx : ∀ n, MeasurePreserving Prod.fst (P n) (ν n)) (hy : ∀ n, MeasurePreserving Prod.snd (P n) μ)
    (hD : ∀ n, MemLp (fun w : ℝ×ℝ => w.1-w.2) 2 (P n))
    (hcost : Tendsto (fun n => ∫ w : ℝ×ℝ, (w.1-w.2)^2 ∂P n) atTop (𝓝 0)) :
    ∀ η>0, ∃ b>0, Tendsto (fun n : ℕ => (law (ν n) (n+1) (n+1)).real (bad n η b)) atTop (𝓝 0) := by
  intro η hη
  obtain ⟨b,hb,c,hc,r⟩ := exponential μ sym h₂ σ hσ var ν sν P hx hy hD hcost η hη
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine ⟨b,hb,squeeze_zero' (.of_forall fun _ => measureReal_nonneg) r ?_⟩
  simpa only [Function.comp_def,Nat.cast_succ,neg_mul] using tendsto_exp_neg_atTop_nhds_zero.comp (grow.const_mul_atTop hc)

end GameUniqueness.TriangularGeometry
