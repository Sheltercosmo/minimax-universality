import MatrixGames.SingularityToTieLowerBound

/-! An injective graph under two iid draws has mass at most the collision
probability. The countable reduction applies equally to mixed measures. -/
namespace GameUniqueness.CollisionGraph
open MeasureTheory Real Set Finset AtomicBridge SharpTieLower
open scoped ENNReal BigOperators

private theorem diagonal_sum {I : Type*} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : I → ℝ) (hf : Function.Injective f) (s : Finset I) :
    ∑ i∈s, (μ.real {f i})^2 ≤ collision μ := by
  classical
  let E := fun i => ({f i}:Set ℝ) ×ˢ ({f i}:Set ℝ)
  have hd : PairwiseDisjoint (↑s) E := by
    intro a _ b _ h
    apply Set.disjoint_left.mpr
    intro w hw h'
    exact h (hf (hw.1.symm.trans h'.1))
  have hm (i : I) : MeasurableSet (E i) := (measurableSet_singleton _).prod (measurableSet_singleton _)
  have eqn (i : I) : (μ.prod μ).real (E i)=(μ.real {f i})^2 := by
    simp only [E,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,pow_two]
  have sub : (⋃ i∈s, E i) ⊆ {w : ℝ×ℝ | w.1=w.2} := by
    rintro w hw
    obtain ⟨i,_,ha⟩ := Set.mem_iUnion₂.mp hw
    exact ha.1.trans ha.2.symm
  have b := measureReal_mono (μ:=μ.prod μ) sub
  rw [measureReal_biUnion_finset hd (fun i _ => hm i) (fun i _ => measure_ne_top (μ.prod μ) (E i))] at b
  simpa only [eqn] using b

theorem graph (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ) (hm : Measurable f)
    (hf : Function.Injective f) :
    (μ.prod μ) {w : ℝ×ℝ | w.2=f w.1} ≤ (μ.prod μ) {w : ℝ×ℝ | w.1=w.2} := by
  classical
  let S := f ⁻¹' atomSet μ
  letI : Countable S := ((atomSet_countable μ).preimage hf).to_subtype
  let E := fun i : S => ({(i:ℝ)}:Set ℝ) ×ˢ ({f i}:Set ℝ)
  let Q := μ.prod μ
  let G := {w : ℝ×ℝ | w.2=f w.1}
  let B := G ∩ Prod.fst ⁻¹' Sᶜ
  have gm : MeasurableSet G := measurableSet_eq_fun measurable_snd (hm.comp measurable_fst)
  have sm : MeasurableSet S := hm (atomSet_countable μ).measurableSet
  have zero : Q B=0 := by
    rw [show Q=μ.prod μ from rfl, Measure.prod_apply (gm.inter (sm.compl.preimage measurable_fst))]
    apply le_antisymm _ (zero_le _)
    apply (le_of_eq (lintegral_congr (g:=fun _ => (0:ℝ≥0∞)) (fun x => ?_))).trans (by simp)
    by_cases h : x∈S
    · have eq : Prod.mk x ⁻¹' B=∅ := Set.not_nonempty_iff_eq_empty.mp (fun ⟨_,p⟩ => p.2 h)
      change μ (Prod.mk x ⁻¹' B)=0
      rw [eq,measure_empty]
    · have no : μ {f x}=0 := nonpos_iff_eq_zero.mp (not_lt.mp h)
      exact le_antisymm ((measure_mono (t:={f x}) (fun _ hy => hy.1)).trans no.le) (zero_le _)
  have incl : G⊆ B ∪ ⋃ i : S,E i := by
    intro w hw
    by_cases u : w.1∈S
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨w.1,u⟩,rfl,hw⟩)
    · exact Or.inl ⟨hw,u⟩
  have bd := (measure_mono (μ:=Q) incl).trans (measure_union_le _ _)
  rw [zero,zero_add] at bd
  apply (bd.trans (measure_iUnion_le E)).trans
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  apply (ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top Q _) (measure_ne_top _ _)).mp
  rw [ENNReal.toReal_sum (fun i _ => measure_ne_top Q (E i))]
  simp only [Q,E,Measure.prod_prod,ENNReal.toReal_mul]
  change ∑ i∈s, μ.real {(i:ℝ)}*μ.real {f i} ≤ collision μ
  have lo := diagonal_sum μ (fun i : S => (i:ℝ)) Subtype.val_injective s
  have hi := diagonal_sum μ (fun i : S => f i) (hf.comp Subtype.val_injective) s
  have cs := Finset.sum_le_sum (s:=s) (fun i _ =>
    (show 2*(μ.real {(i:ℝ)}*μ.real {f i})≤(μ.real {(i:ℝ)})^2+(μ.real {f i})^2 by
      nlinarith only [sq_nonneg (μ.real {(i:ℝ)}-μ.real {f i})]))
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at cs
  linarith only [cs,lo,hi]

end GameUniqueness.CollisionGraph
