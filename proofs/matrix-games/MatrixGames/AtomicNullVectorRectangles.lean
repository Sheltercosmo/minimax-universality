import MatrixGames.AtomicCircuitSizeBounds
import MatrixGames.FairSignTieLowerRate

/-! The supports of a left and a right null vector delimit an all-atomic
rectangle, almost surely. This works at every rank deficiency. -/
namespace GameUniqueness.MixedSharpBlock
open MeasureTheory Set Finset AtomicBridge
open scoped BigOperators Classical ENNReal

abbrev Board (N : ℕ) := Fin N → Fin N → ℝ

private theorem relation_in_span {n : ℕ} (A : Board (n+1)) (u : Fin (n+1) → ℝ)
    (h : ∑ i, u i • A i = 0) (i : Fin (n+1)) (hi : u i≠0) :
    A i ∈ Submodule.span ℝ (range (omitRow i A)) := by
  let W := Submodule.span ℝ (range (omitRow i A))
  apply (Submodule.smul_mem_iff W hi).mp
  rw [Fin.sum_univ_succAbove (fun j => u j • A j) i] at h
  rw [show u i • A i = -(∑ j, u (i.succAbove j) • A (i.succAbove j)) by
    rw [eq_neg_iff_add_eq_zero]; exact h]
  apply W.neg_mem
  exact W.sum_mem fun j _ => W.smul_mem _ (Submodule.subset_span (mem_range_self (f:=omitRow i A) j))

private theorem atomic_at (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (i j : Fin (n+1)) :
    ∀ᵐ A ∂iidColumns μ (n+1), ∀ v : Fin (n+1)→ℝ,
      A i ∈ Submodule.span ℝ (range (omitRow i A)) → (∀ l,rowDot (A l) v=0) → v j≠0 →
      A i j∈atomSet μ := by
  classical
  let R := Fin (n+1)→ℝ
  let D := Fin n→R
  let ν := Measure.pi fun _ : Fin (n+1) => μ
  let ρ := Measure.pi fun _ : Fin n => ν
  letI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  letI : IsProbabilityMeasure ρ := ⟨by simp [ρ,Measure.pi_univ]⟩
  let E : Set (D × R) := {z | z.2 ∈ Submodule.span ℝ (range z.1) ∧ z.2 j∉atomSet μ}
  have hm : MeasurableSet E := span_event_meas.inter
    ((atomSet_countable μ).measurableSet.compl.preimage ((measurable_pi_apply j).comp measurable_snd))
  let bad : Set (D × R) := {z | ν (Prod.mk z.1 ⁻¹' E) ≤ 0} ∩ E
  have hb : MeasurableSet bad :=
    (measurableSet_le ((measurable_measure_prodMk_left hm).comp measurable_fst) measurable_const).inter hm
  have hz : (ρ.prod ν) bad = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply fresh_test_le _ _ hb
    intro B
    by_cases h : ν (Prod.mk B ⁻¹' E) ≤ 0
    · exact (measure_mono (fun _ hx => hx.2)).trans h
    · have he : Prod.mk B ⁻¹' bad = ∅ := Set.not_nonempty_iff_eq_empty.mp fun ⟨_,hr⟩ => h hr.1
      simp [he]
  let chart := fun A : Board (n+1) => (omitRow i A,A i)
  have mp : MeasurePreserving chart (iidColumns μ (n+1)) (ρ.prod ν) := iid_delete_chart ν i
  have hnone : ∀ᵐ A ∂iidColumns μ (n+1), chart A ∉ bad := by
    rw [ae_iff]
    simpa only [not_not] using (mp.measure_preimage hb.nullMeasurableSet).trans hz
  filter_upwards [hnone] with A hbad
  intro v hr hv hj
  by_contra diffuse
  apply hbad
  refine ⟨?_,hr,diffuse⟩
  apply (measure_mono (t:={r | rowDot r v=0 ∧ r j∉atomSet μ}) _).trans_eq (diffuse_hit_null μ v 0 j hj)
  intro r hh
  exact ⟨span_zero (fun l => hv (i.succAbove l)) hh.1,hh.2⟩

theorem ae_atomic_cross (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    ∀ᵐ A ∂iidColumns μ (n+1), ∀ u v : Fin (n+1)→ℝ, (∑ i,u i • A i=0) →
      (∀ l,rowDot (A l) v=0) → ∀ i∈nzSupport u, ∀ j∈nzSupport v, A i j∈atomSet μ := by
  have h := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => atomic_at μ n i j
  filter_upwards [h] with A ha
  intro u v hu hv i hi j hj
  exact ha i j v (relation_in_span A u hu i (mem_filter.mp hi).2) hv (mem_filter.mp hj).2

/-- There is a linearly dependent set of at most K rows. -/
def sparse (N K : ℕ) : Set (Board N) :=
  {A | ∃ I ∈ maskBall (∅ : Finset (Fin N)) K, ¬LinearIndependent ℝ (fun i : I => A i.val)}

theorem sparse_measurable (N K : ℕ) : MeasurableSet (sparse N K) := by
  simp only [sparse,setOf_exists,setOf_and]
  apply MeasurableSet.iUnion
  intro I
  apply MeasurableSet.inter
  · by_cases h : I∈maskBall (∅ : Finset (Fin N)) K <;> simp [h]
  · exact (isOpen_setOf_linearIndependent (𝕜:=ℝ) (E:=Fin N→ℝ) (ι:=I)).measurableSet.compl.preimage
      (measurable_pi_lambda _ fun i => measurable_pi_apply i.val)

private theorem sparse_of_relation {N K : ℕ} {A : Board N} {u : Fin N→ℝ} (hu : u≠0)
    (h : ∑ i,u i • A i=0) (small : (nzSupport u).card ≤ K) : A∈sparse N K := by
  let S := nzSupport u
  refine ⟨S,?_,?_⟩
  · simpa [maskBall,show symmDiff S ∅ = S from symmDiff_bot S] using small
  · intro li
    have he : ∑ j : S, u j • A j = 0 := by
      rw [←Finset.sum_subtype S (p:=fun i => i∈S) (fun _ => Iff.rfl) (fun i => u i • A i)]
      rw [Finset.sum_subset (Finset.subset_univ S) (f:=fun i => u i • A i) (by
        intro i _ hi
        have hz : u i=0 := by simpa [S,nzSupport] using hi
        simp [hz])]
      exact h
    have all := Fintype.linearIndependent_iff.mp li (fun j => u j) he
    apply hu
    funext i
    by_cases h : u i=0
    · exact h
    · exact all ⟨i,Finset.mem_filter.mpr ⟨mem_univ _,h⟩⟩

private theorem exists_null {N : ℕ} {A : Board N} (h : A∈TieRates.singular N) :
    ∃ u : Fin N→ℝ, u≠0 ∧ ∑ i,u i • A i=0 := by
  have dep : ¬LinearIndependent ℝ A := by
    intro li
    exact ((Matrix.isUnit_iff_isUnit_det (A : Matrix _ _ ℝ)).mp (Matrix.linearIndependent_rows_iff_isUnit.mp li)).ne_zero h
  by_contra! hnone
  apply dep (Fintype.linearIndependent_iff.mpr ?_)
  intro u hu i
  by_contra hi
  exact hnone u (fun hz => hi (by simp [hz])) hu

theorem singular_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ} (hN : 0<N) (K : ℕ) :
    (iidColumns μ N).real (TieRates.singular N) ≤ 2*(iidColumns μ N).real (sparse N K) +
      (4:ℝ)^N*(atomMass μ).toReal^(K*K) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let N := n+1
  let P := iidColumns μ N
  letI : IsProbabilityMeasure P := ⟨by simp [P,iidColumns,Measure.pi_univ]⟩
  let S := sparse N K
  let T := fun A : Board N => Matrix.transpose A
  have incl : ∀ᵐ A ∂P, A∈TieRates.singular N → A∈S ∪ T ⁻¹' S ∪ atomBlocks μ N (K*K) := by
    filter_upwards [ae_atomic_cross μ n] with A cross
    intro h
    by_cases row : A∈S
    · exact Or.inl (Or.inl row)
    by_cases col : T A∈S
    · exact Or.inl (Or.inr col)
    obtain ⟨u,hu,ur⟩ := exists_null h
    have tr : T A∈TieRates.singular N := (Matrix.det_transpose A).trans h
    obtain ⟨v,hv,vr⟩ := exists_null tr
    have su : K≤(nzSupport u).card := le_of_lt (lt_of_not_ge (fun small => row (sparse_of_relation hu ur small)))
    have sv : K≤(nzSupport v).card := le_of_lt (lt_of_not_ge (fun small => col (sparse_of_relation hv vr small)))
    have dots (l : Fin N) : rowDot (A l) v=0 := by
      have z := congrFun vr l
      simpa [rowDot,Finset.sum_apply,Pi.smul_apply,T,mul_comm] using z
    exact Or.inr ⟨nzSupport u,nzSupport v,Nat.mul_le_mul su sv,cross u v ur dots⟩
  have h₁ := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae incl)
  have h₂ : P.real (T ⁻¹' S) = P.real S := congrArg ENNReal.toReal ((iidColumns_transpose μ N).measure_preimage (sparse_measurable N K).nullMeasurableSet)
  have hmfin : atomMass μ ≠ ⊤ := measure_ne_top _ _
  have h₃ : P.real (atomBlocks μ N (K*K)) ≤ (4:ℝ)^N*(atomMass μ).toReal^(K*K) := by
    simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num : (4:ℝ≥0∞)≠⊤)) (ENNReal.pow_ne_top hmfin)) (atomBlocks_le μ N (K*K))
  change P.real (TieRates.singular N) ≤ 2*P.real S+_
  have h₄ := (measureReal_union_le (μ:=P) (S ∪ T ⁻¹' S) (atomBlocks μ N (K*K)))
  have h₅ := (measureReal_union_le (μ:=P) S (T ⁻¹' S))
  change P.real (TieRates.singular N) ≤ P.real (S ∪ T ⁻¹' S ∪ atomBlocks μ N (K*K)) at h₁
  exact h₁.trans (h₄.trans ((add_le_add h₅ h₃).trans (by rw [h₂,two_mul])))

end GameUniqueness.MixedSharpBlock
