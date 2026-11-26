import MatrixGames.MixedLawSingularityAndTieRates

/-! A finite-size bound for singularity. Outside a prescribed measurable
set each individual entry has atom mass at most η. Two large null supports
force either a rectangle in the prescribed set or an exceptional pivot. -/
namespace GameUniqueness.SmallAtoms
open MeasureTheory Set Finset AtomicBridge MixedSharpBlock
open scoped BigOperators Classical ENNReal

def heavy (μ : Measure ℝ) (η : ℝ) : Set ℝ := {x | η < μ.real {x}}

theorem measurable_heavy (μ : Measure ℝ) [IsProbabilityMeasure μ] {η : ℝ} (hη : 0≤η) :
    MeasurableSet (heavy μ η) := by
  apply Set.Countable.measurableSet
  apply (atomSet_countable μ).mono
  intro x hx
  exact ENNReal.toReal_pos_iff.mp (hη.trans_lt hx) |>.1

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

private theorem rare_hit_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ}
    (B : Set ℝ) (hB : MeasurableSet B) (η : ℝ≥0∞) (hs : ∀ x∉B, μ {x} ≤ η)
    (q : Fin (n+1) → ℝ) (v : ℝ) (i : Fin (n+1)) (hi : q i ≠ 0) :
    (Measure.pi fun _ : Fin (n+1) => μ)
      {r | rowDot r q = v ∧ r i ∉ B} ≤ η := by
  let b := fun d : Fin n → ℝ => ∑ j, d j * q (i.succAbove j)
  let E : Set ((Fin n → ℝ) × ℝ) := {z | z.2 * q i + b z.1 = v ∧ z.2 ∉ B}
  have hm : MeasurableSet E := by
    apply MeasurableSet.inter _ (hB.compl.preimage measurable_snd)
    apply measurableSet_eq_fun _ measurable_const
    dsimp [b]
    fun_prop
  have hzero : ((Measure.pi fun _ : Fin n => μ).prod μ) E ≤ η := by
    apply fresh_test_le _ _ hm
    intro d
    let t := (v-b d)/q i
    have subset : Prod.mk d ⁻¹' E ⊆ {t} ∩ (B)ᶜ := by
      intro x hx
      change x * q i + b d = v ∧ x ∉ B at hx
      exact ⟨(eq_div_iff hi).mpr (by linarith [hx.1]),hx.2⟩
    apply (measure_mono subset).trans
    by_cases ht : t ∈ B
    · have hdis : ({t} ∩ (B)ᶜ : Set ℝ) = ∅ := by
        ext x
        simp only [mem_inter_iff,mem_singleton_iff,mem_compl_iff,mem_empty_iff_false,iff_false]
        rintro ⟨rfl,hn⟩
        exact hn ht
      simp [hdis]
    · exact (measure_mono inter_subset_left).trans (hs t ht)
  let f := fun r : Fin (n+1) → ℝ => (fun j : Fin n => r (i.succAbove j), r i)
  have heq : {r | rowDot r q = v ∧ r i ∉ B} = f ⁻¹' E := by
    ext r
    change ((∑ j, r j * q j) = v ∧ _) ↔ (r i * q i + ∑ j, r (i.succAbove j) * q (i.succAbove j) = v ∧ _)
    rw [Fin.sum_univ_succAbove (fun j => r j * q j) i]
  rw [heq,(iid_delete_chart μ i).measure_preimage hm.nullMeasurableSet]
  exact hzero

private def blocks (B : Set ℝ) (N L : ℕ) : Set (Fin N → Fin N → ℝ) :=
  {A | ∃ I J : Finset (Fin N), L ≤ I.card*J.card ∧ ∀ i ∈ I, ∀ j ∈ J, A i j ∈ B}

/-- Uniform bound for existence of an all-atomic rectangular subarray.
Each of the two index masks costs at most 2^N. -/
private theorem blocks_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (B : Set ℝ) (N L : ℕ) :
    iidColumns μ N (blocks B N L) ≤ (4:ℝ≥0∞)^N*((μ B))^L := by
  let U := Fin N
  let ν := Measure.pi fun _ : U => μ
  let D (J : Finset U) := Set.univ.pi (fun j => if j ∈ J then B else Set.univ)
  let E (I J : Finset U) := Set.univ.pi (fun i => if i ∈ I then D J else Set.univ)
  have mass₁ (J : Finset U) : ν (D J) = (μ B) ^ J.card := by
    change (Measure.pi fun _ : U => μ) (Set.univ.pi _) = _
    rw [Measure.pi_pi]
    simp only [apply_ite μ,measure_univ,← prod_filter]
    simp [atomMass]
  have mass₂ (I J : Finset U) : iidColumns μ N (E I J) = (μ B)^(I.card*J.card) := by
    change (Measure.pi fun _ : U => ν) (Set.univ.pi _) = _
    rw [Measure.pi_pi]
    simp only [apply_ite ν,measure_univ,mass₁,← prod_filter]
    simp [← pow_mul,Nat.mul_comm]
  let G (k : Finset U × Finset U) := if L ≤ k.1.card*k.2.card then E k.1 k.2 else ∅
  have hb (k : Finset U × Finset U) : iidColumns μ N (G k) ≤ (μ B)^L := by
    by_cases hk : L ≤ k.1.card*k.2.card
    · simpa only [G,if_pos hk,mass₂] using pow_le_pow_right_of_le_one' (show μ B ≤ 1 from prob_le_one) hk
    · simp [G,hk]
  have cov : blocks B N L ⊆ ⋃ k : Finset U × Finset U, G k := by
    rintro A ⟨I,J,h,hA⟩
    refine mem_iUnion.mpr ⟨(I,J),?_⟩
    simp only [G,if_pos h]
    intro i _
    change A i ∈ (if i ∈ I then D J else Set.univ)
    by_cases hi : i ∈ I
    · rw [if_pos hi]
      intro j _
      by_cases hj : j ∈ J
      · simpa [hj] using hA i hi j hj
      · simp [hj]
    · simp [hi]
  apply (measure_mono cov).trans ((measure_iUnion_le G).trans ((ENNReal.tsum_le_tsum hb).trans_eq _))
  rw [tsum_fintype]
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_finset,
    Fintype.card_fin,U,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [←mul_pow]
  norm_num


/-- Every witness of a rare pivot belongs to a measurable event controlled
by its conditional mass. This avoids selecting either null vector. -/
private theorem pivot_cover (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ)
    (B : Set ℝ) (hB : MeasurableSet B) (η : ℝ≥0∞) (hs : ∀ x∉B, μ {x} ≤ η)
    (i j : Fin (n+1)) : ∃ F : Set (Board (n+1)), iidColumns μ (n+1) F ≤ η ∧
    ∀ A (v : Fin (n+1)→ℝ), A i ∈ Submodule.span ℝ (range (omitRow i A)) →
      (∀ l,rowDot (A l) v=0) → v j≠0 → A i j∉B → A∈F := by
  let R := Fin (n+1)→ℝ
  let D := Fin n→R
  let ν := Measure.pi fun _ : Fin (n+1) => μ
  let ρ := Measure.pi fun _ : Fin n => ν
  letI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  letI : IsProbabilityMeasure ρ := ⟨by simp [ρ,Measure.pi_univ]⟩
  let E : Set (D × R) := {z | z.2 ∈ Submodule.span ℝ (range z.1) ∧ z.2 j∉B}
  have hm : MeasurableSet E := span_event_meas.inter
    (hB.compl.preimage ((measurable_pi_apply j).comp measurable_snd))
  let bad : Set (D × R) := {z | ν (Prod.mk z.1 ⁻¹' E) ≤ η} ∩ E
  have hb : MeasurableSet bad :=
    (measurableSet_le ((measurable_measure_prodMk_left hm).comp measurable_fst) measurable_const).inter hm
  have hz : (ρ.prod ν) bad ≤ η := by
    apply fresh_test_le _ _ hb
    intro d
    by_cases h : ν (Prod.mk d ⁻¹' E) ≤ η
    · exact (measure_mono (fun _ hx => hx.2)).trans h
    · have he : Prod.mk d ⁻¹' bad = ∅ := Set.not_nonempty_iff_eq_empty.mp fun ⟨_,hr⟩ => h hr.1
      simp [he]
  let chart := fun A : Board (n+1) => (omitRow i A,A i)
  have mp : MeasurePreserving chart (iidColumns μ (n+1)) (ρ.prod ν) := iid_delete_chart ν i
  refine ⟨chart ⁻¹' bad, (mp.measure_preimage hb.nullMeasurableSet).le.trans hz,?_⟩
  intro A v hr hv hj small
  refine ⟨?_,hr,small⟩
  apply (measure_mono (t:={r | rowDot r v=0 ∧ r j∉B}) _).trans (rare_hit_le μ B hB η hs v 0 j hj)
  intro r hh
  exact ⟨span_zero (fun l => hv (i.succAbove l)) hh.1,hh.2⟩

theorem finite_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ} (hN : 0<N) (K : ℕ)
    (B : Set ℝ) (hB : MeasurableSet B) (η : ℝ) (hη : 0≤η) (hs : ∀ x∉B, μ.real {x} ≤ η) :
    (iidColumns μ N).real (TieRates.singular N) ≤
      2*(((maskBall (∅ : Finset (Fin N)) K).card:ℝ)^2*(SharpTieLower.base μ)^(N-K)) +
      4^N*(μ.real B)^(K*K) + (N:ℝ)^2*η := by
  classical
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let N := n+1
  let P := iidColumns μ N
  letI : IsProbabilityMeasure P := ⟨by simp [P,iidColumns,Measure.pi_univ]⟩
  let S := sparse N K
  let T := fun A : Board N => Matrix.transpose A
  have hs' (x) (hx : x∉B) : μ {x} ≤ ENNReal.ofReal η := by
    rw [←ENNReal.ofReal_toReal (measure_ne_top μ {x})]
    exact ENNReal.ofReal_le_ofReal (hs x hx)
  choose E hE cover using pivot_cover μ n B hB (ENNReal.ofReal η) hs'
  let bad := ⋃ t : Fin N × Fin N, E t.1 t.2
  have bm : P bad ≤ (N:ℝ≥0∞)^2 * ENNReal.ofReal η := by
    apply (measure_iUnion_le (μ:=P) (fun t : Fin N × Fin N => E t.1 t.2)).trans
    apply (ENNReal.tsum_le_tsum (fun t : Fin N × Fin N => hE t.1 t.2)).trans_eq
    simp [tsum_fintype,nsmul_eq_mul, pow_two]
  have br : P.real bad ≤ (N:ℝ)^2*η := by
    simpa [measureReal_def, ENNReal.toReal_mul,ENNReal.toReal_pow, ENNReal.toReal_ofReal hη] using
      (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) ENNReal.ofReal_ne_top) bm)
  have incl : TieRates.singular N ⊆ (S ∪ T ⁻¹' S ∪ blocks B N (K*K)) ∪ bad := by
    intro A h
    by_cases rare : A ∈ bad
    · exact Or.inr rare
    apply Or.inl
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
    refine Or.inr ⟨nzSupport u,nzSupport v,Nat.mul_le_mul su sv,?_⟩
    intro i hi j hj
    by_contra outside
    apply rare
    exact mem_iUnion.mpr ⟨(i,j),cover i j A v (relation_in_span A u ur i (mem_filter.mp hi).2)
      dots (mem_filter.mp hj).2 outside⟩
  have h₂ : P.real (T ⁻¹' S) = P.real S := congrArg ENNReal.toReal
    ((iidColumns_transpose μ N).measure_preimage (sparse_measurable N K).nullMeasurableSet)
  have h₃ : P.real (blocks B N (K*K)) ≤ (4:ℝ)^N*(μ.real B)^(K*K) := by
    simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num : (4:ℝ≥0∞)≠⊤))
        (ENNReal.pow_ne_top (measure_ne_top μ B))) (blocks_le μ B N (K*K))
  calc
    _ ≤ P.real ((S ∪ T ⁻¹' S ∪ blocks B N (K*K)) ∪ bad) := measureReal_mono incl
    _ ≤ ((P.real S+P.real (T ⁻¹' S))+P.real (blocks B N (K*K))) + P.real bad :=
      (measureReal_union_le _ _).trans (add_le_add_right ((measureReal_union_le _ _).trans
        (add_le_add_right (measureReal_union_le _ _) _)) _)
    _ ≤ _ := by
      rw [h₂,←two_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (MixedSharpSparse.bound μ N K) (by norm_num)) h₃) br

end GameUniqueness.SmallAtoms
