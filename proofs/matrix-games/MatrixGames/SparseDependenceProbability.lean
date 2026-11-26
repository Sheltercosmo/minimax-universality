import MatrixGames.AtomicNullVectorRectangles
import MatrixGames.HyperplaneCollisionBound
import MatrixGames.AtomicScreenRecovery

/-! Sparse row dependence can be detected by exposing a basis of the
restricted columns. Every remaining independent column then hits a
fixed hyperplane through the origin. -/
namespace GameUniqueness.MixedSharpSparse
open MeasureTheory Set Finset AtomicBridge MixedSharpBlock
open scoped BigOperators ENNReal Classical

private def event {N : ℕ} (I J : Finset (Fin N)) : Set (Board N) :=
  {A | (∃ q : I → ℝ, q ≠ 0 ∧ ∀ j : J, rowDot (fun i : I => A i j) q = 0) ∧
    ∀ j : Fin N, (fun i : I => A i j) ∈ screenSpace I J A}

private theorem choose_columns {N : ℕ} (I : Finset (Fin N)) (A : Board N)
    (dep : ¬ LinearIndependent ℝ (fun i : I => A i.val)) :
    ∃ J : Finset (Fin N), J.card ≤ I.card ∧ A ∈ event I J := by
  classical
  obtain ⟨q,relation,i₀,nonzero⟩ : ∃ q : I → ℝ, (∑ i, q i • A i.val)=0 ∧ ∃ i, q i ≠ 0 := by
    by_contra! h
    exact dep (Fintype.linearIndependent_iff.mpr h)
  let F := fun j : Fin N => fun i : I => A i j
  obtain ⟨κ,e,hi,sp,ind⟩ := exists_linearIndependent' ℝ F
  letI := Finite.of_injective e hi
  letI := Fintype.ofFinite κ
  let f : κ ↪ Fin N := ⟨e,hi⟩
  let J := univ.map f
  refine ⟨J,by simpa [J,Module.finrank_pi] using ind.fintype_card_le_finrank,⟨?_,?_⟩⟩
  · refine ⟨q,fun hz => nonzero (by simp [hz]),fun j => ?_⟩
    have h := congrFun relation j.val
    simpa [rowDot,Finset.sum_apply,Pi.smul_apply,mul_comm] using h
  · intro j
    have contain : Submodule.span ℝ (range (F ∘ e)) ≤ screenSpace I J A := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact Submodule.subset_span (mem_range_self (f := fun j : J => fun i : I => A i j)
        (⟨f k,mem_map.mpr ⟨k,mem_univ _,rfl⟩⟩ : J))
    rw [sp] at contain
    exact contain (Submodule.subset_span (mem_range_self (f := F) j))

set_option maxHeartbeats 1200000 in
private theorem event_le {N : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℝ≥0∞) (I J : Finset (Fin N))
    (hp : ∀ q : I→ℝ, q ≠ 0 → (Measure.pi fun _ : I => μ) {r | rowDot r q=0} ≤ a) :
    iidColumns μ N (event I J) ≤ a^(N-J.card) := by
  classical
  let U := Fin N
  let O := {j : U // j ∉ J}
  let ν := Measure.pi fun _ : U => μ
  let X := J → U → ℝ
  let Y := O → U → ℝ
  let L := Measure.pi fun _ : J => ν
  let M := Measure.pi fun _ : O => ν
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : U => U → ℝ) (fun j => j ∈ J)
  haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  haveI : IsProbabilityMeasure L := ⟨by simp [L,Measure.pi_univ]⟩
  haveI : IsProbabilityMeasure M := ⟨by simp [M,Measure.pi_univ]⟩
  have pe : MeasurePreserving e (iidColumns μ N) (L.prod M) := by
    dsimp only [e,L,M,iidColumns,ν,O,U]
    convert measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin N => Measure.pi fun _ : Fin N => μ) (fun j => j ∈ J) using 1
    congr 2
    apply Subsingleton.elim
  let f := fun (A : Board N) => e (fun j i => A i j)
  have pf : MeasurePreserving f (iidColumns μ N) (L.prod M) := pe.comp (iidColumns_transpose μ N)
  let W (x : X) := Submodule.span ℝ (range (fun k : J => fun i : I => x k i))
  let S (x : X) := {r : U → ℝ | (fun i : I => r i) ∈ W x}
  let H : Set (X × (U → ℝ)) := {z | z.2 ∈ S z.1}
  have hm : MeasurableSet H := by
    change MeasurableSet ((fun z : X × (U → ℝ) =>
      ((fun k : J => fun i : I => z.1 k i),fun i : I => z.2 i)) ⁻¹'
      {z | z.2 ∈ Submodule.span ℝ (range z.1)})
    exact span_event_meas.preimage (by dsimp [X]; fun_prop)
  let G : Set (X × Y) := {z | ν (S z.1) ≤ a ∧ ∀ o : O, z.2 o ∈ S z.1}
  have hG : MeasurableSet G := by
    apply MeasurableSet.inter (measurableSet_le ((measurable_measure_prodMk_left hm).comp measurable_fst) measurable_const)
    change MeasurableSet {z : X × Y | ∀ o : O, z.2 o ∈ S z.1}
    rw [setOf_forall]
    apply MeasurableSet.iInter
    intro o
    exact hm.preimage (measurable_fst.prodMk ((measurable_pi_apply o).comp measurable_snd))
  have cond (x : X) : M (Prod.mk x ⁻¹' G) ≤ a^(N-J.card) := by
    by_cases size : ν (S x) ≤ a
    · have eqn : Prod.mk x ⁻¹' G = Set.univ.pi (fun _ : O => S x) := by
        ext y
        change (ν (S x) ≤ a ∧ ∀ o : O, y o ∈ S x) ↔ ∀ o ∈ (Set.univ : Set O), y o ∈ S x
        simp [size]
      rw [eqn,show M=Measure.pi (fun _ : O => ν) from rfl,Measure.pi_pi]
      simpa [O,U,Fintype.card_subtype_compl] using pow_le_pow_left' size (Fintype.card O)
    · have eqn : Prod.mk x ⁻¹' G = ∅ := Set.not_nonempty_iff_eq_empty.mp (fun ⟨_,hy⟩ => size hy.1)
      simp [eqn]
  have incl : event I J ⊆ f ⁻¹' G := by
    rintro A ⟨⟨q,hq,zero⟩,all⟩
    let x := (f A).1
    change ν (S x) ≤ a ∧ _
    refine ⟨?_,fun o => all o.val⟩
    let ι : I ↪ U := ⟨Subtype.val,Subtype.val_injective⟩
    have pI := TieRates.iid_restrict μ ι
    have hs : ν (S x) = (Measure.pi fun _ : I => μ) (W x : Set (I → ℝ)) :=
      pI.measure_preimage (W x).closed_of_finiteDimensional.measurableSet.nullMeasurableSet
    rw [hs]
    exact (measure_mono (t:={r | rowDot r q=0}) (fun _ h => span_zero zero h)).trans (hp q hq)
  apply (measure_mono incl).trans
  rw [pf.measure_preimage hG.nullMeasurableSet,Measure.prod_apply hG]
  exact (lintegral_mono cond).trans (by rw [lintegral_const,measure_univ,mul_one])

theorem of_hyperplane (μ : Measure ℝ) [IsProbabilityMeasure μ] (N K : ℕ)
    (a : ℝ≥0∞) (ha : a ≤ 1) (hp : ∀ (I : Finset (Fin N)) (q : I → ℝ), q ≠ 0 →
      (Measure.pi fun _ : I => μ) {r | rowDot r q=0} ≤ a) :
    iidColumns μ N (sparse N K) ≤ ((maskBall (∅ : Finset (Fin N)) K).card:ℝ≥0∞)^2*a^(N-K) := by
  let B := maskBall (∅ : Finset (Fin N)) K
  have mem (I : Finset (Fin N)) : I ∈ B ↔ I.card ≤ K := by
    simp [B,maskBall,show symmDiff I ∅ = I from symmDiff_bot I]
  have cover : sparse N K ⊆ ⋃ p ∈ B ×ˢ B, event p.1 p.2 := by
    rintro A ⟨I,hi,dep⟩
    obtain ⟨J,c,good⟩ := choose_columns I A dep
    exact mem_iUnion₂.mpr ⟨(I,J),mem_product.mpr ⟨hi,(mem J).mpr (c.trans ((mem I).mp hi))⟩,good⟩
  apply (measure_mono cover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _p ∈ B ×ˢ B, a^(N-K) := by
      apply sum_le_sum
      intro p h
      exact (event_le μ a p.1 p.2 (hp p.1)).trans
        (pow_le_pow_right_of_le_one' ha (Nat.sub_le_sub_left ((mem p.2).mp (mem_product.mp h).2) _))
    _ = _ := by simp [B,nsmul_eq_mul,pow_two,mul_assoc]

/-- There is no restriction on the law or on the two mask sizes. -/
theorem bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (N K : ℕ) :
    (iidColumns μ N).real (sparse N K) ≤ ((maskBall (∅ : Finset (Fin N)) K).card:ℝ)^2*
      (SharpTieLower.base μ)^(N-K) := by
  let b := SharpTieLower.base μ
  have hb : 0≤b := (measureReal_nonneg (μ:=μ) (s:={0})).trans (le_max_left ..)
  have hb' : b≤1 := max_le measureReal_le_one measureReal_le_one
  have h := of_hyperplane μ N K (ENNReal.ofReal b)
    (by simpa only [←ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hb')
    (fun I q hq => by
      rw [←ENNReal.ofReal_toReal (measure_ne_top (Measure.pi fun _ : I => μ) _)]
      exact ENNReal.ofReal_le_ofReal (MixedSharpProjection.hyperplane μ q hq))
  have hf : ((maskBall (∅ : Finset (Fin N)) K).card : ℝ≥0∞)^2*(ENNReal.ofReal b)^(N-K) ≠ ∞ := by
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hb] using ENNReal.toReal_mono hf h

end GameUniqueness.MixedSharpSparse
