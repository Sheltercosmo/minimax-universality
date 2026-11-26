import MatrixGames.CollisionGraph

/-! A homogeneous hyperplane with at least two active coordinates has iid
mass at most the collision probability. A coordinate hyperplane has mass p₀. -/
namespace GameUniqueness.MixedSharpProjection
open MeasureTheory Set Finset SharpTieLower
open scoped ENNReal BigOperators

private theorem two (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b t : ℝ) (ha : a≠0) (hb : b≠0) :
    (μ.prod μ) {w : ℝ×ℝ | w.1*a+w.2*b=t} ≤ (μ.prod μ) {w : ℝ×ℝ | w.1=w.2} := by
  let f := fun x : ℝ => (t-x*a)/b
  have mf : Measurable f := (measurable_const.sub (measurable_id.mul_const a)).div_const b
  have inj : Function.Injective f := by
    intro x y h
    have e := (div_left_inj' hb).mp h
    exact (mul_left_inj' ha).mp (sub_right_inj.mp e)
  apply (measure_mono _).trans (CollisionGraph.graph μ f mf inj)
  intro w h
  exact (eq_div_iff hb).mpr (by change w.1*a+w.2*b=t at h; linarith)

private theorem two_coords {I : Type*} [Fintype I] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w : I → ℝ) {i j : I} (neq : i≠j) (hi : w i≠0) (hj : w j≠0) :
    (Measure.pi fun _ : I => μ) {r | rowDot r w=0} ≤ (μ.prod μ) {z : ℝ×ℝ | z.1=z.2} := by
  classical
  let R := fun k : I => k≠i ∧ k≠j
  let U := {k : I // ¬R k}
  let i0 : U := ⟨i,fun h => h.1 rfl⟩
  let j0 : U := ⟨j,fun h => h.2 rfl⟩
  have dist : i0≠j0 := fun h => neq (congrArg Subtype.val h)
  let v : Fin 2 → U := ![i0,j0]
  have bij : Function.Bijective v := by
    constructor
    · intro x y eq; fin_cases x <;> fin_cases y <;> simp_all [v]
    · intro k
      by_cases h : k.val=i
      · exact ⟨0,Subtype.ext h.symm⟩
      · exact ⟨1,Subtype.ext (of_not_not (fun h' => k.property ⟨h,h'⟩)).symm⟩
  let e := Equiv.ofBijective v bij
  let L := Measure.pi fun _ : {k // R k} => μ
  let M := Measure.pi fun _ : U => μ
  letI : IsProbabilityMeasure L := by dsimp [L]; infer_instance
  letI : IsProbabilityMeasure M := by dsimp [M]; infer_instance
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ) R
  have sp : MeasurePreserving split (Measure.pi fun _ : I => μ) (L.prod M) := by
    dsimp only [split,L,M]
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : I => μ) R using 1 <;> congr 2 <;> apply Subsingleton.elim
  let tail := fun (x : {k // R k} → ℝ) => ∑ k, x k*w k.val
  let H := {z : ({k // R k} → ℝ) × (U → ℝ) | tail z.1+z.2 i0*w i+z.2 j0*w j=0}
  have hm : MeasurableSet H := by unfold H tail; apply measurableSet_eq_fun _ measurable_const; fun_prop
  have split_sum (r : I → ℝ) :
      (∑ k : U, r k.val*w k.val) = r i*w i+r j*w j := by
    have eq := e.sum_comp (fun k : U => r k.val*w k.val)
    simpa [e,v,Fin.sum_univ_two,i0,j0] using eq.symm
  have incl : {r | rowDot r w=0} ⊆ split ⁻¹' H := by
    intro r hr
    change (∑ k : {k // R k},r k.val*w k.val)+r i*w i+r j*w j=0
    rw [add_assoc,←split_sum]
    exact (Fintype.sum_subtype_add_sum_subtype R (fun k : I => r k*w k)).trans hr
  have mp : MeasurePreserving (fun x : U→ℝ => (x i0,x j0)) M (μ.prod μ) :=
    (measurePreserving_piFinTwo (fun _ : Fin 2 => μ)).comp (TieRates.iid_restrict μ e.toEmbedding)
  apply (measure_mono incl).trans
  rw [sp.measure_preimage hm.nullMeasurableSet]
  apply fresh_test_le L M hm
  intro d
  let G := {z : ℝ×ℝ | z.1*w i+z.2*w j= -(tail d)}
  have g : MeasurableSet G := by unfold G; apply measurableSet_eq_fun _ measurable_const; fun_prop
  apply (measure_mono (t:=(fun x : U→ℝ => (x i0,x j0)) ⁻¹' G) _).trans
  · rw [mp.measure_preimage g.nullMeasurableSet]
    exact two μ _ _ _ hi hj
  · intro u hu
    change tail d+u i0*w i+u j0*w j=0 at hu
    change u i0*w i+u j0*w j= -(tail d)
    linarith

theorem hyperplane {I : Type*} [Fintype I] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (q : I → ℝ) (hn : q≠0) :
    (Measure.pi fun _ : I => μ).real {r | rowDot r q=0} ≤ base μ := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, q i≠0 := by by_contra! h; exact hn (funext h)
  by_cases more : ∃ j, i≠j ∧ q j≠0
  · obtain ⟨j,neq,hj⟩ := more
    apply le_trans _ (le_max_right _ _)
    exact ENNReal.toReal_mono (measure_ne_top _ _) (two_coords μ q neq hi hj)
  · have off (j) (h : j≠i) : q j=0 := by by_contra ne; exact more ⟨j,h.symm,ne⟩
    have sub : {r | rowDot r q=0} ⊆ (fun r : I→ℝ => r i) ⁻¹' {0} := by
      intro r hr
      change ∑ k, r k*q k=0 at hr
      rw [Finset.sum_eq_single i (fun j _ h => by rw [off j h,mul_zero]) (by simp)] at hr
      exact (mul_eq_zero.mp hr).resolve_right hi
    apply le_trans _ (le_max_left _ _)
    have m := measureReal_mono (μ:=Measure.pi fun _ : I => μ) sub
    have mp := Residual.iid_coordinate μ i
    apply m.trans_eq
    exact congrArg ENNReal.toReal (mp.measure_preimage (measurableSet_singleton (0:ℝ)).nullMeasurableSet)

end GameUniqueness.MixedSharpProjection
