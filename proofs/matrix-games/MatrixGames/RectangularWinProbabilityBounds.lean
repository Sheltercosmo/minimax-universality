import MatrixGames.SingularityToTieUpperBound
import MatrixGames.BoundedAtomlessPerturbations

/-! The strict and weak winning probabilities bracket the atomless Cover
probability at every finite rectangular size. -/
namespace GameUniqueness.RectangularWinSandwich
open MeasureTheory Filter Set RectangularBand BoundedSmoothing
open scoped Topology ENNReal BigOperators

noncomputable def cover (m n : ℕ) : ℝ :=
  (2*(∑ k ∈ Finset.range m, (m+n-1).choose k : ℕ):ℕ)/((2:ℝ)^m*2^n)

theorem atomless (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x:ℝ => -x) μ μ) {m n : ℕ} (hm : 0<m) (hn : 0<n) :
    (iid μ m n).real ((RectangularBand.boardValue hm hn) ⁻¹' Ioi 0) = cover m n := by
  have h := congrArg ENNReal.toReal (RectangularCover.iid_positive_cover μ sym hm hn)
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_natCast] at h
  apply (eq_div_iff (by positivity : (2:ℝ)^m*2^n≠0)).mpr
  simpa only [measureReal_def,mul_assoc,mul_left_comm,mul_comm] using h

private theorem shift {m n : ℕ} (hm : 0<m) (hn : 0<n) {A B : Board m n} {a : ℝ}
    (bound : ∀ j i, A j i ≤ B j i + a) :
    RectangularBand.boardValue hm hn A ≤ RectangularBand.boardValue hm hn B + a := by
  obtain ⟨p,_,hp,_⟩ := RectangularBand.boardValue_spec hm hn A
  obtain ⟨_,q,_,hq⟩ := RectangularBand.boardValue_spec hm hn B
  apply sub_le_iff_le_add.mp
  apply weak_duality (p:=p) (q:=q) _ hq
  refine ⟨hp.1,fun j => ?_⟩
  have t := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (bound j i) (hp.1.1 i))
  simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hp.1.2,one_mul] at t
  exact sub_le_iff_le_add.mpr ((hp.2 j).trans t)

private theorem at_radius (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x:ℝ => -x) μ μ) {m n : ℕ} (hm : 0<m) (hn : 0<n)
    {a : ℝ} (ha : 0<a) :
    iid μ m n ((RectangularBand.boardValue hm hn) ⁻¹' Ioi a) ≤ ENNReal.ofReal (cover m n) ∧
      ENNReal.ofReal (cover m n) ≤ iid μ m n ((RectangularBand.boardValue hm hn) ⁻¹' Ici (-a)) := by
  letI : NoAtoms (smooth μ a) := noAtoms μ ha.ne'
  let P := Measure.pi fun _ : Fin n => source μ (Fin m)
  let F := fun (z : Fin n → Fin m → ℝ×ℝ) j => original (z j)
  let G := fun (z : Fin n → Fin m → ℝ×ℝ) j => perturbed a (z j)
  have p : MeasurePreserving F P (iid μ m n) :=
    measurePreserving_pi _ _ fun _ => original_pres μ (Fin m)
  have q : MeasurePreserving G P (iid (smooth μ a) m n) :=
    measurePreserving_pi _ _ fun _ => perturbed_pres μ (Fin m) a
  let V := RectangularBand.boardValue hm hn
  have mv : Measurable V := RectangularBand.measurable_boardValue hm hn
  have h := atomless (smooth μ a) (symmetric μ sym a) hm hn
  have hs : iid (smooth μ a) m n (V ⁻¹' Ioi 0) = ENNReal.ofReal (cover m n) := by
    rw [←h,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [←hs,←p.measure_preimage (mv measurableSet_Ioi).nullMeasurableSet,
    ←q.measure_preimage (mv measurableSet_Ioi).nullMeasurableSet,
    ←p.measure_preimage (mv measurableSet_Ici).nullMeasurableSet]
  constructor
  · apply measure_mono
    intro z hz
    change a<V (F z) at hz
    change 0<V (G z)
    have step : V (F z) ≤ V (G z)+a := shift hm hn (fun j i => by
      have e := (abs_le.mp (cell_error ha.le (z j i))).1
      change (z j i).1 ≤ cell a (z j i)+a
      linarith)
    linarith
  · apply measure_mono
    intro z hz
    change 0<V (G z) at hz
    change -a≤V (F z)
    have step : V (G z) ≤ V (F z)+a := shift hm hn (fun j i => by
      have e := (abs_le.mp (cell_error ha.le (z j i))).2
      change cell a (z j i) ≤ (z j i).1+a
      linarith)
    linarith

theorem sandwich (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x:ℝ => -x) μ μ) {m n : ℕ} (hm : 0<m) (hn : 0<n) :
    (iid μ m n).real ((RectangularBand.boardValue hm hn) ⁻¹' Ioi 0) ≤ cover m n ∧
    cover m n ≤ (iid μ m n).real ((RectangularBand.boardValue hm hn) ⁻¹' Ici 0) := by
  let V := RectangularBand.boardValue hm hn
  let P := iid μ m n
  have mv : Measurable V := RectangularBand.measurable_boardValue hm hn
  let a := fun k : ℕ => 1/((k:ℝ)+1)
  have pos (k) : 0<a k := by dsimp [a]; positivity
  have mono : Antitone a := by
    intro i j h
    dsimp [a]
    gcongr
  let U := fun k => V ⁻¹' Ioi (a k)
  let D := fun k => V ⁻¹' Ici (-(a k))
  have inc : Monotone U := fun _ _ h => preimage_mono (Ioi_subset_Ioi (mono h))
  have dec : Antitone D := fun _ _ h => preimage_mono (Ici_subset_Ici.mpr (neg_le_neg (mono h)))
  have union : V ⁻¹' Ioi 0=⋃ k, U k := by
    ext z
    simp only [mem_preimage,mem_Ioi,mem_iUnion,U]
    constructor
    · intro h
      exact exists_nat_one_div_lt h
    · rintro ⟨k,h⟩
      exact (pos k).trans h
  have inter : V ⁻¹' Ici 0=⋂ k, D k := by
    ext z
    simp only [mem_preimage,mem_Ici,mem_iInter,D]
    constructor
    · intro h k
      exact (neg_nonpos.mpr (pos k).le).trans h
    · intro h
      apply le_of_not_gt
      intro hneg
      obtain ⟨k,hk⟩ := exists_nat_one_div_lt (neg_pos.mpr hneg)
      have bound := h k
      change a k < -V z at hk
      linarith
  have L (k) := (at_radius μ sym hm hn (pos k)).1
  have R (k) := (at_radius μ sym hm hn (pos k)).2
  have left : P (V ⁻¹' Ioi 0) ≤ ENNReal.ofReal (cover m n) := by
    rw [union,inc.measure_iUnion]
    exact iSup_le L
  have right : ENNReal.ofReal (cover m n) ≤ P (V ⁻¹' Ici 0) := by
    rw [inter,dec.measure_iInter (fun k => (mv measurableSet_Ici).nullMeasurableSet)
      ⟨0,measure_ne_top P _⟩]
    exact le_iInf R
  have nonneg : 0≤cover m n := by unfold cover; positivity
  constructor
  · simpa [measureReal_def,ENNReal.toReal_ofReal nonneg] using ENNReal.toReal_mono ENNReal.ofReal_ne_top left
  · simpa [measureReal_def,ENNReal.toReal_ofReal nonneg] using ENNReal.toReal_mono (measure_ne_top P _) right

/-- The entire discrepancy is bounded by the mass of ties on the original
board. This finite-size estimate requires no moment assumption. -/
theorem gap_le_tie (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x:ℝ => -x) μ μ) {m n : ℕ} (hm : 0<m) (hn : 0<n) :
    0 ≤ cover m n-(iid μ m n).real ((RectangularBand.boardValue hm hn) ⁻¹' Ioi 0) ∧
    cover m n-(iid μ m n).real ((RectangularBand.boardValue hm hn) ⁻¹' Ioi 0) ≤
      (iid μ m n).real {A | RectangularBand.boardValue hm hn A=0} := by
  obtain ⟨l,r⟩ := sandwich μ sym hm hn
  let V := RectangularBand.boardValue hm hn
  let P := iid μ m n
  have cover_sets : V ⁻¹' Ici 0 ⊆ V ⁻¹' Ioi 0 ∪ {A | V A=0} := by
    intro z hz
    change 0≤V z at hz
    change 0<V z ∨ V z=0
    exact (lt_or_eq_of_le hz).imp_right Eq.symm
  have h := (measureReal_mono (μ:=P) cover_sets).trans (measureReal_union_le _ _)
  exact ⟨sub_nonneg.mpr l,sub_le_iff_le_add.mpr (r.trans (by simpa only [add_comm] using h))⟩

/-- All rectangular aspect ratios are included, with the same constants. -/
theorem exponential_gap (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x:ℝ => -x) μ μ)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (hv : 0<∫ x : ℝ, x^2 ∂μ) :
    ∃ d>0, ∃ B>0, ∀ (m n : ℕ) (hm : 0<m) (hn : 0<n),
      0 ≤ cover m n-(iid μ m n).real ((RectangularBand.boardValue hm hn) ⁻¹' Ioi 0) ∧
      cover m n-(iid μ m n).real ((RectangularBand.boardValue hm hn) ⁻¹' Ioi 0) ≤
        B*Real.exp (-d*((m:ℝ)+n)) := by
  obtain ⟨d,hd,B,hB,bnd⟩ := SharpTieUpper.exponential_sum μ sym h₂ hv
  refine ⟨d,hd,B,hB,fun m n hm hn => ?_⟩
  obtain ⟨l,r⟩ := gap_le_tie μ sym hm hn
  exact ⟨l,r.trans (bnd m n hm hn)⟩

end GameUniqueness.RectangularWinSandwich
