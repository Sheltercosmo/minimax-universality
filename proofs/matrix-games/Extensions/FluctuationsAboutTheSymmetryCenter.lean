import RandomGameUniversality
import MatrixGames.CenteredMatrixGames

/-! Endpoints expressed using the law of the uncentered payoff board. -/
namespace GameUniqueness.OriginalGame
open MeasureTheory ProbabilityTheory Filter Real ActualDeletion BothSupportFluctuations
open scoped Topology

def shift {n : ℕ} (a : ℝ) (z : Flat n n) : Flat n n := fun i => z i + a

theorem shift_measurable (n : ℕ) (a : ℝ) : Measurable (shift (n:=n) a) := by
  unfold shift
  fun_prop

theorem occurs_shift {n k : ℕ} (z : Flat n n) (m : ℝ)
    (h : SupportRange.occurs (shift m z) k) : SupportRange.occurs z k := by
  obtain ⟨v,p,q,hp,hq,sz⟩ := h
  have eqn := optimal_affine (ActualSupport.readBoard z) 1 m zero_lt_one (v-m) p q
  have val : v-m+m = v := sub_add_cancel ..
  simp only [one_mul, val] at eqn
  exact ⟨v-m,p,q,eqn.1.mp hp,eqn.2.mp hq,sz⟩

def translatedSelection {n : ℕ} (m : ℝ) (x : Selection n) : Selection n where
  size z := x.size (shift m z)
  measurable := x.measurable.comp (shift_measurable _ _)
  attained z := occurs_shift z m (x.attained _)

theorem v_shift {n : ℕ} (z : Flat (n+1) (n+1)) (a : ℝ) :
    Selector.v (ActualSupport.readBoard (shift a z)) = Selector.v (ActualSupport.readBoard z) + a := by
  let A := ActualSupport.readBoard z
  let B := ActualSupport.readBoard (shift a z)
  have H := optimal_affine A 1 a zero_lt_one (Selector.v A) (Selector.p A) (Selector.q A)
  simp only [one_mul] at H
  exact saddle_value_unique (Selector.optimal B).1 (Selector.optimal B).2
    (H.1.mpr (Selector.optimal A).1) (H.2.mpr (Selector.optimal A).2)

noncomputable def statistic {n : ℕ} (m σ : ℝ) (x y : Selection n) (z : Flat (n+1) (n+1)) :=
  (BothSupportFluctuations.center (n+1) (x.size z),
   BothSupportFluctuations.center (n+1) (y.size z),
   ((n+1:ℕ):ℝ) * (Selector.v (ActualSupport.readBoard z)-m) / σ)

theorem transported {n : ℕ} (m σ : ℝ) (x y : Selection n) :
    triple (translatedSelection m x) (translatedSelection m y) σ ∘ shift (-m) = statistic m σ x y := by
  funext z
  have same : shift m (shift (-m) z) = z := by funext i; simp [shift]
  simp [Function.comp_def,triple,translatedSelection,statistic,ScoreInversion.scaledValue,same,v_shift,
    sub_eq_add_neg]

noncomputable def rawLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (m σ : ℝ)
    (x y : Selection n) : ProbabilityMeasure (ℝ×ℝ×ℝ) := by
  refine ⟨(law μ (n+1) (n+1)).map (statistic m σ x y),isProbabilityMeasure_map ?_⟩
  rw [←transported]
  exact ((hm ..).comp (shift_measurable ..)).aemeasurable

theorem law_identity (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (m σ : ℝ)
    (x y : Selection n) :
    rawLaw μ m σ x y = tripleLaw (CenteredGame.center μ m) (translatedSelection m x)
      (translatedSelection m y) σ := by
  have mp : MeasurePreserving (shift (n:=n+1) (-m)) (law μ (n+1) (n+1))
      (law (CenteredGame.center μ m) (n+1) (n+1)) := by
    exact measurePreserving_pi (fun _ => μ) (fun _ => CenteredGame.center μ m)
      (fun _ : Fin (n+1) × Fin (n+1) =>
        (show MeasurePreserving (fun u : ℝ => u + -m) μ (CenteredGame.center μ m) from
          ⟨measurable_id.add_const _, by simp [CenteredGame.center,sub_eq_add_neg]⟩))
  apply Subtype.ext
  change (law μ _ _).map (statistic m σ x y) = (law _ _ _).map _
  rw [←mp.map_eq, Measure.map_map (hm ..) mp.measurable, transported]

/-- The law on the left samples the unshifted independent entries and evaluates
both support choices on those same entries, even when the center is nonzero. -/
theorem joint (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ)
    (sym : MeasurePreserving (fun x : ℝ => 2*m-x) μ μ)
    (second : Integrable (fun x : ℝ => (x-m)^2) μ) (nz : μ ≠ Measure.dirac m)
    (x y : (n : ℕ) → Selection n) :
    Tendsto (fun n => rawLaw μ m (sqrt (∫ u : ℝ, (u-m)^2 ∂μ)) (x n) (y n))
      atTop (𝓝 tripleTarget) := by
  simp_rw [law_identity]
  exact (CenteredGame.of_symmetric μ m sym second nz).all_choices _ _

theorem tie_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ) {n : ℕ} (hn : 0<n) :
    (iidColumns μ n).real {A | boardValue hn A = m} =
    FairTieBase.ties (CenteredGame.center μ m) n := by
  let P := CenteredGame.board_law μ m n
  let E := {A | boardValue hn A = 0}
  have hE : MeasurableSet E := (measurable_boardValue hn) (measurableSet_singleton 0)
  have same : (fun A : Fin n → Fin n → ℝ => fun j i => A j i-m) ⁻¹' E =
      {A | boardValue hn A = m} := by
    ext A
    change boardValue hn (fun j i => A j i-m)=0 ↔ boardValue hn A=m
    rw [(CenteredGame.value_faces hn A m 0 0).1, sub_eq_zero]
  simpa only [FairTieBase.ties, dif_pos hn, ←same, measureReal_def] using
    congrArg ENNReal.toReal (P.measure_preimage hE.nullMeasurableSet)

end GameUniqueness.OriginalGame
