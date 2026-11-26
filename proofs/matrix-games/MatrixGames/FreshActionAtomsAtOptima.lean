import MatrixGames.FiniteVarianceValueTails

/-! At every fixed tolerance, failure of the fresh-action point bound on
any original optimal strategy is exponentially unlikely. -/
namespace GameUniqueness.OptimalFreshAtoms
open Set Filter MeasureTheory ProbabilityTheory Real ActualSupport ActualDeletion ValueFromShape
open scoped Topology

theorem of_close (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hv : 0<∫ x : ℝ, x^2 ∂μ) (ε : ℝ) (he : 0<ε) :
    ∃ η>0, ∃ M : ℕ, ∀ N≥M, ∀ w : Fin N → ℝ, Close w η →
      ∀ y : ℝ, sqrt N*(WeightedChar.projectionLaw μ w).real {y} < ε := by
  classical
  by_contra! H
  have bad (n : ℕ) := H (1/((n:ℝ)+1)) (by positivity) (n+1)
  choose N hN w close y fail using bad
  unfold Close at close
  choose u P unit mass eqn idx gauss cost using close
  have grow : Tendsto N atTop atTop := tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (hN n)) tendsto_id
  have cz := squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _)) cost
    tendsto_one_div_add_atTop_nhds_zero_nat
  have loc := Projection.halfNormal_projection_atoms μ sym h₂ hv N grow
    (fun n => (Nat.succ_pos n).trans_le (hN n)) u unit (fun n => (P n : Measure _)) idx gauss cz ε he
  obtain ⟨n,hn⟩ := loc.exists
  let m := ∑ i, u n i
  have hm : 0<m := mass n
  have eq : (WeightedChar.projectionLaw μ (w n)).real {y n} =
      (WeightedChar.projectionLaw μ (u n)).real {y n*m} := by
    rw [eqn n]
    unfold WeightedChar.projectionLaw Measure.real
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _),
        Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    congr 2
    ext r
    change (∑ i, u n i/m*r i)=y n ↔ (∑ i, u n i*r i)=y n*m
    simp only [div_mul_eq_mul_div,←Finset.sum_div,div_eq_iff hm.ne']
  exact (not_lt.mpr (fail n)) (eq.symm ▸ hn (y n*m))

/-- The quantifiers over strategies and target points are inside the board
event. The tail rate may depend on ε and on the fixed law. -/
theorem all_optimal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (hv : 0<∫ x : ℝ, x^2 ∂μ) (geom : FeasibleShape.exclusion μ) (ε : ℝ) (he : 0<ε) :
    ∃ C>0, ∃ c>0, ∀ᶠ n : ℕ in atTop, (law μ (n+1) (n+1)).real
      {z | ∃ (w : Fin (n+1) → ℝ) (y : ℝ), (RowOptimalAt (readBoard z) (Selector.v (readBoard z)) w ∨
        ColOptimalAt (readBoard z) (Selector.v (readBoard z)) w) ∧
        ε ≤ sqrt (n+1:ℕ)*(WeightedChar.projectionLaw μ w).real {y}} ≤ C*exp (-c*(n+1)) := by
  obtain ⟨η,hη,M,point⟩ := of_close μ sym h₂ hv ε he
  obtain ⟨C,hC,c,hc,H⟩ := GeneralValueTails.all_optimizers_shape μ sym h₂ hv geom η hη
  refine ⟨C,hC,c,hc,?_⟩
  filter_upwards [H,eventually_ge_atTop M] with n rare hM
  apply (measureReal_mono _).trans rare
  rintro z ⟨w,y,hw,large⟩ good
  apply not_lt_of_ge large
  exact point _ (hM.trans (Nat.le_succ n)) w (hw.elim (good.1 w) (good.2 w)) y

end GameUniqueness.OptimalFreshAtoms
