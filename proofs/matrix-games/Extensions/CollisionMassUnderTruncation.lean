import MatrixGames.SingularityToTieLowerBound

/-! Preservation of the sharp lower base under measurable cuts which
eventually fix almost every individual atom. -/
namespace GameUniqueness.CutMass
open MeasureTheory Filter Set
open scoped Topology

theorem event_tendsto {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : ℕ → α → α) (hf : ∀ m, Measurable (f m))
    (fix : ∀ᵐ x ∂μ, ∀ᶠ m in atTop, f m x = x) {s : Set α} (hs : MeasurableSet s) :
    Tendsto (fun m => (μ.map (f m)).real s) atTop (𝓝 (μ.real s)) := by
  let g : α → ℝ := s.indicator (fun _ => 1)
  have gm : Measurable g := measurable_const.indicator hs
  have h (m : ℕ) : (μ.map (f m)).real s = ∫ x, g (f m x) ∂μ := by
    rw [← integral_indicator_one hs]
    change (∫ x, g x ∂μ.map (f m)) = _
    exact integral_map (hf m).aemeasurable gm.aestronglyMeasurable
  simp_rw [h]
  rw [← integral_indicator_one (μ:=μ) hs]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · exact fun m => (gm.comp (hf m)).aestronglyMeasurable
  · exact integrable_const _
  · intro m
    apply ae_of_all
    intro x
    by_cases z : f m x ∈ s <;> simp [g,z]
  · filter_upwards [fix] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with m hm
    rw [hm]
    rfl

theorem base_tendsto (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℕ → ℝ → ℝ)
    (hf : ∀ m, Measurable (f m)) (fix : ∀ᵐ x ∂μ, ∀ᶠ m in atTop, f m x = x) :
    Tendsto (fun m => SharpTieLower.base (μ.map (f m))) atTop (𝓝 (SharpTieLower.base μ)) := by
  let F := fun m => Prod.map (f m) (f m)
  have pp : ∀ᵐ z : ℝ × ℝ ∂μ.prod μ, ∀ᶠ m in atTop, F m z = z := by
    have a := (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).tendsto_ae.eventually fix
    have b := (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).tendsto_ae.eventually fix
    filter_upwards [a,b] with z ha hb
    filter_upwards [ha,hb] with m hm hn
    exact Prod.ext hm hn
  have diag : MeasurableSet {z : ℝ×ℝ | z.1=z.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have cl := event_tendsto (μ.prod μ) F (fun m => (hf m).prodMap (hf m)) pp diag
  have coll : Tendsto (fun m => SharpTieLower.collision (μ.map (f m))) atTop
      (𝓝 (SharpTieLower.collision μ)) := by
    simpa only [SharpTieLower.collision,Measure.map_prod_map μ μ (hf _) (hf _),F] using cl
  exact (event_tendsto μ f hf fix (measurableSet_singleton 0)).max coll

end GameUniqueness.CutMass
