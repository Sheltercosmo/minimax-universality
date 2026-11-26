import FourierBoundsUnderTruncation

namespace GameUniqueness.ComparatorMass
open MeasureTheory Filter Set FourierClipping ClippingRates

/-- A fixed finite alphabet gives a uniform positive lower bound on all its
positive point masses. Unused alphabet symbols can have mass zero. -/
theorem mass_floor (μ : Measure ℝ) [IsProbabilityMeasure μ] (S : Finset ℝ)
    (hs : ∀ᵐ x ∂μ, x ∈ S) :
    ∃ q : ℝ, 0 < q ∧ ∀ x : ℝ, 0 < μ.real {x} → q ≤ μ.real {x} := by
  classical
  have finiteFloor (T : Finset ℝ) :
      ∃ q : ℝ, 0 < q ∧ ∀ x ∈ T, 0 < μ.real {x} → q ≤ μ.real {x} := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert x T _ ih =>
      obtain ⟨q,hq,prev⟩ := ih
      by_cases hx : 0 < μ.real {x}
      · refine ⟨min q (μ.real {x}), lt_min hq hx, ?_⟩
        intro y hy hp
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact min_le_right .. 
        · exact (min_le_left ..).trans (prev y hy hp)
      · refine ⟨q,hq,?_⟩
        intro y hy hp
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact (hx hp).elim
        · exact prev y hy hp
  obtain ⟨q,hq,lower⟩ := finiteFloor S
  refine ⟨q,hq,fun x hx => lower x ?_ hx⟩
  by_contra h
  have z : μ {x} = 0 := measure_mono_null (fun y (hy : y=x) => hy.symm ▸ h) (ae_iff.mp hs)
  simp [measureReal_def,z] at hx

theorem sym_clip (μ : Measure ℝ)
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (R : ℝ) :
    MeasurePreserving (fun x : ℝ => -x) (μ.map (clip R)) (μ.map (clip R)) := by
  refine ⟨measurable_neg,?_⟩
  rw [Measure.map_map measurable_neg (measurable_clip R)]
  have eqn : (fun x : ℝ => -x) ∘ clip R = clip R ∘ (fun x : ℝ => -x) := by
    funext x
    by_cases h : |x| ≤ R <;> simp [Function.comp_apply,clip,h]
  rw [eqn,←Measure.map_map (measurable_clip R) measurable_neg,sym.map_eq]

end GameUniqueness.ComparatorMass
