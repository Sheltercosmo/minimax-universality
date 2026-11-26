import LatticeTieAndSingularityRates

/-! Two sufficient conditions for nonnegative Fourier transform. The
exponential-rate conclusions use the same explicit BVW premise as the parent
lattice theorem. -/
namespace GameUniqueness.LatticeExamples
open MeasureTheory Set Filter Real FourierClipping RootRate SharpTieConverse
open scoped Topology

private theorem cos_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) :
    Integrable (fun x : ℝ => cos (u*x)) μ :=
  (integrable_const (1:ℝ)).mono' (continuous_cos.measurable.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
    (.of_forall fun x => by simpa using abs_cos_le_one (u*x))

theorem positive_of_half (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (half : (1/2:ℝ) ≤ μ.real {0}) (u : ℝ) : 0 ≤ cosine μ u := by
  let f := ({0} : Set ℝ).indicator (fun _ => (1:ℝ))
  have fi : Integrable f μ := (integrable_const _).indicator (measurableSet_singleton _)
  have ef : (∫ x, f x ∂μ) = μ.real {0} := integral_indicator_one (measurableSet_singleton _)
  have h := integral_mono ((fi.const_mul 2).sub (integrable_const (1:ℝ))) (cos_integrable μ u)
    (show ∀ x, 2*f x - 1 ≤ cos (u*x) by
      intro x
      by_cases hx : x=0
      · norm_num [f,hx]
      · simpa [f,hx] using neg_one_le_cos (u*x))
  change (∫ x, 2*f x - 1 ∂μ) ≤ _ at h
  rw [integral_sub (fi.const_mul 2) (integrable_const (1:ℝ)), integral_const_mul,ef] at h
  simp at h
  change 0 ≤ ∫ x, cos (u*x) ∂μ
  linarith

noncomputable def difference (ν : Measure ℝ) : Measure ℝ :=
  (ν.prod ν).map (fun z : ℝ×ℝ => z.1-z.2)

private theorem difference_measurable : Measurable (fun z : ℝ×ℝ => z.1-z.2) :=
  measurable_fst.sub measurable_snd

instance (ν : Measure ℝ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (difference ν) :=
  isProbabilityMeasure_map difference_measurable.aemeasurable

/-- Independence factors the cosine of a difference into the sum of the
squares of the cosine and sine means of the original law. -/
theorem difference_cosine (ν : Measure ℝ) [IsProbabilityMeasure ν] (u : ℝ) :
    cosine (difference ν) u = (∫ x, cos (u*x) ∂ν)^2 + (∫ x, sin (u*x) ∂ν)^2 := by
  have ci := cos_integrable ν u
  have si : Integrable (fun x => sin (u*x)) ν :=
    (integrable_const (1:ℝ)).mono' (continuous_sin.measurable.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
      (.of_forall fun x => by simpa using abs_sin_le_one (u*x))
  have hm : AEStronglyMeasurable (fun x : ℝ => cos (u*x)) (difference ν) :=
    (cos_integrable _ u).aestronglyMeasurable
  rw [cosine,difference,integral_map difference_measurable.aemeasurable hm]
  simp_rw [mul_sub,cos_sub]
  rw [integral_add (ci.mul_prod ci) (si.mul_prod si),
    integral_prod_mul (fun x => cos (u*x)) (fun x => cos (u*x)),
    integral_prod_mul (fun x => sin (u*x)) (fun x => sin (u*x))]
  ring

theorem difference_symmetric (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun x:ℝ => -x) (difference ν) (difference ν) := by
  refine ⟨measurable_neg,?_⟩
  rw [difference,Measure.map_map measurable_neg difference_measurable]
  have e : (fun x : ℝ => -x) ∘ (fun z : ℝ×ℝ => z.1-z.2) =
      (fun z : ℝ×ℝ => z.1-z.2) ∘ Prod.swap := by funext z; dsimp; ring
  rw [e,←Measure.map_map difference_measurable measurable_swap,Measure.prod_swap]

theorem difference_lattice (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (integer : ∀ᵐ x ∂ν, ∃ k : ℤ, (k:ℝ)=x) :
    ∀ᵐ x ∂difference ν, ∃ k : ℤ, (k:ℝ)=x := by
  change ∀ᵐ x ∂(ν.prod ν).map _, ∃ k : ℤ, (k:ℝ)=x
  rw [ae_map_iff difference_measurable.aemeasurable (Set.countable_range ((↑) : ℤ → ℝ)).measurableSet]
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=ν) (ν:=ν)).tendsto_ae.eventually integer,
    (Measure.quasiMeasurePreserving_snd (μ:=ν) (ν:=ν)).tendsto_ae.eventually integer] with z hz hz'
  obtain ⟨i,hi⟩ := hz
  obtain ⟨j,hj⟩ := hz'
  exact ⟨i-j,by simp only [Int.cast_sub,hi,hj]⟩

theorem difference_second (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h₂ : Integrable (fun x : ℝ => x^2) ν) :
    Integrable (fun x : ℝ => x^2) (difference ν) := by
  rw [difference,integrable_map_measure (by fun_prop) difference_measurable.aemeasurable]
  have mp : MemLp (id : ℝ → ℝ) 2 ν :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr h₂
  have f : MeasurePreserving Prod.fst (ν.prod ν) ν := ⟨measurable_fst,by simp⟩
  have s : MeasurePreserving Prod.snd (ν.prod ν) ν := ⟨measurable_snd,by simp⟩
  exact ((mp.comp_measurePreserving f).sub (mp.comp_measurePreserving s)).integrable_sq

theorem difference_nondegenerate (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (notConstant : ∀ a : ℝ, ν ≠ Measure.dirac a) : difference ν ≠ Measure.dirac 0 := by
  intro zero
  have hz : ∀ᵐ x ∂difference ν, x=0 := by simp [zero]
  have moved : ∀ᵐ z : ℝ×ℝ ∂ν.prod ν, z.1-z.2=0 :=
    (ae_map_iff difference_measurable.aemeasurable (show MeasurableSet {x : ℝ | x=0} from
      measurableSet_singleton _)).mp hz
  have eqn : ∀ᵐ z : ℝ×ℝ ∂ν.prod ν, z.1=z.2 := by
    filter_upwards [moved] with z hz
    exact sub_eq_zero.mp hz
  have each := (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd)).mp eqn
  obtain ⟨a,ha⟩ := each.exists
  have eqMap : (id : ℝ → ℝ) =ᵐ[ν] (fun _ => a) := ha.mono (fun _ h => h.symm)
  exact notConstant a (by simpa [Measure.map_const] using Measure.map_congr eqMap)

theorem half_rates (bvw : LatticeEndpoint.BVWExponentOne) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ ≠ Measure.dirac 0)
    (h₂ : Integrable (fun x : ℝ => x^2) μ) (integer : ∀ᵐ x ∂μ, ∃ k : ℤ, (k:ℝ)=x)
    (half : (1/2:ℝ) ≤ μ.real {0}) :
    Tendsto (nth (singular μ)) atTop (𝓝 (μ.real {0})) ∧
    Tendsto (FairTieBase.root μ) atTop (𝓝 (TieRates.transformedBase (μ.real {0}))) :=
  LatticeEndpoint.exact_rates bvw μ sym nz h₂ integer (positive_of_half μ half)

theorem difference_rates (bvw : LatticeEndpoint.BVWExponentOne)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (notConstant : ∀ a : ℝ, ν ≠ Measure.dirac a)
    (h₂ : Integrable (fun x : ℝ => x^2) ν) (integer : ∀ᵐ x ∂ν, ∃ k : ℤ, (k:ℝ)=x) :
    Tendsto (nth (singular (difference ν))) atTop (𝓝 ((difference ν).real {0})) ∧
    Tendsto (FairTieBase.root (difference ν)) atTop
      (𝓝 (TieRates.transformedBase ((difference ν).real {0}))) :=
  LatticeEndpoint.exact_rates bvw _ (difference_symmetric ν) (difference_nondegenerate ν notConstant)
    (difference_second ν h₂) (difference_lattice ν integer) (fun u => by
      rw [difference_cosine]; exact add_nonneg (sq_nonneg _) (sq_nonneg _))

end GameUniqueness.LatticeExamples
