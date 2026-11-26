import MatrixGames.RectangularGaussianLikelihood
import MatrixGames.WeakConvergenceUnderTilting

/-! Law of the two rectangular game statistics in the normalization of
the smaller side, for critical one-sided increments. -/
namespace GameUniqueness.RectangularSmallerSide
open MeasureTheory ProbabilityTheory Filter Real ActualSupport ActualDeletion PoissonBridge
open RectangularDrift RectangularGaussianTilt JointGameLimit
open RectangularGaussian
open scoped Topology ENNReal BoundedContinuousFunction

noncomputable def pairState (M : ℕ) (σ : ℝ) (z : State) : ℝ×ℝ :=
  (((z.2:ℝ)-M/2)/sqrt ((M:ℝ)/8),(M:ℝ)*z.1.2.2/σ)

theorem measurable_pairState (M : ℕ) (σ : ℝ) : Measurable (pairState M σ) := by
  unfold pairState
  fun_prop

private instance rect_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (R C : ℕ) :
    IsProbabilityMeasure (rectLaw μ R C) := isProbabilityMeasure_map (measurable_state μ R C).aemeasurable

noncomputable def pairLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (R C M : ℕ) (σ : ℝ) :
    ProbabilityMeasure (ℝ×ℝ) :=
  ⟨(rectLaw μ R C).map (pairState M σ),isProbabilityMeasure_map (measurable_pairState M σ).aemeasurable⟩

theorem continuous_shiftDecoded (a b : ℝ) : Continuous (shiftDecoded a b) := by
  unfold shiftDecoded; fun_prop

noncomputable def shiftedTarget (a b : ℝ) : ProbabilityMeasure (ℝ×ℝ) :=
  target.map (continuous_shiftDecoded a b).measurable.aemeasurable

private theorem finite_test (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (N : ℕ) (hN : 0<N) (r s : ℕ) (one : r=0 ∨ s=0) (σ : ℝ)
    (f : ℝ×ℝ → ℝ) (hf : Measurable f) :
    (∫ z, (RectangularDrift.likelihood N r s (boardState μ z)).toReal*f (pairStat N σ z) ∂law μ N N) =
      ∫ y, f y ∂(pairLaw μ (N+r) (N+s) N σ : Measure (ℝ×ℝ)) := by
  let L := RectangularDrift.likelihood N r s
  let F := pairState N σ
  have lm : Measurable L := measurable_likelihood N r s
  have fm : Measurable F := measurable_pairState N σ
  have changeLaw := square_to_rectangle μ hN r s one
  have hmass := congrArg (fun ν : Measure State => ν Set.univ) changeLaw
  change (fixedLaw μ N).withDensity L Set.univ=rectLaw μ (N+r) (N+s) Set.univ at hmass
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,measure_univ] at hmass
  have finite := ae_lt_top lm (hmass.trans_ne ENNReal.one_ne_top)
  change _ = ∫ y, f y ∂(rectLaw μ (N+r) (N+s)).map F
  rw [integral_map fm.aemeasurable hf.aestronglyMeasurable,←changeLaw,
    integral_withDensity_eq_integral_toReal_smul lm finite]
  change _ = ∫ z, (L z).toReal*f (F z) ∂(law μ N N).map (boardState μ)
  have testm : Measurable (fun z => (L z).toReal*f (F z)) := lm.ennreal_toReal.mul (hf.comp fm)
  rw [integral_map (measurable_boardState μ N).aemeasurable testm.aestronglyMeasurable]
  rfl

private theorem target_test (a b : ℝ) (f : ℝ×ℝ → ℝ) (hf : Measurable f) :
    (∫ z, RectangularGaussianTilt.weight a b z*f (decode z) ∂gaussianPair (1/4)) =
      ∫ y, f y ∂(shiftedTarget a b : Measure (ℝ×ℝ)) := by
  have hm : Measurable (fun z => ENNReal.ofReal (RectangularGaussianTilt.weight a b z)) := by
    unfold RectangularGaussianTilt.weight; fun_prop
  change _= ∫ y, f y ∂target.toMeasure.map (shiftDecoded a b)
  rw [←decoded,integral_map continuous_decode.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul,RectangularGaussianTilt.weight]

private theorem augmented_test (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (N : ℕ) (hN : 0<N) (r s : ℕ) (one : r=0 ∨ s=0) (σ : ℝ)
    (f : ℝ×ℝ → ℝ) (hf : Measurable f) :
    (∫ z, TiltTransfer.weight z*f z.1 ∂(augmentedLaw μ N r s σ : Measure ((ℝ×ℝ)×ℝ))) =
      ∫ y, f y ∂(pairLaw μ (N+r) (N+s) N σ : Measure (ℝ×ℝ)) := by
  have hm : Measurable (fun z : (ℝ×ℝ)×ℝ => TiltTransfer.weight z*f z.1) :=
    (measurable_snd.max measurable_const).mul (hf.comp measurable_fst)
  change (∫ z, TiltTransfer.weight z*f z.1 ∂(law μ N N).map (augmented μ N r s σ))=_
  rw [integral_map (augmented_meas ..).aemeasurable hm.aestronglyMeasurable]
  simpa only [augmented,TiltTransfer.weight,max_eq_left ENNReal.toReal_nonneg] using
    finite_test μ N hN r s one σ f hf

private theorem augmented_target_test (a b : ℝ) (f : ℝ×ℝ → ℝ) (hf : Measurable f) :
    (∫ z, TiltTransfer.weight z*f z.1 ∂(augmentedTarget a b : Measure ((ℝ×ℝ)×ℝ))) =
      ∫ y, f y ∂(shiftedTarget a b : Measure (ℝ×ℝ)) := by
  have hm : Measurable (fun z : (ℝ×ℝ)×ℝ => TiltTransfer.weight z*f z.1) :=
    (measurable_snd.max measurable_const).mul (hf.comp measurable_fst)
  change (∫ z, TiltTransfer.weight z*f z.1 ∂(gaussianPair (1/4)).map (update a b))=_
  rw [integral_map (continuous_update ..).measurable.aemeasurable hm.aestronglyMeasurable]
  simpa only [update,TiltTransfer.weight,RectangularGaussian.tilt,
    RectangularGaussianTilt.weight,max_eq_left (exp_pos _).le] using target_test a b f hf

theorem critical_of_augmented (ν : ℕ → Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] [∀ i,NoAtoms (ν i)]
    (σ : ℝ) (N r s : ℕ→ℕ) (pos : ∀ i,0<N i) (one : ∀ i,r i=0 ∨ s i=0)
    (a b : ℝ) (h : Tendsto (fun i => augmentedLaw (ν i) (N i) (r i) (s i) σ) atTop (𝓝 (augmentedTarget a b))) :
    Tendsto (fun i => pairLaw (ν i) (N i+r i) (N i+s i) (N i) σ) atTop (𝓝 (shiftedTarget a b)) := by
  let P := fun i => augmentedLaw (ν i) (N i) (r i) (s i) σ
  let Q := augmentedTarget a b
  have m (i) : (∫ z, TiltTransfer.weight z ∂(P i : Measure ((ℝ×ℝ)×ℝ)))=1 := by
    simpa using augmented_test (ν i) (N i) (pos i) (r i) (s i) (one i) σ (fun _ => 1) measurable_const
  have mQ : (∫ z, TiltTransfer.weight z ∂(Q : Measure ((ℝ×ℝ)×ℝ)))=1 := by
    simpa using augmented_target_test a b (fun _ => 1) measurable_const
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have t := TiltTransfer.tendsto_weighted P Q h m mQ f
  dsimp only [P,Q] at t
  simp_rw [augmented_test (ν _) _ (pos _) _ _ (one _) σ f f.continuous.measurable,
    augmented_target_test a b f f.continuous.measurable] at t
  exact t

/-- Critical rectangular fluctuation law in smaller-side units. The
increments may alternate sides, and either limit may be zero. -/
theorem critical (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (σ : ℝ) (hσ : 0<σ) (var : (∫ x : ℝ,x^2 ∂μ)=σ^2)
    (N r s : ℕ → ℕ) (pos : ∀ i,0<N i) (grow : Tendsto N atTop atTop)
    (one : ∀ i, r i=0 ∨ s i=0) (a b : ℝ)
    (ra : Tendsto (fun i => (r i:ℝ)/sqrt (N i)) atTop (𝓝 a))
    (sb : Tendsto (fun i => (s i:ℝ)/sqrt (N i)) atTop (𝓝 b)) :
    Tendsto (fun i => pairLaw μ (N i+r i) (N i+s i) (N i) σ) atTop (𝓝 (shiftedTarget a b)) := by
  exact critical_of_augmented (fun _ => μ) σ N r s pos one a b
    (square_augmented μ sym h₂ σ hσ var N r s pos grow a b ra sb)

end GameUniqueness.RectangularSmallerSide
