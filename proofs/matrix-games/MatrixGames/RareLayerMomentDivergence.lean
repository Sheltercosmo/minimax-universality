import MatrixGames.RareLayerMixtures
import MatrixGames.GaussianValueMomentLimit

/-! The rare-layer schedule can remove every entry moment above two, even
after its independent Gaussian convolution. -/
namespace GameUniqueness.SlowRateHeavy
open MeasureTheory ProbabilityTheory Real Filter SlowRateMixture
open scoped Topology BigOperators ENNReal

private theorem layer_bound (p : ℕ→ℝ) (hp : ∀ j,0<p j ∧ p j≤1)
    (δ : ℝ) (hδ : 0<δ) (j : ℕ) :
    ENNReal.ofReal ((1/2:ℝ)^(j+3)*(sqrt ((1/2)/p j))^δ) ≤
      ∫⁻ x, ENNReal.ofReal (|x|^(2+δ)) ∂law p (fun _ => true) := by
  let t (j : ℕ) := sqrt ((1/2)/(prob (p j)))
  let w (j : ℕ) := (1/2:ℝ)*(1/2:ℝ)^j
  let cell (j : ℕ) := ENNReal.ofReal (1-prob (p j)) • Measure.dirac (0:ℝ) +
    ENNReal.ofReal (prob (p j)/2) • (Measure.dirac (t j)+Measure.dirac (-t j))
  let mass (j : ℕ) := ENNReal.ofReal (w j) • cell j
  let f := fun x : ℝ => ENNReal.ofReal (|x|^(2+δ))
  have same : law p (fun _ => true) = Measure.sum mass := rfl
  rw [same,lintegral_sum_measure]
  apply le_trans _ (ENNReal.le_tsum j)
  change _ ≤ ∫⁻ x,f x ∂mass j
  have q : prob (p j) = p j := if_pos (hp j)
  have T : 0<t j := sqrt_pos.mpr (div_pos (by norm_num) (valid _).1)
  have sq : t j^2=(1/2)/p j := by dsimp [t]; rw [q,sq_sqrt (div_nonneg (by norm_num) (hp j).1.le)]
  have cost : w j * (p j/2) * (t j)^(2+δ) = (1/2:ℝ)^(j+3) * (t j)^δ := by
    rw [Real.rpow_add T,(by norm_num : (t j)^(2:ℝ)=(t j)^2),sq]
    dsimp [w]; rw [pow_add]
    field_simp [(hp j).1.ne']; ring
  have A : sqrt ((1/2)/p j)=t j := by dsimp [t]; rw [q]
  rw [A,←cost]
  dsimp only [mass,cell]
  rw [lintegral_smul_measure,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_add_measure,lintegral_dirac,lintegral_dirac,lintegral_dirac]
  have z : f 0=0 := by simp [f,Real.zero_rpow (show (2:ℝ)+δ≠0 by linarith)]
  simp only [z,mul_zero,smul_eq_mul,zero_add,q,ENNReal.ofReal_mul (show 0≤w j by dsimp [w]; positivity),
    ENNReal.ofReal_mul (show 0≤w j*(p j/2) by have := (hp j).1; dsimp [w]; positivity)]
  rw [mul_assoc]
  apply mul_le_mul_left'
  apply mul_le_mul_left'
  exact (show ENNReal.ofReal ((t j)^(2+δ))=f (t j) by simp [f,abs_of_pos T]).le.trans (le_add_right le_rfl)

/-- A fixed mixture can have finite variance while every order 2+δ diverges
for its entries. Each single layer already provides an unbounded lower bound. -/
theorem diverges (p : ℕ→ℝ) (hp : ∀ j,0<p j ∧ p j≤1)
    (rapid : ∀ j,p j≤(1/2:ℝ)^((j+1)^2)) (δ : ℝ) (hδ : 0<δ) :
    ¬Integrable (fun x : ℝ => |x|^(2+δ)) (law p (fun _ => true)) := by
  intro h
  let I := ∫⁻ x, ENNReal.ofReal (|x|^(2+δ)) ∂law p (fun _ => true)
  have fin : I≠∞ := (lintegral_ofReal_ne_top_iff_integrable h.aestronglyMeasurable
    (ae_of_all _ fun x : ℝ => Real.rpow_nonneg (abs_nonneg x) _)).mpr h
  have powlim : Tendsto (fun j : ℕ => (2:ℝ)^j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨j,big,J,J2⟩ := ((powlim.eventually_gt_atTop I.toReal).and
    (((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop (8/δ)).and (eventually_ge_atTop 2))).exists
  have j2 : 2≤(j:ℝ) := by exact_mod_cast J2
  let A := sqrt ((1/2)/p j)
  have ap : 0<A := sqrt_pos.mpr (div_pos (by norm_num) (hp j).1)
  let l := log 2
  have lp : 0<l := Real.log_pos (by norm_num)
  have half : log (1/2:ℝ) = -l := by simp [Real.log_div,l]
  have lprob := Real.log_le_log (hp j).1 (rapid j)
  rw [Real.log_pow,half] at lprob
  push_cast at lprob
  have lamp : (((j:ℝ)+1)^2-1)*l/2 ≤ log A := by
    dsimp only [A]
    rw [Real.log_sqrt (div_nonneg (by norm_num) (hp j).1.le),Real.log_div (by norm_num) (hp j).1.ne',half]
    linarith
  have li : (j:ℝ) ≤ -(j+3)+(((j:ℝ)+1)^2-1)*δ/2 := by
    have h8 := (div_lt_iff₀ hδ).mp J
    nlinarith [mul_nonneg (show 0≤(j:ℝ) by positivity) (sub_nonneg.mpr h8.le)]
  have lower : (2:ℝ)^j ≤ (1/2:ℝ)^(j+3)*A^δ := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow ap,Real.log_pow,Real.log_pow,half]
    push_cast
    exact (show (j:ℝ)*l ≤ _ by nlinarith [mul_le_mul_of_nonneg_right li lp.le,
      mul_le_mul_of_nonneg_left lamp hδ.le])
  have upper := ENNReal.toReal_mono fin (layer_bound p hp δ hδ j)
  rw [ENNReal.toReal_ofReal (by positivity)] at upper
  exact (not_le_of_gt big) (lower.trans upper)

/-- Gaussian convolution preserves failure of any positive absolute moment.
On the independent product space subtract the Gaussian in L^s. -/
theorem original_of_smoothed (μ : Measure ℝ) [IsProbabilityMeasure μ] (ε s : ℝ) (hs : 0<s)
    (h : Integrable (fun x : ℝ => |x|^s) (SmoothedTightWitness.smoothed μ ε)) :
    Integrable (fun x : ℝ => |x|^s) μ := by
  let γ := gaussianReal 0 1
  let P := μ.prod γ
  let g := fun z : ℝ×ℝ => z.1+ε*z.2
  have mg : Measurable g := by dsimp [g]; fun_prop
  have mp : MeasurePreserving g P (SmoothedTightWitness.smoothed μ ε) := ⟨mg,rfl⟩
  have mf : MeasurePreserving Prod.fst P μ := ⟨measurable_fst,by simp [P,γ]⟩
  have ms : MeasurePreserving Prod.snd P γ := ⟨measurable_snd,by simp [P]⟩
  have cm : Measurable (fun x : ℝ => |x|^s) := (Real.continuous_rpow_const hs.le).measurable.comp continuous_abs.measurable
  have gi := (mp.integrable_comp cm.aestronglyMeasurable).mpr h
  have si := (ms.integrable_comp cm.aestronglyMeasurable).mpr (gaussian_moment_integrable hs.le)
  let p := ENNReal.ofReal s
  have convertP (f : ℝ×ℝ→ℝ) (m : Measurable f) :
      Integrable (fun x => |f x|^s) P ↔ MemLp f p P := by
    simpa only [p,ENNReal.toReal_ofReal hs.le,Real.norm_eq_abs] using
      (integrable_norm_rpow_iff (p:=p) (μ:=P) m.aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top)
  have gp := (convertP g mg).mp gi
  have sp := (convertP Prod.snd measurable_snd).mp si
  have diff := gp.sub (sp.const_mul ε)
  have eqn : (g-(fun x : ℝ×ℝ => ε*x.2)) = Prod.fst := by funext z; simp [g]
  rw [eqn] at diff
  exact (mf.integrable_comp cm.aestronglyMeasurable).mp ((convertP Prod.fst measurable_fst).mpr diff)

theorem smoothed_diverges (p : ℕ→ℝ) (hp : ∀ j,0<p j ∧ p j≤1)
    (rapid : ∀ j,p j≤(1/2:ℝ)^((j+1)^2)) (δ : ℝ) (hδ : 0<δ) (ε : ℝ) :
    ¬Integrable (fun x : ℝ => |x|^(2+δ)) (SmoothedTightWitness.smoothed (law p (fun _ => true)) ε) :=
  fun h => diverges p hp rapid δ hδ (original_of_smoothed _ ε _ (by linarith) h)

theorem smoothed_lintegral_eq_top (p : ℕ→ℝ) (hp : ∀ j,0<p j ∧ p j≤1)
    (rapid : ∀ j,p j≤(1/2:ℝ)^((j+1)^2)) (δ : ℝ) (hδ : 0<δ) (ε : ℝ) :
    (∫⁻ x, ENNReal.ofReal (|x|^(2+δ)) ∂SmoothedTightWitness.smoothed (law p (fun _ => true)) ε) = ∞ := by
  by_contra fin
  apply smoothed_diverges p hp rapid δ hδ ε
  apply (lintegral_ofReal_ne_top_iff_integrable _ (ae_of_all _ fun x : ℝ =>
    Real.rpow_nonneg (abs_nonneg x) (2+δ))).mp fin
  exact ((Real.continuous_rpow_const (by linarith : 0≤2+δ)).comp continuous_abs).measurable.aestronglyMeasurable

end GameUniqueness.SlowRateHeavy
