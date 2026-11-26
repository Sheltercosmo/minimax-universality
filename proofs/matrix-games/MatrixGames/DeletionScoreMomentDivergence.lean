import MatrixGames.SupportDeletionLikelihood
import MatrixGames.AtomlessGeneralPosition
import MatrixGames.ValueDistributionFromScores
import Mathlib.Probability.CDF
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The original pure-saddle event creates a polynomial lower tail for the
one-row deletion score at every fixed size, even for Gaussian entries. -/
namespace GameUniqueness.DeletionExponentialMoment
open MeasureTheory ProbabilityTheory Real Filter Set ActualDeletion ActualSupport
open scoped ENNReal Topology BigOperators

noncomputable def score (μ : Measure ℝ) (n : ℕ) (z : Flat n n) : ℝ :=
  sqrt n*((1-(Selector.K (readBoard z):ℝ)/n)/(passF μ z:ℝ)-1)

private theorem cut (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] (q : ℝ) (h : 0<q) (h' : q<1) :
    ∃ x : ℝ, μ.real (Iic x)=q := by
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot μ).eventually_lt_const h).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt h').exists
  rw [cdf_eq_real] at ha hb
  exact intermediate_value_univ a b (ScoreInversion.continuous_cdf μ) ⟨ha.le,hb.le⟩

/-- Specifying a lower-quantile pure saddle controls its actual passing
probability and its selected support. A coarse product bound suffices. -/
theorem small_pass (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] (n : ℕ) (hn : 2≤n)
    (u : ℝ) (hu : 0<u) (hsmall : 3*u≤1) :
    u^(n*n) ≤ (law μ n n).real {z | Selector.K (readBoard z)=1 ∧
      u≤(passF μ z:ℝ) ∧ (passF μ z:ℝ)≤2*u} := by
  classical
  obtain ⟨l,hl⟩ := cut μ u hu (by linarith)
  obtain ⟨h,hh⟩ := cut μ (2*u) (by positivity) (by linarith)
  have order : l≤h := le_of_not_gt fun t => by
    have b := measureReal_mono (μ:=μ) (Iic_subset_Iic.mpr t.le)
    linarith
  have mid : μ.real (Ioc l h)=u := by
    have e : Ioc l h=Iic h \ Iic l := by ext x; simp
    rw [e,measureReal_diff (Iic_subset_Iic.mpr order) measurableSet_Iic,hh,hl]
    ring
  have upper : u≤μ.real (Ioi h) := by
    rw [←compl_Iic,measureReal_compl measurableSet_Iic,measureReal_univ_eq_one,hh]
    linarith
  let i₀ : Fin n := ⟨0,by omega⟩
  letI : Nonempty (Fin n) := ⟨i₀⟩
  let T := fun (p : Fin n×Fin n) => if p.2=i₀ then (if p.1=i₀ then Ioc l h else Iic l) else Ioi h
  let E := univ.pi T
  have product : u^(n*n)≤(law μ n n).real E := by
    change _≤((Measure.pi fun _ : Fin n×Fin n => μ) (univ.pi T)).toReal
    rw [Measure.pi_pi,ENNReal.toReal_prod]
    calc
      _ = ∏ j : Fin n×Fin n, u := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => hu.le) (fun j _ => by
        change u≤μ.real (T j)
        dsimp only [T]; split_ifs <;> first | exact upper | exact hl.ge | exact mid.ge)
  apply product.trans
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [(iid_ae_unique_iff_noAtoms μ hn).2 inferInstance] with z unique
  intro hz
  obtain ⟨v,hv⟩ := unique
  let A := readBoard z
  let x := z (i₀,i₀)
  have xc : x∈Ioc l h := by simpa [T,x] using hz (i₀,i₀) (mem_univ _)
  have col (i) : A i i₀ ≤ x := by
    by_cases e : i=i₀
    · subst i; exact le_rfl
    · have b : z (i,i₀)≤l := by simpa [T,e] using hz (i,i₀) (mem_univ _)
      exact b.trans xc.1.le
  have row (j) : x≤A i₀ j := by
    by_cases e : j=i₀
    · subst j; exact le_rfl
    · have b : h<z (i₀,j) := by simpa [T,e] using hz (i₀,j) (mem_univ _)
      exact xc.2.trans b.le
  have rp : RowOptimalAt A x (pureAction i₀) := ⟨isStrategy_pureAction _,
    fun j => by simpa [colPay,pureAction,ite_mul] using row j⟩
  have cp : ColOptimalAt A x (pureAction i₀) := ⟨isStrategy_pureAction _,
    fun i => by simpa [rowPay,pureAction,mul_ite] using col i⟩
  have val : v=x := saddle_value_unique hv.1.choose_spec.1 hv.2.choose_spec.1 rp cp
  obtain ⟨vsel,psel,qsel⟩ := Selector.eq_of_unique (val ▸ hv) rp cp
  have sup : support (pureAction i₀)={i₀} := by
    ext j; by_cases e : j=i₀ <;> simp [support,pureAction,e]
  have F : (passF μ z:ℝ)=μ.real (Iic x) := by
    change ((Measure.pi fun _ : Fin n => μ) {b | ∑ j, b j*Selector.q A j≤Selector.v A}).toReal=_
    rw [qsel,vsel]
    simp only [pureAction,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    apply congrArg ENNReal.toReal
    change (Measure.pi fun _ : Fin n => μ) (Function.eval i₀ ⁻¹' Iic x)=μ (Iic x)
    rw [←univ_pi_update_univ,Measure.pi_pi,Finset.prod_eq_single i₀]
    · simp
    · intro i _ hi; simp [Function.update_of_ne hi]
    · simp
  refine ⟨?_,F ▸ hl ▸ measureReal_mono (Iic_subset_Iic.mpr xc.1.le),
    F ▸ hh ▸ measureReal_mono (Iic_subset_Iic.mpr xc.2)⟩
  change (support (Selector.p A)).card=1
  rw [psel,sup,Finset.card_singleton]

theorem not_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (n : ℕ) (hn : 2≤n) (t : ℝ) (ht : 0<t) :
    ¬Integrable (fun z => exp (t*score μ n z)) (law μ n n) := by
  intro hi
  let P := law μ n n
  let m := ∫ z, exp (t*score μ n z) ∂P
  have cv := tendsto_exp_mul_div_rpow_atTop (n*n:ℕ) (t/8) (by positivity)
  obtain ⟨x,hx,big⟩ := ((eventually_ge_atTop (8:ℝ)).and (cv.eventually_gt_atTop m)).exists
  have xp : 0<x := by linarith
  let u := 1/x
  have hu : 0<u := by dsimp [u]; positivity
  have p := small_pass μ n hn u hu (by dsimp [u]; rw [mul_one_div]; apply (div_le_iff₀ xp).2; linarith)
  let g := fun z => exp (t*score μ n z)
  have le : {z : Flat n n | Selector.K (readBoard z)=1 ∧ u≤(passF μ z:ℝ) ∧ (passF μ z:ℝ)≤2*u} ⊆
      {z | exp ((t/8)*x)≤g z} := by
    rintro z ⟨k,lo,up⟩
    have hp : 0<(passF μ z:ℝ) := hu.trans_le lo
    have nt : (2:ℝ)≤n := by exact_mod_cast hn
    have nf : 0<(n:ℝ) := by linarith
    have rat : 1/(n:ℝ)≤1/2 := by apply (div_le_div_iff₀ nf (by norm_num : 0<(2:ℝ))).mpr; linarith
    have xf : x*(passF μ z:ℝ) ≤2 := by
      have hh := mul_le_mul_of_nonneg_left up xp.le
      dsimp [u] at hh
      convert hh using 1; field_simp
    have frac : x/4 ≤ (1-1/(n:ℝ))/(passF μ z:ℝ) := by
      apply (le_div_iff₀ hp).2
      linarith
    have root : 1≤sqrt (n:ℝ) := by exact Real.one_le_sqrt.mpr (by linarith)
    have v : x/8 ≤ score μ n z := by
      unfold score; rw [k,Nat.cast_one]
      have v₀ : x/8≤(1-1/(n:ℝ))/(passF μ z:ℝ)-1 := by linarith
      exact v₀.trans (le_mul_of_one_le_left (by linarith) root)
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left v ht.le]
  have rare := p.trans (measureReal_mono le)
  have eb := mul_meas_ge_le_integral_of_nonneg (μ:=P) (.of_forall fun z => (exp_pos (t*score μ n z)).le) hi (exp ((t/8)*x))
  have lower := (mul_le_mul_of_nonneg_left rare (exp_pos _).le).trans eb
  rw [Real.rpow_natCast] at big
  have e : exp ((t/8)*x)*u^(n*n)= exp ((t/8)*x)/x^(n*n) := by simp [u,div_eq_mul_inv,inv_pow]
  rw [e] at lower
  exact (not_lt_of_ge lower) big

theorem moment_eq_top (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (n : ℕ) (hn : 2≤n) (t : ℝ) (ht : 0<t) :
    (∫⁻ z, ENNReal.ofReal (exp (t*score μ n z)) ∂law μ n n)=⊤ := by
  by_contra h
  apply not_integrable μ n hn t ht
  apply (lintegral_ofReal_ne_top_iff_integrable _ (.of_forall fun _ => (exp_pos _).le)).mp h
  have board : Measurable (readBoard (R:=Fin n) (C:=Fin n)) := by unfold readBoard; fun_prop
  have k : Measurable (fun z : Flat n n => (Selector.K (readBoard z):ℝ)) :=
    Measurable.of_discrete.comp (Selector.measurable_K.comp board)
  have f : Measurable (fun z : Flat n n => (passF μ z:ℝ)) := (measurable_passF μ).coe_nnreal_real
  apply Measurable.aestronglyMeasurable
  unfold score
  fun_prop

theorem gaussian (n : ℕ) (hn : 2≤n) (t : ℝ) (ht : 0<t) :
    (∫⁻ z, ENNReal.ofReal (exp (t*score (gaussianReal 0 1) n z)) ∂law (gaussianReal 0 1) n n)=⊤ := by
  letI : NoAtoms (gaussianReal 0 1) :=
    ⟨fun x => gaussianReal_absolutelyContinuous 0 (by norm_num) (measure_singleton x)⟩
  exact moment_eq_top _ n hn t ht

end GameUniqueness.DeletionExponentialMoment
