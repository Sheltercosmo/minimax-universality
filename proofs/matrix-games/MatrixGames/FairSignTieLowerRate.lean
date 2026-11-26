import MatrixGames.SingularityToTieLowerBound

/-! Exponential lower rates for actual zero-valued square games. -/
namespace GameUniqueness.FairTieBase
open MeasureTheory ProbabilityTheory Real Filter SharpTieLower SymmetricEndpoint
open scoped Topology ENNReal

noncomputable def ties (μ : Measure ℝ) (N : ℕ) :=
  if h : 0<N then (iidColumns μ N).real {A | boardValue h A=0} else 0

noncomputable def root (μ : Measure ℝ) (N : ℕ) := (ties μ N)^(1/(N:ℝ))

private theorem nonneg (μ : Measure ℝ) (N : ℕ) : 0≤ties μ N := by
  unfold ties
  split <;> first | exact measureReal_nonneg | exact le_rfl

private theorem root_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ) : root μ N≤1 := by
  letI : IsProbabilityMeasure (iidColumns μ N) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
  apply Real.rpow_le_one (nonneg μ N) _ (by positivity)
  unfold ties
  split <;> first | exact measureReal_le_one | norm_num

/-- Every strictly smaller proposed base is eventually a lower bound, at all
dimensions and without any sharp square-singularity rate assumption. -/
theorem eventually_root (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ≠Measure.dirac 0)
    (hb : 0<base μ) {a : ℝ} (ha : a<TieRates.transformedBase (base μ)) :
    ∀ᶠ N : ℕ in atTop, a≤root μ N := by
  by_cases hpos : 0<a
  · let L := TieRates.transformedBase (base μ)
    have hL : 0<L := hpos.trans ha
    obtain ⟨D,hD,H⟩ := base_lower μ sym nz
    have cv := tendsto_pow_const_mul_const_pow_of_lt_one 2
      (div_nonneg hpos.le hL.le) ((div_lt_one hL).2 ha)
    obtain ⟨M,hM⟩ := eventually_atTop.1 (cv.eventually_lt_const
      (show 0<(base μ)^2/(4*D*a^3) by positivity))
    filter_upwards [eventually_ge_atTop (M+4)] with N hN
    let n := N-3
    have eqn : N=n+2+1 := by dsimp [n]; omega
    have hn : 1≤n := by dsimp [n]; omega
    have hm := hM n (by dsimp [n]; omega)
    have Npos : 0<N := by omega
    rw [root,one_div,Real.le_rpow_inv_iff_of_pos hpos.le (nonneg ..) (Nat.cast_pos.mpr Npos),Real.rpow_natCast]
    have low := H n
    change _ ≤ D*((n:ℝ)+1)^2 * (iidColumns μ (n+2+1)).real _ at low
    have tt : ties μ N = (iidColumns μ (n+2+1)).real {A | boardValue (Nat.succ_pos _) A=0} :=
      (congrArg (ties μ) eqn).trans (by simp [ties])
    rw [←tt] at low
    rw [div_pow] at hm
    have r := (lt_div_iff₀ (by positivity : 0<4*D*a^3)).mp hm
    have r' := mul_le_mul_of_nonneg_right r.le (pow_nonneg hL.le n)
    have cancel : ((n:ℝ)^2*(a^n/L^n)*(4*D*a^3))*L^n = 4*D*(n:ℝ)^2*a^(n+2+1) := by
      rw [pow_add,pow_add]
      field_simp [hL.ne']; ring
    rw [cancel] at r'
    apply le_of_mul_le_mul_left (a:=D*((n:ℝ)+1)^2) _ (by positivity)
    have hnr : (1:ℝ)≤n := by exact_mod_cast hn
    have poly : ((n:ℝ)+1)^2 ≤ 4*(n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
    have rr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left poly hD.le) (pow_nonneg hpos.le (n+2+1))
    rw [eqn]
    exact (rr.trans ((by convert r' using 1; ring) : _ ≤ (base μ)^2*L^n)).trans (by rwa [←eqn])
  · exact .of_forall fun n => (le_of_not_gt hpos).trans (Real.rpow_nonneg (nonneg μ n) _)

theorem liminf_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ≠Measure.dirac 0)
    (hb : 0<base μ) : TieRates.transformedBase (base μ)≤liminf (root μ) atTop := by
  have bd : atTop.IsBoundedUnder (·≥·) (root μ) := by
    refine ⟨0,?_⟩
    change ∀ᶠ n : ℕ in atTop, 0≤root μ n
    exact .of_forall fun n => Real.rpow_nonneg (nonneg μ n) _
  apply (le_liminf_iff' (isCoboundedUnder_ge_of_le _ (root_le_one μ)) bd).2
  intro a ha
  exact eventually_root μ sym nz hb ha

theorem fair_collision : collision fairSigns=1/2 := by
  let E := {z : ℝ×ℝ | z.1=z.2}
  have hm : MeasurableSet E := measurableSet_eq_fun measurable_fst measurable_snd
  have pre (x : ℝ) : Prod.mk x ⁻¹' E={x} := by ext y; exact eq_comm
  change ((fairSigns.prod fairSigns) E).toReal=1/2
  rw [Measure.prod_apply hm]
  simp_rw [pre]
  have mass (x : ℝ) (h : x=1 ∨ x= -1) : fairSigns {x}=(2:ℝ≥0∞)⁻¹ := by
    rcases h with rfl|rfl <;> norm_num [fairSigns,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]
  change (∫⁻ x, fairSigns {x} ∂((2:ℝ≥0∞)⁻¹ • Measure.dirac 1 + (2:ℝ≥0∞)⁻¹ • Measure.dirac (-1))).toReal=1/2
  rw [lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,lintegral_dirac,lintegral_dirac,
    mass 1 (Or.inl rfl),mass (-1) (Or.inr rfl)]
  change ((2:ℝ≥0∞)⁻¹*2⁻¹+2⁻¹*2⁻¹).toReal=1/2
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul]

theorem fair_base : base fairSigns=1/2 := by
  have zero : fairSigns.real {0}=0 := by
    norm_num [measureReal_def,fairSigns,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]
  rw [base,zero,fair_collision,max_eq_right (by norm_num)]

private theorem fair_nonzero : fairSigns ≠ Measure.dirac 0 := by
  intro h
  have hz := congrArg (fun μ : Measure ℝ => μ {0}) h
  norm_num [fairSigns,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)] at hz

theorem fair_transform : TieRates.transformedBase (base fairSigns)=(3+2*sqrt 2)/8 := by
  rw [fair_base,TieRates.transformedBase]
  have e : sqrt (1/2:ℝ)=sqrt 2/2 := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by norm_num),div_pow,sq_sqrt (by norm_num)]
    norm_num
  rw [e]
  nlinarith [sq_sqrt (by norm_num : 0≤(2:ℝ))]

theorem fair_liminf : (3+2*sqrt 2)/8 ≤ liminf (root fairSigns) atTop := by
  rw [←fair_transform]
  exact liminf_lower fairSigns fairSigns_symmetric fair_nonzero (by rw [fair_base]; norm_num)

/-- A sharp square-singularity upper rate for the cell law suffices to identify
the full exponential rate of actual zero-valued square games. -/
theorem tendsto_of_singularity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ≠Measure.dirac 0)
    (hb : 0<base μ) (hb' : base μ<1)
    (sing : ∀ b : ℝ, base μ<b → b<1 → ∃ C>0, ∀ k : ℕ,
      (iidColumns μ k).real (TieRates.singular k) ≤ C*b^k) :
    Tendsto (root μ) atTop (𝓝 (TieRates.transformedBase (base μ))) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨a',haa',ha'⟩ := exists_between ha
    filter_upwards [eventually_root μ sym nz hb ha'] with n h using haa'.trans_le h
  · intro a ha
    let L := TieRates.transformedBase
    have hcont : Continuous L := by
      change Continuous (fun x : ℝ => (1+sqrt x)^2/4)
      fun_prop
    have hL (x : ℝ) : 0<L x := by dsimp [L,TieRates.transformedBase]; positivity
    have ha₀ : 0<a := (hL (base μ)).trans ha
    obtain ⟨δ,hδ,near⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x:=base μ))
      (a-L (base μ)) (sub_pos.mpr ha)
    obtain ⟨b,lo,hi⟩ := exists_between (lt_min hb' (lt_add_of_pos_right _ hδ))
    have lt1 := hi.trans_le (min_le_left ..)
    have distb : dist b (base μ)<δ := by
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr lo)]
      linarith only [hi.trans_le (min_le_right ..)]
    have q := near distb
    rw [Real.dist_eq,abs_lt] at q
    have hba : L b<a := by linarith only [q.2]
    obtain ⟨C,hC,H⟩ := sing b lo lt1
    have cv := tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (hL b).le ha₀.le) ((div_lt_one ha₀).2 hba)
    filter_upwards [cv.eventually_lt_const (show 0<1/(4*C) by positivity),
      eventually_gt_atTop (0:ℕ)] with n small hn
    have le := SharpTieUpper.transfer μ sym hC.le (hb.trans lo).le lt1.le H hn hn
    have square : (((1+sqrt b)/2)^n:ℝ)*((1+sqrt b)/2)^n=(L b)^n := by
      rw [←mul_pow]; congr 1; dsimp [L,TieRates.transformedBase]; ring
    rw [mul_assoc,square] at le
    rw [root,one_div,Real.rpow_inv_lt_iff_of_pos (nonneg μ n) ha₀.le (Nat.cast_pos.mpr hn),
      Real.rpow_natCast]
    have t : ties μ n≤4*C*L b^n := by simpa [ties,hn,RectangularBand.iid,iidColumns] using le
    apply t.trans_lt
    rw [div_pow] at small
    have h := (lt_div_iff₀ (by positivity : 0<4*C)).mp small
    rw [div_mul_eq_mul_div] at h
    simpa [mul_comm] using (div_lt_iff₀ (pow_pos ha₀ n)).mp h

/-- The matching fair-sign upper rate remains an explicit premise. -/
theorem fair_tendsto_of_singularity
    (sing : ∀ b : ℝ, 1/2<b → b<1 → ∃ C>0, ∀ k : ℕ,
      (iidColumns fairSigns k).real (TieRates.singular k) ≤ C*b^k) :
    Tendsto (root fairSigns) atTop (𝓝 ((3+2*sqrt 2)/8)) := by
  rw [←fair_transform]
  apply tendsto_of_singularity _ fairSigns_symmetric fair_nonzero <;> rw [fair_base]
  · norm_num
  · norm_num
  · exact sing

end GameUniqueness.FairTieBase
