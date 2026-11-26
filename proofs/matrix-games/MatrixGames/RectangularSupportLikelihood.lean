import MatrixGames.FixedBoardSupportStrata

/-! Changes of law from a square board to a rectangle. The entire mark,
including the saddle value and both fresh-action passing probabilities,
is carried across every support stratum. -/
namespace GameUniqueness.RectangularDrift
open Set MeasureTheory ActualSupport PoissonBridge ActualDeletion Selector
open scoped ENNReal NNReal

noncomputable def state (μ : Measure ℝ) {n m : ℕ} (z : Flat n m) : State :=
  (mark μ (readBoard z), K (readBoard z))

theorem measurable_state (μ : Measure ℝ) [IsProbabilityMeasure μ] (n m : ℕ) :
    Measurable (state μ (n:=n) (m:=m)) := by
  have h : Measurable (readBoard (R:=Fin n) (C:=Fin m)) := by unfold readBoard; fun_prop
  exact ((mark_measurable μ).prodMk measurable_K).comp h

noncomputable def rectLaw (μ : Measure ℝ) (n m : ℕ) : Measure State :=
  (law μ n m).map (state μ)

private def event (μ : Measure ℝ) (n m k : ℕ) (D : Set State) : Set (Flat n m) :=
  {z | (mark μ (readBoard z),k) ∈ D ∧ K (readBoard z)=k ∧ colK (readBoard z)=k}

private theorem fixed_partition (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (n m : ℕ) (hn : 0<n) (hm' : 0<m) (D : Set State) (hD : MeasurableSet D) :
    rectLaw μ n m D = ∑' j : ℕ, law μ n m (event μ n m (j+1) D) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI : Nonempty (Fin m) := ⟨⟨0,hm'⟩⟩
  have hm : Measurable (readBoard (R := Fin n) (C := Fin m)) := by unfold readBoard; fun_prop
  have hd : Pairwise (fun i j : ℕ => Disjoint (event μ n m (i+1) D) (event μ n m (j+1) D)) :=
    fun _ _ hij => disjoint_left.mpr fun _ hi hj => hij (Nat.add_right_cancel (hi.2.1.symm.trans hj.2.1))
  have he (j) : MeasurableSet (event μ n m j D) := (((mark_measurable μ).comp hm).prodMk measurable_const hD).inter
    (((measurable_K.comp hm) (measurableSet_singleton j)).inter ((measurable_colK.comp hm) (measurableSet_singleton j)))
  rw [rectLaw,Measure.map_apply (measurable_state μ n m) hD,←measure_iUnion hd (fun i => he (i+1))]
  apply measure_congr
  filter_upwards [iid_atomless_unique_equal_support (R := Fin n) (C := Fin m) μ] with z hz
  obtain ⟨v,hv,p₀,q₀,hp,hq,hcard⟩ := hz
  let A := readBoard z
  obtain ⟨_,hr,hc⟩ := eq_of_unique (A := A) hv hp hq
  have eq : K A=colK A := by change (support _).card=(support _).card; rw [hr,hc,hcard]
  have positive : ∃ j, 0 < p A j := by
    by_contra! h
    have := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
    linarith [(optimal A).1.1.2]
  obtain ⟨j,hj⟩ := positive
  have hk : 0<K A := Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  apply propext
  change (mark μ A,K A) ∈ D ↔ z ∈ ⋃ j : ℕ, event μ n m (j+1) D
  rw [mem_iUnion]
  constructor
  · intro h
    refine ⟨K A-1,?_⟩
    change (mark μ A,K A-1+1) ∈ D ∧ K A=_ ∧ colK A=_
    rw [show K A-1+1=K A by omega]
    exact ⟨h,rfl,eq.symm⟩
  · rintro ⟨j,h⟩
    change (mark μ A,j+1) ∈ D ∧ K A=j+1 ∧ _ at h
    rw [h.2.1]; exact h.1


noncomputable def factor (n m : ℕ) (z : State) : ℝ≥0∞ :=
  (n.choose z.2 : ℝ≥0∞)*(m.choose z.2 : ℝ≥0∞)*
    ((z.1.1:ℝ≥0∞)^(n-z.2)*(z.1.2.1:ℝ≥0∞)^(m-z.2))

theorem measurable_factor (n m : ℕ) : Measurable (factor n m) := by
  apply measurable_from_prod_countable
  intro k
  unfold factor
  fun_prop

private theorem lintegral_base (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : State → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z,g z ∂coreBase μ = ∑' j : ℕ, ∫⁻ A in markedCore μ univ,
      g (mark μ A,j+1) ∂iid μ (Fin (j+1)) (Fin (j+1)) := by
  rw [coreBase,lintegral_sum_measure]
  exact tsum_congr fun j => lintegral_map hg ((mark_measurable μ).prodMk measurable_const)

/-- The core measure and the ordinary binomial extension factors describe
the exact Borel law of (F,G,V,K) on the original rectangular board. -/
theorem from_core (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    {n m : ℕ} (hn : 0<n) (hm : 0<m) :
    (coreBase μ).withDensity (factor n m) = rectLaw μ n m := by
  classical
  ext D hD
  let g := D.indicator (factor n m)
  have hg : Measurable g := (measurable_factor n m).indicator hD
  rw [withDensity_apply _ hD,←lintegral_indicator hD]
  change (∫⁻ z,g z ∂coreBase μ) = _
  rw [lintegral_base μ g hg,fixed_partition μ n m hn hm D hD]
  apply tsum_congr
  intro j
  let k := j+1
  have hk : 0<k := Nat.succ_pos _
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let Dk := (fun t : Mark => (t,k)) ⁻¹' D
  have hd : MeasurableSet Dk := (measurable_id.prodMk measurable_const) hD
  let E := (mark (R:=Fin k) (C:=Fin k) μ) ⁻¹' Dk
  have hE : MeasurableSet E := (mark_measurable μ) hd
  have heq : E ∩ markedCore μ univ = markedCore μ Dk := by
    ext A; simp [E,markedCore]; tauto
  have gi (A : Board (Fin k) (Fin k)) : g (mark μ A,k) =
      E.indicator (fun A => factor n m (mark μ A,k)) A := by
    by_cases h : (mark μ A,k)∈D <;> simp [g,E,Dk,h]
  change (∫⁻ A in markedCore μ univ,g (mark μ A,k) ∂iid μ (Fin k) (Fin k)) = _
  simp_rw [gi]
  rw [lintegral_indicator hE,Measure.restrict_restrict hE,heq]
  by_cases h : k≤n ∧ k≤m
  · let u := n-k
    let v := m-k
    have hu : k+u=n := Nat.add_sub_of_le h.1
    have hv : k+v=m := Nat.add_sub_of_le h.2
    have formula := iid_marked_support_formula (R:=Fin k) (C:=Fin k) (U:=Fin u) (V:=Fin v) μ Dk hd rfl
    simp only [Fintype.card_fin,Fintype.card_sum] at formula
    change cellProbability μ k u v Dk = _ at formula
    rw [canonical_cell_marked μ k u v hk Dk hd,hu,hv] at formula
    change _ = law μ n m (event μ n m k D)
    rw [show law μ n m (event μ n m k D) = _ from formula]
    dsimp only [factor,mark]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))]
  · have empty : event μ n m k D = ∅ := by
      ext z; simp only [mem_empty_iff_false,iff_false]; intro hit
      have hr := hit.2.1; have hc := hit.2.2
      change (support _).card=k at hr hc
      have h₁ := Finset.card_le_univ (support (p (readBoard z)))
      have h₂ := Finset.card_le_univ (support (q (readBoard z)))
      simp only [Fintype.card_fin] at h₁ h₂
      omega
    change _ = law μ n m (event μ n m k D)
    by_cases h' : n<k
    · simp [factor,Nat.choose_eq_zero_of_lt h',empty]
    · have h'' : m<k := by omega
      simp [factor,Nat.choose_eq_zero_of_lt h'',empty]

noncomputable def likelihood (n r s : ℕ) (z : State) : ℝ≥0∞ :=
  ((n+r).choose z.2 : ℝ≥0∞)/(n.choose z.2 : ℝ≥0∞) *
  ((n+s).choose z.2 : ℝ≥0∞)/(n.choose z.2 : ℝ≥0∞) *
  (z.1.1:ℝ≥0∞)^r * (z.1.2.1:ℝ≥0∞)^s

theorem measurable_likelihood (n r s : ℕ) : Measurable (likelihood n r s) := by
  apply measurable_from_prod_countable
  intro k
  unfold likelihood
  fun_prop

/-- Grow the square by any number of rows or by any number of columns.
For example, adding d rows multiplies the likelihood on a square support
of size k by choose(n+d,k)/choose(n,k) times F^d. -/
theorem square_to_rectangle (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    {n : ℕ} (hn : 0<n) (r s : ℕ) (one : r=0 ∨ s=0) :
    (fixedLaw μ n).withDensity (likelihood n r s) = rectLaw μ (n+r) (n+s) := by
  change (rectLaw μ n n).withDensity _ = _
  rw [←from_core μ hn hn,←from_core μ (by omega : 0<n+r) (by omega : 0<n+s),
    ←withDensity_mul _ (measurable_factor n n) (measurable_likelihood n r s)]
  congr 1
  funext z
  by_cases h : z.2≤n
  · have h0 : (n.choose z.2 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
    have ht := ENNReal.natCast_ne_top (n.choose z.2)
    have e : (n.choose z.2 : ℝ≥0∞)*(n.choose z.2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel h0 ht
    simp only [Pi.mul_apply,factor,likelihood,div_eq_mul_inv,show n+r-z.2=n-z.2+r by omega,
      show n+s-z.2=n-z.2+s by omega,pow_add]
    calc
      _ = ((n.choose z.2 : ℝ≥0∞)*(n.choose z.2 : ℝ≥0∞)⁻¹)*
          ((n.choose z.2 : ℝ≥0∞)*(n.choose z.2 : ℝ≥0∞)⁻¹)*
          (((n+r).choose z.2 : ℝ≥0∞)*((n+s).choose z.2 : ℝ≥0∞)*
          (((z.1.1:ℝ≥0∞)^(n-z.2)*(z.1.1:ℝ≥0∞)^r)*
           ((z.1.2.1:ℝ≥0∞)^(n-z.2)*(z.1.2.1:ℝ≥0∞)^s))) := by ac_rfl
      _ = _ := by rw [e,one_mul,one_mul]
  · have hz := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)
    rcases one with rfl|rfl <;> simp [factor,likelihood,hz]

open Real Finset
open scoped BigOperators

private theorem log_remainder {x : ℝ} (h : |x|≤1/2) :
    |log (1+x)-x| ≤ 2*x^2 := by
  have H := Real.abs_log_sub_add_sum_range_le (x:=-x) (by rw [abs_neg]; linarith) 1
  norm_num [sub_neg_eq_add,abs_neg] at H
  have d : 0<1-|x| := by linarith
  rw [show log (1+x)-x = -x+log (1+x) by ring]
  apply H.trans
  apply (div_le_iff₀ d).mpr
  nlinarith [mul_nonneg (sq_nonneg x) (show 0≤1/2-|x| by linarith)]

private theorem factor_error (q x h : ℝ) (hq : 0<q) (hx : 0≤x)
    (small : |h|≤1/2) (sx : x≤1/2) (sd : x/q≤1/2) :
    |log ((q*(1+h))/((q+x)/(1+x))) - (h+x-x/q)| ≤
      2*(h^2+x^2+(x/q)^2) := by
  have hp : 0<1+h := by have := (abs_le.mp small).1; linarith
  have hy : 0 ≤ x/q := div_nonneg hx hq.le
  have form : ((q*(1+h))/((q+x)/(1+x)))=(1+h)*(1+x)/(1+x/q) := by
    field_simp; ring
  rw [form, log_div (by positivity) (by positivity),log_mul hp.ne' (by positivity)]
  have h₁ := log_remainder small
  have h₂ := log_remainder ((abs_of_nonneg hx).symm ▸ sx)
  have h₃ := log_remainder ((abs_of_nonneg hy).symm ▸ sd)
  rw [show log (1+h)+log (1+x)-log (1+x/q)-(h+x-x/q) =
      (log (1+h)-h)+(log (1+x)-x)-(log (1+x/q)-x/q) by ring]
  calc
    _ ≤ |(log (1+h)-h)+(log (1+x)-x)|+|log (1+x/q)-x/q| := abs_sub _ _
    _ ≤ _ := by have := abs_add_le (log (1+h)-h) (log (1+x)-x); linarith

/-- Quantitative second-order log-likelihood with uniform remainder.
Here q=1−k/n and the fresh passing probability is q(1+h). -/
theorem log_up_expansion (n d : ℕ) (q h : ℝ) (hn : 0<n) (hq : 0<q)
    (small : |h|≤1/2) (sd : (d:ℝ)/n≤1/2) (sdq : (d:ℝ)/n/q≤1/2) :
    |log (DeletionTail.up n d q (q*(1+h))) -
      (d*h+(d:ℝ)*(d+1)/(2*n)*(1-1/q))| ≤
    2*d*(h^2+((d:ℝ)/n)^2+((d:ℝ)/n/q)^2) := by
  have npos : 0<(n:ℝ) := by exact_mod_cast hn
  have hp : 0<1+h := by have := (abs_le.mp small).1; linarith
  let x := fun j : ℕ => ((j:ℝ)+1)/n
  let f := fun j => q*(1+h)/((q+x j)/(1+x j))
  let t := fun j => h+x j-x j/q
  have xp (j) : 0≤x j := by dsimp [x]; positivity
  have xn {j} (hj : j∈range d) : x j≤(d:ℝ)/n :=
    div_le_div_of_nonneg_right (by exact_mod_cast (show j+1≤d from mem_range.mp hj)) npos.le
  have sumid (k : ℕ) : (∑ j ∈ range k, ((j:ℝ)+1))=(k:ℝ)*(k+1)/2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih]; push_cast; ring
  have sumx : ∑ j ∈ range d, x j=(d:ℝ)*(d+1)/(2*n) := by
    dsimp only [x]
    rw [←Finset.sum_div,sumid]
    ring
  have sumt : ∑ j ∈ range d, t j = d*h+(d:ℝ)*(d+1)/(2*n)*(1-1/q) := by
    simp only [t,sum_sub_distrib,sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      ←Finset.sum_div,sumx]; ring
  change |log (∏ j ∈ range d,f j)-_|≤_
  rw [log_prod _ _ (fun j _ => by dsimp [f]; have := xp j; positivity),←sumt,←sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ j ∈ range d, 2*(h^2+((d:ℝ)/n)^2+((d:ℝ)/n/q)^2) := by
      apply sum_le_sum
      intro j hj
      have xle := xn hj
      have y:= div_le_div_of_nonneg_right xle hq.le
      have H := factor_error q (x j) h hq (xp j) small (xle.trans sd) (y.trans sdq)
      apply H.trans
      gcongr
    _ = _ := by simp; ring

open ActualSupport PoissonBridge ActualDeletion

/-- The one-sided density on a feasible support is the rising-factorial
product expanded above. No division by a possibly zero passing probability
is needed in the exact density. -/
theorem row_likelihood_eq_up {n d : ℕ} (hn : 0<n) (z : State) (hk : z.2≤n)
    (hf : 0<z.1.1) :
    (likelihood n d 0 z).toReal = DeletionTail.up n d (1-(z.2:ℝ)/n) z.1.1 := by
  have c : (0:ℝ)<n.choose z.2 := by exact_mod_cast Nat.choose_pos hk
  have p : (0:ℝ)<z.1.1 := hf
  have I := ActualDeletion.weight_up n z.2 d hn hk z.1.1
  simp only [ActualDeletion.weight,show n+d-z.2=n-z.2+d by omega,pow_add] at I
  simp only [likelihood,Nat.add_zero,pow_zero,mul_one,ENNReal.toReal_div,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.coe_toReal,ENNReal.toReal_natCast]
  have ne := (pow_pos p (n-z.2)).ne'
  generalize eU : DeletionTail.up n d (1-(z.2:ℝ)/n) z.1.1 = U at I ⊢
  field_simp [c.ne']
  apply mul_right_cancel₀ ne
  linear_combination I * (-1)

open Filter Topology

/-- Along any critical sequence, adding d rows has log likelihood
2δS − δ²/2, where S is the old board's row score. -/
theorem log_up_critical (N d : ℕ → ℕ) (q S : ℕ → ℝ) (δ a : ℝ)
    (large : Tendsto N atTop atTop)
    (dims : Tendsto (fun i => (d i:ℝ)/sqrt (N i)) atTop (𝓝 δ))
    (center : Tendsto q atTop (𝓝 (1/2))) (scores : Tendsto S atTop (𝓝 a)) :
    Tendsto (fun i => log (DeletionTail.up (N i) (d i) (q i) (q i+S i/sqrt (N i))))
      atTop (𝓝 (2*δ*a-δ^2/2)) := by
  let p := fun i => (d i:ℝ)/sqrt (N i)
  let t := fun i => 1/sqrt (N i)
  let H := fun i => S i/q i
  have P : Tendsto p atTop (𝓝 δ) := dims
  have roots : Tendsto (fun i => sqrt (N i)) atTop atTop := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0<1/(2:ℝ))).comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp large)
  have T : Tendsto t atTop (𝓝 0) := tendsto_const_nhds.div_atTop roots
  have HS : Tendsto H atTop (𝓝 (a/(1/2))) := scores.div center (by norm_num)
  have Q : Tendsto (fun i => 1/q i) atTop (𝓝 (1/(1/2))) := tendsto_const_nhds.div center (by norm_num)
  have hsmall : Tendsto (fun i => H i*t i) atTop (𝓝 0) := by simpa using HS.mul T
  have dsmall : Tendsto (fun i => p i*t i) atTop (𝓝 0) := by simpa using P.mul T
  have dqsmall : Tendsto (fun i => p i*t i/q i) atTop (𝓝 0) := by simpa using dsmall.div center (by norm_num)
  let main := fun i => p i*H i+p i*(p i+t i)/2*(1-1/q i)
  have main_lim : Tendsto main atTop (𝓝 (2*δ*a-δ^2/2)) := by
    convert (P.mul HS).add (((P.mul (P.add T)).div_const 2).mul (tendsto_const_nhds.sub Q)) using 2
    ring
  let rem := fun i => 2*(p i*t i)*(H i^2+p i^2+(p i/q i)^2)
  have rem_lim : Tendsto rem atTop (𝓝 0) := by
    simpa [rem] using (dsmall.const_mul 2).mul (((HS.pow 2).add (P.pow 2)).add ((P.div center (by norm_num)).pow 2))
  let L := fun i => log (DeletionTail.up (N i) (d i) (q i) (q i+S i/sqrt (N i)))
  have approx : Tendsto (fun i => L i-main i) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ rem_lim
    filter_upwards [large.eventually_gt_atTop 0, center.eventually_const_lt (by norm_num : (0:ℝ)<1/2),
      hsmall.abs.eventually_le_const (by norm_num : |(0:ℝ)|<1/2),
      dsmall.eventually_le_const (by norm_num : (0:ℝ)<1/2),dqsmall.eventually_le_const (by norm_num : (0:ℝ)<1/2)]
      with i Npos qpos hsm dsm qsm
    have npos : (0:ℝ)<N i := by exact_mod_cast Npos
    let r := sqrt (N i)
    have rpos : 0<r := sqrt_pos.mpr npos
    have rr : r^2=(N i:ℝ) := sq_sqrt npos.le
    have drep : (d i:ℝ)=p i*r := (div_mul_cancel₀ _ rpos.ne').symm
    have nrep : (d i:ℝ)/N i=p i*t i := by
      change _ = p i*(1/r)
      rw [drep,←rr]; field_simp; ring
    have f : q i+S i/r=q i*(1+H i*t i) := by
      dsimp only [H,t]; change q i+S i/r=q i*(1+S i/q i*(1/r))
      field_simp [rpos.ne',qpos.ne']; ring
    have b := log_up_expansion (N i) (d i) (q i) (H i*t i) Npos qpos hsm
      (nrep.trans_le dsm) (by rw [nrep]; exact qsm)
    change ‖log (DeletionTail.up (N i) (d i) (q i) (q i+S i/r))-main i‖ ≤ _
    rw [Real.norm_eq_abs,f]
    have mid : (d i:ℝ)*(H i*t i)+(d i:ℝ)*(d i+1)/(2*N i)*(1-1/q i)=main i := by
      dsimp only [main]; change _ = p i*H i + p i*(p i+1/r)/2*(1-1/q i)
      change (d i:ℝ)*(H i*(1/r))+(d i:ℝ)*(d i+1)/(2*N i)*(1-1/q i)=_
      rw [drep,←rr]; field_simp; ring
    rw [←mid]
    apply b.trans_eq
    change 2*(d i:ℝ)*((H i*(1/r))^2+((d i:ℝ)/N i)^2+((d i:ℝ)/N i/q i)^2) =
      2*(p i*(1/r))*(H i^2+p i^2+(p i/q i)^2)
    rw [drep,←rr]; field_simp [rpos.ne',qpos.ne']; ring
  simpa [L] using (approx.add main_lim)

end GameUniqueness.RectangularDrift
