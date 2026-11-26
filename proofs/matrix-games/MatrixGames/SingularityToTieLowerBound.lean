import MatrixGames.SingularityToTieUpperBound

/-! Finite-size lower transfer from singular square matrices to tied games.
The shift by one handles even corank without a regularity assumption on the
distribution of the rank defect. -/
namespace GameUniqueness.SharpTieLower
open MeasureTheory Real ReverseTieRank Finset
open scoped ENNReal BigOperators

private theorem masks_real (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (n k : ℕ) (hn : 0<n) :
    (n.choose k : ℝ)^2*(4*(oddMass μ k).toReal) ≤
      4^n*(iidColumns μ n).real {b | boardValue hn b=0} := by
  letI : IsProbabilityMeasure (iidColumns μ n) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
  have f := ENNReal.pow_ne_top (n:=n) (show (2:ℝ≥0∞)≠∞ by norm_num)
  have u := ENNReal.toReal_mono (ENNReal.mul_ne_top f (ENNReal.mul_ne_top f (measure_ne_top _ _)))
    (equal_masks μ sym hn k)
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,ENNReal.toReal_ofNat] at u
  exact u.trans_eq (by rw [←mul_assoc,←mul_pow]; norm_num; rfl)

private theorem shift (n k d : ℕ) : n.choose k ≤ (n+d).choose (k+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ,Nat.add_succ,Nat.choose_succ_succ]
    omega

/-- A single equal-size mask and its one-step neighbor can detect either
parity of the corank, with a constant independent of its size. -/
theorem individual (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ ≠ Measure.dirac 0) :
    ∃ D>0, ∀ n d k : ℕ, (n.choose k:ℝ)^2 *
      (iidColumns μ (k+d)).real (TieRates.singular (k+d)) ≤
      D*(4^(n+d)*(iidColumns μ (n+d+1)).real {A | boardValue (by omega) A=0}) := by
  obtain ⟨L,hL,compare⟩ := real_singular_comparison μ sym nz
  refine ⟨1+L,by positivity,fun n d => ?_⟩
  let N := n+d+1
  let t := (iidColumns μ N).real {A | boardValue (show 0<N by dsimp [N]; omega) A=0}
  have one (k j : ℕ) (h : n.choose k≤N.choose j) :
      (n.choose k:ℝ)^2*(oddMass μ j).toReal ≤ 4^(n+d)*t := by
    have le : (n.choose k:ℝ)≤(N.choose j:ℝ) := by exact_mod_cast h
    have u := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) le 2)
      (show 0≤4*(oddMass μ j).toReal by positivity)).trans
      (masks_real μ sym N j (by dsimp [N]; omega))
    change _ ≤ 4^(n+d+1)*t at u
    rw [pow_succ (4:ℝ) (n+d)] at u
    linarith only [u]
  intro k
  change _ ≤ (1+L)*(4^(n+d)*t)
  have u := mul_le_mul_of_nonneg_left (compare (k+d)) (sq_nonneg (n.choose k:ℝ))
  have u₀ := one k (k+d) ((shift n k d).trans (Nat.choose_le_succ ..))
  have u₁ := mul_le_mul_of_nonneg_left (one k (k+d+1) (by simpa [N,Nat.add_assoc] using shift n k (d+1))) hL.le
  nlinarith only [u,u₀,u₁]

/-- Shifted binomial transform of all singular probabilities. The polynomial
factor preserves their diagonal exponential rate. -/
theorem diagonal_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ ≠ Measure.dirac 0) :
    ∃ D>0, ∀ n d : ℕ,
    (∑ k ∈ range (n+1), (n.choose k:ℝ)^2 *
      (iidColumns μ (k+d)).real (TieRates.singular (k+d))) ≤
      D*((n:ℝ)+1)*4^(n+d)*(iidColumns μ (n+d+1)).real {A | boardValue (by omega) A=0} := by
  obtain ⟨D,hD,each⟩ := individual μ sym nz
  refine ⟨D,hD,fun n d => ?_⟩
  apply (sum_le_sum (fun k (_ : k∈range (n+1)) => each n d k)).trans_eq
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

/-- The collision probability includes singular continuous and mixed laws
without enumerating their atoms. -/
noncomputable def collision (μ : Measure ℝ) := (μ.prod μ).real {z | z.1=z.2}
noncomputable def base (μ : Measure ℝ) := max (μ.real {0}) (collision μ)

theorem singular_lower (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ) (hN : 2≤N) :
    (base μ)^N ≤ (iidColumns μ N).real (TieRates.singular N) := by
  let ν := Measure.pi fun _ : Fin N => μ
  letI : IsProbabilityMeasure (iidColumns μ N) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
  let e := Fin.castLEEmb hN
  have ind : e 0 ≠ e 1 := fun h => (by decide : (0:Fin 2)≠1) (e.injective h)
  let R := {r : Fin N → ℝ | r (e 0)=r (e 1)}
  let Z := {r : Fin N → ℝ | r (e 0)=0}
  have restrict := (measurePreserving_piFinTwo (fun _ : Fin 2 => μ)).comp (TieRates.iid_restrict μ e)
  have r : ν.real R = collision μ := congrArg ENNReal.toReal
    (restrict.measure_preimage (measurableSet_eq_fun measurable_fst measurable_snd).nullMeasurableSet)
  have fst : MeasurePreserving Prod.fst (μ.prod μ) μ := ⟨measurable_fst,by simp⟩
  have z : ν.real Z = μ.real {0} := congrArg ENNReal.toReal
    ((fst.comp restrict).measure_preimage (measurableSet_singleton (0:ℝ)).nullMeasurableSet)
  have allrows (X : Set (Fin N → ℝ)) (imp : Set.univ.pi (fun _ : Fin N => X) ⊆ TieRates.singular N) :
      (ν.real X)^N ≤ (iidColumns μ N).real (TieRates.singular N) := by
    have b := measureReal_mono (μ:=iidColumns μ N) imp
    simpa only [iidColumns, measureReal_def, Measure.pi_pi, prod_const, card_univ, Fintype.card_fin,
      ENNReal.toReal_pow,ν] using b
  rcases le_total (μ.real {0}) (collision μ) with hl|hl
  · rw [base,max_eq_right hl,←r]
    apply allrows R
    exact fun A h => Matrix.det_zero_of_column_eq ind (fun j => h j (Set.mem_univ j))
  · rw [base,max_eq_left hl,←z]
    apply allrows Z
    exact fun A h => Matrix.det_eq_zero_of_column_eq_zero (e 0) (fun j => h j (Set.mem_univ j))

theorem base_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ ≠ Measure.dirac 0) :
    ∃ D>0, ∀ n : ℕ, (base μ)^2*(TieRates.transformedBase (base μ))^n ≤
      D*((n:ℝ)+1)^2*(iidColumns μ (n+2+1)).real {A | boardValue (by omega) A=0} := by
  obtain ⟨D,hD,H⟩ := diagonal_lower μ sym nz
  refine ⟨16*D,by positivity,fun n => ?_⟩
  let b := base μ
  let T := (iidColumns μ (n+2+1)).real {A | boardValue (by omega) A=0}
  have hb : 0≤b := le_max_of_le_left measureReal_nonneg
  have sum := (sum_le_sum (s:=range (n+1)) (fun k _ => mul_le_mul_of_nonneg_left
    (singular_lower μ (k+2) (by omega)) (sq_nonneg (n.choose k:ℝ)))).trans (H n 2)
  have Dg := (TieRates.diagonal_sandwich hb n).1
  change _ ≤ (∑ k ∈ range (n+1), (n.choose k:ℝ)^2*b^k)/4^n at Dg
  have q := (le_div_iff₀ (show 0<(4:ℝ)^n by positivity)).mp Dg
  rw [div_mul_eq_mul_div] at q
  have q' := mul_le_mul_of_nonneg_right ((div_le_iff₀ (show 0<(n:ℝ)+1 by positivity)).mp q) (sq_nonneg b)
  have factor (k : ℕ) : (n.choose k:ℝ)^2*(base μ)^(k+2) = ((n.choose k:ℝ)^2*b^k)*b^2 := by rw [pow_add]; ring
  simp_rw [factor] at sum
  rw [←sum_mul,pow_add (4:ℝ) n 2] at sum
  change _ ≤ D*((n:ℝ)+1)*(4^n*4^2)*T at sum
  have bound := mul_le_mul_of_nonneg_right sum (by positivity : 0≤(n:ℝ)+1)
  apply le_of_mul_le_mul_left (a:=(4:ℝ)^n) _ (by positivity)
  change _ ≤ 4^n*(16*D*((n:ℝ)+1)^2*T)
  nlinarith only [q',bound]

end GameUniqueness.SharpTieLower
