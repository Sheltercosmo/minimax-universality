import MatrixGames.RareEntryCoupling
import MatrixGames.RareEventValueMomentBounds

/-! Finite-size comparison of unbounded value moments for two coupled iid
boards. The cost applies even when the entries have no moments above two. -/
namespace GameUniqueness.SlowMomentCoupling
open MeasureTheory ProbabilityTheory Real ActualDeletion ActualSupport Set

private noncomputable def test (n : ℕ) (s : ℝ) (z : Flat n n) := |ScoreInversion.scaledValue z|^s

noncomputable def moment (μ : Measure ℝ) (n : ℕ) (s : ℝ) :=
  ∫ z : Flat n n, |ScoreInversion.scaledValue z|^s ∂law μ n n

private theorem mtest (n : ℕ) {s : ℝ} (hs : 0≤s) : Measurable (test n s) := by
  have v : Measurable (@ScoreInversion.scaledValue n) :=
    measurable_const.mul (Selector.measurable_v.comp (by unfold readBoard; fun_prop))
  exact (Real.continuous_rpow_const hs).measurable.comp (continuous_abs.measurable.comp v)

private def read {n : ℕ} (b : Fin n → Fin n → ℝ) : Flat n n := fun ij => b ij.2 ij.1

private theorem pres (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving read (iidColumns μ n) (law μ n n) :=
  (iidColumns_flatten μ n).comp (iidColumns_transpose μ n)

private theorem value {n : ℕ} (hn : 0<n) (b : Fin n → Fin n → ℝ) :
    ScoreInversion.scaledValue (read b)=(n:ℝ)*boardValue hn b := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨p,q,hp,hq⟩ := boardValue_spec hn b
  exact congrArg (fun x : ℝ => (n:ℝ)*x)
    (saddle_value_unique (Selector.optimal (readBoard (read b))).1 (Selector.optimal _).2 hp hq)

theorem moment_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0<n) (s : ℝ) (hs : 0≤s) :
    moment μ n s = ∫ b, |(n:ℝ)*boardValue hn b|^s ∂iidColumns μ n := by
  change (∫ z, test n s z ∂law μ n n)=_
  have p := pres μ n
  rw [←p.map_eq,integral_map p.measurable.aemeasurable (mtest n hs).aestronglyMeasurable]
  simp only [test,value hn]

private theorem bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (h₂ : Integrable (fun x:ℝ => x^2) μ)
    (unit : (∫ x:ℝ,x^2 ∂μ)≤1) {n : ℕ} (hn : 0<n) (s : ℝ) (hs : 0≤s) (sn : s≤(2*n:ℕ)) :
    Integrable (test n s) (law μ n n) ∧ (∫ z, test n s z ∂law μ n n) ≤3*(n:ℝ)^(3*s/2) := by
  have H := iid_scaled_moment_polynomial μ h₂ unit hn s hs sn
  refine ⟨((pres μ n).integrable_comp (mtest n hs).aestronglyMeasurable).mp ?_,(moment_eq μ hn s hs).le.trans H.2⟩
  simpa only [Function.comp_def,test,value hn] using H.1

private theorem clip_error (μ : Measure ℝ) [IsProbabilityMeasure μ] (h₂ : Integrable (fun x:ℝ => x^2) μ)
    (unit : (∫ x:ℝ,x^2 ∂μ)≤1) {n : ℕ} (hn : 0<n) (s : ℝ) (hs : 0<s) (sn : s≤(n:ℝ))
    (T : ℝ) (hT : 0<T) :
    |moment μ n s-(∫ z, min T (test n s z) ∂law μ n n)| ≤3*(n:ℝ)^(3*s)/T := by
  let P := law μ n n
  letI : IsProbabilityMeasure P := by dsimp [P,law]; infer_instance
  let f := test n s
  have fi : Integrable f P := (bound μ h₂ unit hn s hs.le (by push_cast; linarith)).1
  have H := bound μ h₂ unit hn (2*s) (by positivity) (by push_cast; linarith)
  have eqn (z) : test n (2*s) z = f z^2 := by
    dsimp only [test,f]
    rw [show 2*s=s*(2:ℕ) by push_cast; ring,Real.rpow_mul (abs_nonneg _),Real.rpow_natCast]
  rw [show test n (2*s)=(fun z => f z^2) from funext eqn,show 3*(2*s)/2=3*s by ring] at H
  have sqi : Integrable (fun z => (f z)^2) P := H.1
  let g := fun z => min T (f z)
  have gi : Integrable g P :=
    (integrable_const T).mono' ((measurable_const.min (mtest n hs.le)).aestronglyMeasurable)
      (.of_forall fun z => by
        have pos : 0≤f z := Real.rpow_nonneg (abs_nonneg _) _
        change ‖min T (f z)‖ ≤ T
        rw [Real.norm_eq_abs,abs_of_nonneg (le_min hT.le pos)]
        exact min_le_left ..)
  have point (z) : f z ≤ g z+(f z)^2/T := by
    rcases le_total (f z) T with h|h
    · simp only [g,min_eq_right h]; linarith [div_nonneg (sq_nonneg (f z)) hT.le]
    · rw [show g z=T from min_eq_left h]
      apply le_trans _ (le_add_of_nonneg_left hT.le)
      rw [le_div_iff₀ hT]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (hT.le.trans h)]
  have low : (∫ z, g z ∂P) ≤ ∫ z, f z ∂P := integral_mono gi fi (fun z => min_le_right ..)
  have high := integral_mono fi (gi.add (sqi.div_const T)) point
  change _ ≤ ∫ z,g z+(f z)^2/T ∂P at high
  rw [integral_add gi (sqi.div_const T),integral_div] at high
  change |(∫ z,f z ∂P)-(∫ z,g z ∂P)| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr low)]
  exact (by linarith only [high] : (∫ z,f z ∂P)-(∫ z,g z ∂P) ≤ (∫ z,(f z)^2 ∂P)/T).trans
    (div_le_div_of_nonneg_right H.2 hT.le)

/-- Both entries are observed on the same cell probability space. The bound
uses only second moments and a cell disagreement probability. -/
theorem compare {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {X Y : Ω→ℝ}
    (mx : MeasurePreserving X P μ) (my : MeasurePreserving Y P ν)
    (hμ : Integrable (fun x:ℝ => x^2) μ) (hν : Integrable (fun x:ℝ => x^2) ν)
    (vμ : (∫ x:ℝ,x^2 ∂μ)≤1) (vν : (∫ x:ℝ,x^2 ∂ν)≤1)
    {n : ℕ} (hn : 0<n) (s : ℝ) (hs : 0<s) (sn : s≤(n:ℝ)) (T : ℝ) (ht : 0<T) :
    |moment μ n s-moment ν n s| ≤ 2*(n:ℝ)^2*P.real {z | X z≠Y z}*T+6*(n:ℝ)^(3*s)/T := by
  let g := fun z => min T (test n s z)
  have htest := SlowRate.bounded_test (I:=Fin n×Fin n) mx my g (measurable_const.min (mtest n hs.le))
    ht.le (fun z => ⟨le_min ht.le (Real.rpow_nonneg (abs_nonneg _) _),min_le_left ..⟩)
  let m₁ := ∫ z,g z ∂law μ n n
  let m₂ := ∫ z,g z ∂law ν n n
  simp only [sub_zero,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at htest
  have H : |m₁-m₂| ≤ T*((n:ℝ)*n)*P.real {z | X z≠Y z} := htest
  have A := abs_sub_le (moment μ n s) m₁ (moment ν n s)
  have B := abs_sub_le m₁ m₂ (moment ν n s)
  have U := clip_error μ hμ vμ hn s hs sn T ht
  have V := clip_error ν hν vν hn s hs sn T ht
  change |moment μ n s-m₁|≤_ at U
  change |moment ν n s-m₂|≤_ at V
  rw [abs_sub_comm] at V
  have nn : 0≤T*((n:ℝ)*n)*P.real {z | X z≠Y z} := by positivity
  apply (A.trans (add_le_add U (B.trans (add_le_add H V)))).trans
  calc
    _ ≤ 3*(n:ℝ)^(3*s)/T + ((T*(n*n)*P.real {z | X z≠Y z}+T*(n*n)*P.real {z | X z≠Y z})+
        3*(n:ℝ)^(3*s)/T) := by push_cast; linarith only [nn]
    _ = _ := by push_cast; ring

end GameUniqueness.SlowMomentCoupling
