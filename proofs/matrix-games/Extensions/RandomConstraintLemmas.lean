import MatrixGames.ConvexHullBandLaw

/-! Transform cancellation, sign averaging and deletion certificates. -/
namespace GameUniqueness.Portable
open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

/-- A random conditional noise transform can be replaced by a scalar at its L¹ cost.
The test phase can depend arbitrarily on the retained state. -/
theorem transform_error {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (w k : Ω → ℂ) (q : ℂ) (hw : Integrable w P)
    (hwk : Integrable (fun x => w x * k x) P)
    (hk : Integrable (fun x => ‖k x - q‖) P) (phase : ∀ᵐ x ∂P, ‖w x‖ ≤ 1) :
    ‖(∫ x, w x * k x ∂P) - (∫ x, w x ∂P) * q‖ ≤ ∫ x, ‖k x - q‖ ∂P := by
  rw [← integral_mul_const, ← integral_sub hwk (hw.mul_const q)]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (.of_forall fun x => norm_nonneg _) hk
  filter_upwards [phase] with x h
  rw [← mul_sub, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) h

/-- Pointwise cancellation at each frequency where the limiting noise
transform is nonzero. A fixed-size conditioning step, when needed, is separate. -/
theorem cancel_transform (a b : ℕ → ℂ) (e : ℕ → ℝ) (A q : ℂ)
    (ha : Tendsto a atTop (𝓝 A)) (he : Tendsto e atTop (𝓝 0)) (hq : q ≠ 0)
    (error : ∀ n, ‖a n - b n * q‖ ≤ e n) : Tendsto b atTop (𝓝 (A/q)) := by
  have h : Tendsto (fun n => a n - b n * q) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg _) error he
  have hv := (ha.sub h).div_const q
  simpa [sub_sub_cancel, hq] using hv

/-- For any convex feasible region, including an arbitrary fixed polytope,
uniformly oriented constraints and independently retained symmetric slabs
have the same number of feasible patterns. -/
theorem feasible_pattern_count {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (f : Fin n → E →ₗ[ℝ] ℝ)
    (C : Set E) (hC : Convex ℝ C) :
    (∑ s, Bands.hit (BandLaw.choices false t f C s)) =
      ∑ s, Bands.hit (BandLaw.choices true t f C s) := by
  classical
  simpa only [BandLaw.count_formula, Bool.false_eq_true, if_false, if_true] using
    (Bands.signCount_eq_bandCount ht (List.ofFn f) C hC)

/-- The bound integrates the budgets of the candidates selected on the
retained data. Pointwise counts can be random, with arbitrary dependence on
the conditional hit probabilities. Only measurability of the event is needed. -/
theorem certificate_budget {D X J : Type*} [MeasurableSpace D] [MeasurableSpace X]
    (μ : Measure D) (ν : Measure X) [SFinite ν]
    (F : Set (D × X)) (hF : MeasurableSet F) (pool : D → Finset J)
    (hit : D → J → Set X) (budget : D → J → ℝ≥0∞)
    (covers : ∀ z ∈ F, ∃ j ∈ pool z.1, z.2 ∈ hit z.1 j)
    (small : ∀ d j, j ∈ pool d → ν (hit d j) ≤ budget d j) :
    (μ.prod ν) F ≤ ∫⁻ d, ∑ j ∈ pool d, budget d j ∂μ := by
  rw [Measure.prod_apply hF]
  apply lintegral_mono
  intro d
  calc
    _ ≤ ν (⋃ j ∈ pool d, hit d j) := by
      apply measure_mono
      intro x hx
      obtain ⟨j,hj,hx⟩ := covers (d,x) hx
      exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj,hx⟩⟩
    _ ≤ ∑ j ∈ pool d, ν (hit d j) := measure_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun j hj => small d j hj

/-- Multiple deletions share the same original sample. They need no joint
independence: each split separately must have the displayed product law. -/
theorem deleted_constraints {Ω D X J I : Type*} [Fintype I] [MeasurableSpace Ω]
    [MeasurableSpace D] [MeasurableSpace X] (P : Measure Ω)
    (μ : I → Measure D) (ν : I → Measure X) [∀ i, SFinite (ν i)]
    (split : I → Ω → D × X) (indep : ∀ i, MeasurePreserving (split i) P ((μ i).prod (ν i)))
    (bad ex : Set Ω) (F : I → Set (D × X)) (hF : ∀ i, MeasurableSet (F i))
    (detect : bad ⊆ ex ∪ ⋃ i, split i ⁻¹' F i)
    (pool : I → D → Finset J) (hit : I → D → J → Set X) (budget : I → D → J → ℝ≥0∞)
    (covers : ∀ i z, z ∈ F i → ∃ j ∈ pool i z.1, z.2 ∈ hit i z.1 j)
    (small : ∀ i d j, j ∈ pool i d → ν i (hit i d j) ≤ budget i d j) :
    P bad ≤ P ex + ∑ i, ∫⁻ d, ∑ j ∈ pool i d, budget i d j ∂μ i := by
  apply (measure_mono detect).trans
  apply (measure_union_le _ _).trans
  apply add_le_add_left
  apply (measure_iUnion_fintype_le P _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [(indep i).measure_preimage (hF i).nullMeasurableSet]
  exact certificate_budget _ _ _ (hF i) _ _ _ (covers i) (small i)

end GameUniqueness.Portable

namespace GameUniqueness.Portable.IntervalExample
open Set
open scoped BigOperators Classical

/-! An interval cut by independent uniformly oriented affine constraints.
For any number of distinct cut points inside the interval, exactly n+1
orientations leave a feasible point, out of the 2^n possible patterns. -/

private def separated {n : ℕ} (s : Fin n → Bool) : Prop :=
  ∀ i j, s i = false → s j = false → i=j

private theorem true_cons {n : ℕ} (s : Fin n → Bool) :
    separated (Fin.cons true s) ↔ separated s := by
  constructor
  · intro h i j hi hj
    exact Fin.succ_injective _ (h i.succ j.succ (by simpa using hi) (by simpa using hj))
  · intro h i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Fin.cons_succ]
    exact h _ _

private theorem false_cons {n : ℕ} (s : Fin n → Bool) :
    separated (Fin.cons false s) ↔ s = (fun _ => true) := by
  constructor
  · intro h
    funext i
    cases e : s i
    · have impossible := h 0 i.succ (by simp) (by simpa using e)
      exact (Fin.succ_ne_zero i impossible.symm).elim
    · rfl
  · rintro rfl i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp

private theorem separated_count (n : ℕ) :
    (∑ s : Fin n → Bool, if separated s then 1 else 0 : ℕ) = n+1 := by
  classical
  induction n with
  | zero =>
    have h (s : Fin 0 → Bool) : separated s := fun i => Fin.elim0 i
    simp [h]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp
      (fun s => if separated s then (1:ℕ) else 0),Fintype.sum_prod_type]
    change (∑ b : Bool, ∑ s : Fin n → Bool, if separated (Fin.cons b s) then 1 else 0) = _
    rw [Fintype.sum_bool]
    simp [true_cons,false_cons,ih,Nat.add_comm]

noncomputable def cut (c : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ ℝ - c • LinearMap.snd ℝ ℝ ℝ

private theorem retains {n : ℕ} (a b : ℝ) (ab : a≤b) (c : Fin n → ℝ)
    (inside : ∀ i, c i ∈ Icc a b) (distinct : Function.Injective c) (s : Fin n → Bool) :
    (BandLaw.choices true 0 (fun i => cut (c i)) (Icc a b ×ˢ {1}) s).Nonempty ↔ separated s := by
  constructor
  · rintro ⟨⟨x,y⟩,hxy,h⟩ i j hi hj
    have hy : y=1 := hxy.2
    subst y
    have equals (l : Fin n) (hl : s l=false) : x=c l := by
      have v := h l
      change (x,1) ∈ BandLaw.constraint true 0 (cut (c l)) (s l) at v
      simpa [BandLaw.constraint, hl, Bands.strip, Bands.lower, Bands.upper, cut,
        le_antisymm_iff, sub_nonpos, sub_nonneg] using v
    exact distinct ((equals _ hi).symm.trans (equals _ hj))
  · intro h
    by_cases e : ∃ i, s i=false
    · obtain ⟨i,hi⟩ := e
      refine ⟨(c i,1),⟨inside i,rfl⟩, fun j => ?_⟩
      cases hj : s j with
      | true => simp [BandLaw.constraint]
      | false =>
        have := h j i hj hi
        subst j
        simp [BandLaw.constraint,Bands.strip,Bands.lower,Bands.upper,cut]
    · refine ⟨(a,1),⟨⟨le_rfl,ab⟩,rfl⟩,fun j => ?_⟩
      cases hj : s j with
      | true => simp [BandLaw.constraint]
      | false => exact (e ⟨j,hj⟩).elim

/-- For independently fair orientations the feasibility probability is
(n+1)/2^n. The second coordinate, fixed to 1, homogenizes the affine cuts. -/
theorem interval_count {n : ℕ} {a b : ℝ} (ab : a≤b) (c : Fin n → ℝ)
    (inside : ∀ i, c i ∈ Icc a b) (distinct : Function.Injective c) :
    (∑ s, Bands.hit (BandLaw.choices false 0 (fun i => cut (c i)) (Icc a b ×ˢ {1}) s)) = n+1 := by
  rw [feasible_pattern_count le_rfl _ _ ((convex_Icc a b).prod (convex_singleton _))]
  simpa [Bands.hit, retains a b ab c inside distinct] using separated_count n

end GameUniqueness.Portable.IntervalExample

#print axioms GameUniqueness.Portable.transform_error
#print axioms GameUniqueness.Portable.cancel_transform
#print axioms GameUniqueness.Portable.feasible_pattern_count
#print axioms GameUniqueness.Portable.deleted_constraints
#print axioms GameUniqueness.Portable.IntervalExample.interval_count
