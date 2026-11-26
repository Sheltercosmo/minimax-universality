import MatrixGames.BinomialSingularityTransform
import MatrixGames.ResidualMatrixNormBounds
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Data.Rat.Cast.CharZero

/-! Specialization of a countable alphabet of polynomial payoffs. -/
namespace GameUniqueness.AlgebraicCuts
open MvPolynomial Set MeasureTheory
open scoped Classical

variable {J : Type*}

noncomputable def value (a : ℕ → ℝ) (p : MvPolynomial ℕ ℚ) : ℝ := aeval a p

/-- Extend evaluation at b to a Borel function on the reals by assigning zero
outside the countable source alphabet. Duplicate polynomial labels are allowed. -/
noncomputable def specialize (a b : ℕ → ℝ) (word : J → MvPolynomial ℕ ℚ) (x : ℝ) : ℝ :=
  if h : ∃ j, value a (word j) = x then value b (word h.choose) else 0

theorem measurable_specialize [Countable J] (a b : ℕ → ℝ) (word : J → MvPolynomial ℕ ℚ) :
    Measurable (specialize a b word) := by
  apply (measurable_const (a := (0:ℝ))).measurable_of_countable_ne
  apply (Set.countable_range (fun j => value a (word j))).mono
  intro x hx
  by_contra h
  exact hx (by simp [specialize,show ¬∃ j, value a (word j)=x from h])

theorem specialize_value {a : ℕ → ℝ} (ha : AlgebraicIndependent ℚ a)
    (b : ℕ → ℝ) (word : J → MvPolynomial ℕ ℚ) (j : J) :
    specialize a b word (value a (word j)) = value b (word j) := by
  have h : ∃ l, value a (word l) = value a (word j) := ⟨j,rfl⟩
  rw [specialize,dif_pos h,ha h.choose_spec]

/-- A singular matrix whose entries are polynomial payoffs on an algebraically
independent sequence remains singular under every simultaneous specialization. -/
theorem preserves {a : ℕ → ℝ} (ha : AlgebraicIndependent ℚ a) (b : ℕ → ℝ)
    (word : J → MvPolynomial ℕ ℚ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (alphabet : ∀ i j, ∃ l, value a (word l) = A i j) (hA : A.det=0) :
    (A.map (specialize a b word)).det=0 := by
  classical
  choose label labels using alphabet
  let P : Matrix (Fin n) (Fin n) (MvPolynomial ℕ ℚ) := fun i j => word (label i j)
  let e : MvPolynomial ℕ ℚ →ₐ[ℚ] ℝ := aeval a
  let f : MvPolynomial ℕ ℚ →ₐ[ℚ] ℝ := aeval b
  have ea : e.mapMatrix P = A := by ext i j; exact labels i j
  have vanish : P.det=0 := ha.eq_zero_of_aeval_eq_zero _ (by
    change e P.det=0
    rw [e.map_det,ea,hA])
  have eb : A.map (specialize a b word) = f.mapMatrix P := by
    ext i j
    change specialize a b word (A i j) = value b (word (label i j))
    rw [← labels, specialize_value ha]
  rw [eb, ← f.map_det, vanish, map_zero]

abbrev Code := Option (Bool × ℕ)

noncomputable def symbol : Code → MvPolynomial ℕ ℚ
  | none => 0
  | some (true,j) => X j
  | some (false,j) => -X j

noncomputable def truncate (a : ℕ → ℝ) (m : ℕ) : ℝ → ℝ :=
  specialize a (fun j => if j<m then a j else 0) symbol

theorem measurable_truncate (a : ℕ → ℝ) (m : ℕ) : Measurable (truncate a m) :=
  measurable_specialize _ _ _

theorem truncate_values {a : ℕ → ℝ} (ha : AlgebraicIndependent ℚ a) (m j : ℕ) :
    truncate a m 0=0 ∧ truncate a m (a j)=(if j<m then a j else 0) ∧
    truncate a m (-a j)= -(if j<m then a j else 0) := by
  refine ⟨?_,?_,?_⟩
  · simpa [truncate,symbol,value] using
      specialize_value ha (fun i => if i<m then a i else 0) symbol none
  · simpa [truncate,symbol,value] using
      specialize_value ha (fun i => if i<m then a i else 0) symbol (some (true,j))
  · simpa [truncate,symbol,value] using
      specialize_value ha (fun i => if i<m then a i else 0) symbol (some (false,j))

theorem cutoff_preserves {a : ℕ → ℝ} (ha : AlgebraicIndependent ℚ a)
    (m : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (alphabet : ∀ i j, A i j=0 ∨ ∃ k, A i j=a k ∨ A i j= -a k)
    (hA : A.det=0) : (A.map (truncate a m)).det=0 := by
  apply preserves ha _ symbol A _ hA
  intro i j
  rcases alphabet i j with h | ⟨k,h | h⟩
  · exact ⟨none,by simp [value,symbol,h]⟩
  · exact ⟨some (true,k),by simp [value,symbol,h]⟩
  · exact ⟨some (false,k),by simp [value,symbol,h]⟩

/-- The finite law is supported by {0, ±a₀, …, ±a_{m-1}}. -/
theorem finite_alphabet {a : ℕ → ℝ} (ha : AlgebraicIndependent ℚ a) (m : ℕ)
    (μ : Measure ℝ) (alphabet : ∀ᵐ x ∂μ, x=0 ∨ ∃ k, x=a k ∨ x= -a k) :
    ∀ᵐ x ∂μ.map (truncate a m), x=0 ∨ ∃ k : Fin m, x=a k ∨ x= -a k := by
  apply ae_map_iff (measurable_truncate _ _).aemeasurable ?_ |>.mpr
  · filter_upwards [alphabet] with x hx
    rcases hx with rfl | ⟨j,rfl | rfl⟩
    · exact Or.inl (truncate_values ha m 0).1
    · rw [(truncate_values ha m j).2.1]
      split_ifs with h
      · exact Or.inr ⟨⟨j,h⟩,Or.inl rfl⟩
      · exact Or.inl rfl
    · rw [(truncate_values ha m j).2.2]
      split_ifs with h
      · exact Or.inr ⟨⟨j,h⟩,Or.inr rfl⟩
      · exact Or.inl neg_zero
  · simp only [Set.setOf_or,Set.setOf_exists]
    exact (measurableSet_eq_fun measurable_id measurable_const).union
      (MeasurableSet.iUnion fun k => (measurableSet_eq_fun measurable_id measurable_const).union
        (measurableSet_eq_fun measurable_id measurable_const))

theorem singular_domination {a : ℕ → ℝ} (ha : AlgebraicIndependent ℚ a)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (alphabet : ∀ᵐ x ∂μ, x=0 ∨ ∃ k, x=a k ∨ x= -a k) (m n : ℕ) :
    (iidColumns μ n).real (TieRates.singular n) ≤
      (iidColumns (μ.map (truncate a m)) n).real (TieRates.singular n) := by
  let ν := μ.map (truncate a m)
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map (measurable_truncate _ _).aemeasurable
  letI : IsProbabilityMeasure (iidColumns ν n) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
  let P := fun x => x=0 ∨ ∃ k, x=a k ∨ x= -a k
  have all : ∀ᵐ A ∂iidColumns μ n, ∀ i j, P (A i j) := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    let row := Measure.pi (fun _ : Fin n => μ)
    letI : IsProbabilityMeasure row := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ)))
    have mp : MeasurePreserving (fun A : Fin n → Fin n → ℝ => A i j) (iidColumns μ n) μ :=
      (Residual.iid_coordinate μ j).comp (Residual.iid_coordinate row i)
    exact mp.quasiMeasurePreserving.ae alphabet
  let F := fun (A : Fin n → Fin n → ℝ) i j => truncate a m (A i j)
  have mp : MeasurePreserving F (iidColumns μ n) (iidColumns ν n) :=
    measurePreserving_pi _ _ (fun _ : Fin n => measurePreserving_pi _ _ (fun _ : Fin n =>
      (show MeasurePreserving (truncate a m) μ ν from ⟨measurable_truncate _ _,rfl⟩)))
  have sub : TieRates.singular n ≤ᵐ[iidColumns μ n] F ⁻¹' TieRates.singular n := by
    filter_upwards [all] with A hA hS
    exact cutoff_preserves ha m (Matrix.of A) hA hS
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact (measure_mono_ae sub).trans_eq (mp.measure_preimage (TieRates.singular_measurable n).nullMeasurableSet)

/-- Truncation eventually fixes almost every source payoff, though the
threshold depends on that payoff. -/
theorem eventually_fixes {a : ℕ → ℝ} (ha : AlgebraicIndependent ℚ a) (μ : Measure ℝ)
    (alphabet : ∀ᵐ x ∂μ, x=0 ∨ ∃ k, x=a k ∨ x= -a k) :
    ∀ᵐ x ∂μ, ∀ᶠ m : ℕ in Filter.atTop, truncate a m x=x := by
  filter_upwards [alphabet] with x hx
  rcases hx with rfl | ⟨k,rfl | rfl⟩
  · exact .of_forall fun m => (truncate_values ha m 0).1
  · filter_upwards [Filter.eventually_gt_atTop k] with m hm
    simp [(truncate_values ha m k).2.1, hm]
  · filter_upwards [Filter.eventually_gt_atTop k] with m hm
    simp [(truncate_values ha m k).2.2, hm]

end GameUniqueness.AlgebraicCuts

#print axioms GameUniqueness.AlgebraicCuts.cutoff_preserves
#print axioms GameUniqueness.AlgebraicCuts.measurable_truncate
#print axioms GameUniqueness.AlgebraicCuts.truncate_values
#print axioms GameUniqueness.AlgebraicCuts.finite_alphabet
#print axioms GameUniqueness.AlgebraicCuts.singular_domination
#print axioms GameUniqueness.AlgebraicCuts.eventually_fixes
