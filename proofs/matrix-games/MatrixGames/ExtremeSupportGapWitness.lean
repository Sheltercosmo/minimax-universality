import MatrixGames.AtomicNonuniquenessWitnesses
import MatrixGames.FiniteGameEndpointMoments

/-! An explicit linear-cost event realizes the largest possible gap between
row and column support sizes on the same board. -/
namespace GameUniqueness
open Set MeasureTheory
open scoped BigOperators ENNReal

theorem pure_full_saddle {R C : Type*} [Fintype R] [Fintype C]
    (A : R → C → ℝ) (a : ℝ) (i₀ : R) (j₀ : C)
    (hr : ∀ j, A i₀ j = a) (hc : ∀ i, i ≠ i₀ → A i j₀ < a) :
    ∃ p q, RowOptimalAt A a p ∧ ColOptimalAt A a q ∧
      (support p).card = 1 ∧ (support q).card = Fintype.card C := by
  classical
  let z := fun i => ∑ j, (A i j - a)
  let cost := fun i => |z i|/|a-A i j₀|
  have hcost (i) : 0 ≤ cost i := div_nonneg (abs_nonneg _) (abs_nonneg _)
  let L := 1 + ∑ i, cost i
  have hL : 0 < L := by dsimp [L]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hcost i]
  let x := fun j => 1 + L * pureAction j₀ j
  have hx (j) : 0 < x j :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hL.le ((isStrategy_pureAction j₀).1 j))
  let t := ∑ j, x j
  have ht : 0 < t := Finset.sum_pos' (fun j _ => (hx j).le) ⟨j₀,Finset.mem_univ _,hx j₀⟩
  let q := fun j => x j / t
  have hq : IsStrategy q := ⟨fun j => (div_pos (hx j) ht).le, by
    dsimp only [q]; rw [← Finset.sum_div]; exact div_self ht.ne'⟩
  have hraw (i) : (∑ j, (A i j-a)*x j) ≤ 0 := by
    by_cases he : i = i₀
    · simp [he,hr]
    have hgap := sub_pos.mpr (hc i he)
    have hl : cost i < L :=
      lt_of_le_of_lt (Finset.single_le_sum (fun k _ => hcost k) (Finset.mem_univ i))
        (lt_one_add _)
    dsimp [cost] at hl
    rw [abs_of_pos hgap] at hl
    have hprod := (div_lt_iff₀ hgap).mp hl
    have id : (∑ j, (A i j-a)*x j) = z i + L*(A i j₀-a) := by
      simp [x,z,pureAction,mul_add,Finset.sum_add_distrib,mul_ite]; ring
    rw [id]; nlinarith [le_abs_self (z i)]
  have opt : ColOptimalAt A a q := by
    refine ⟨hq,fun i => ?_⟩
    have h := hraw i
    simp_rw [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum] at h
    change (∑ j, A i j * (x j / t)) ≤ a
    simp_rw [← mul_div_assoc,← Finset.sum_div]
    exact (div_le_iff₀ ht).mpr (by linarith)
  refine ⟨pureAction i₀,q,⟨isStrategy_pureAction _,fun j => ?_⟩,opt,?_,?_⟩
  · simp [colPay,pureAction,ite_mul,hr]
  · have hh : support (pureAction i₀) = {i₀} := by
      ext i; by_cases he : i = i₀ <;> simp [support,pureAction,he]
    simp [hh]
  · have hh : support q = Finset.univ := by
      ext j; simp [support,q,div_pos (hx j) ht]
    simp [hh]

/-- The displayed cylinder has exactly the stated probability; every one of
its boards admits support sizes 1 and n simultaneously. The cell law may
have arbitrary masses away from a. -/
theorem iid_extreme_support_witness (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ E : Set (Fin n → Fin n → ℝ), MeasurableSet E ∧
      iidColumns μ n E = μ ({a} : Set ℝ)^n * μ (Iio a)^(n-1) ∧
      ∀ b ∈ E, ∃ p q, RowOptimalAt (fun i j => b j i) a p ∧
        ColOptimalAt (fun i j => b j i) a q ∧ (support p).card = 1 ∧ (support q).card = n := by
  classical
  let i₀ : Fin n := ⟨0,hn⟩
  let D (j i : Fin n) : Set ℝ := if i = i₀ then {a} else if j = i₀ then Iio a else univ
  let E := univ.pi fun j => univ.pi (D j)
  have hm (j i) : MeasurableSet (D j i) := by dsimp [D]; split_ifs <;> measurability
  refine ⟨E, MeasurableSet.univ_pi (fun j => MeasurableSet.univ_pi (hm j)),?_,?_⟩
  · change (Measure.pi _) (univ.pi fun j => univ.pi (D j)) = _
    rw [Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    have cell (j i) : μ (D j i) = if i = i₀ then μ {a} else if j = i₀ then μ (Iio a) else 1 := by
      dsimp [D]; split_ifs <;> simp
    simp_rw [cell,Finset.prod_ite]
    have heq : Finset.univ.filter (fun i : Fin n => i = i₀) = {i₀} := by ext i; simp
    simp [Finset.filter_ne', heq, apply_ite Finset.card, Finset.card_erase_of_mem,
      Finset.prod_mul_distrib, apply_ite (fun k : ℕ => μ (Iio a)^k)]
    calc
      _ = ∏ x : Fin n, μ {a} * (if x = i₀ then μ (Iio a)^(n-1) else 1) := by
        apply Finset.prod_congr rfl
        intro x _; split_ifs <;> simp
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  · intro b hb
    apply (pure_full_saddle (fun i j => b j i) a i₀ i₀ _ _).imp
    · intro p hp; simpa using hp
    · intro j; have hh := hb j (mem_univ _) i₀ (mem_univ _); simpa [D] using hh
    · intro i hi; have hh := hb i₀ (mem_univ _) i (mem_univ _); simpa [D,hi] using hh

end GameUniqueness
