import MatrixGames.AtomicProjectionBound
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! A square game with a unique minimizing strategy and a segment of maximizing
strategies. Deleting either tight row strictly changes the value. -/

namespace GameUniqueness.AtomicBridge

def exampleBoard : Fin 3 → Fin 3 → ℝ :=
  ![![0,2,-1],![0,-1,2],![-1,-1,-1]]

def exampleQ : Fin 3 → ℝ := ![1,0,0]

def exampleP (t : ℝ) : Fin 3 → ℝ := ![t,1-t,0]

theorem example_columns (q : Fin 3 → ℝ) : ColOptimalAt exampleBoard 0 q ↔ q = exampleQ := by
  constructor
  · rintro ⟨⟨hn,hs⟩,hf⟩
    have h₀ := hf 0
    have h₁ := hf 1
    simp [rowPay,exampleBoard,Fin.sum_univ_succ] at h₀ h₁
    have e₁ : q 1 = 0 := by linarith [hn 1,hn 2]
    have e₂ : q 2 = 0 := by linarith [hn 1,hn 2]
    simp [Fin.sum_univ_succ,e₁,e₂] at hs
    funext i
    fin_cases i <;> simp [exampleQ,hs,e₁,e₂]
  · rintro rfl
    constructor
    · exact ⟨by intro i; fin_cases i <;> norm_num [exampleQ],by norm_num [exampleQ,Fin.sum_univ_succ]⟩
    · intro i
      fin_cases i <;> norm_num [exampleBoard,exampleQ,rowPay,Fin.sum_univ_succ]

theorem example_rows (p : Fin 3 → ℝ) : RowOptimalAt exampleBoard 0 p ↔
    ∃ t ∈ Set.Icc (1/3 : ℝ) (2/3), p = exampleP t := by
  constructor
  · rintro ⟨⟨hn,hs⟩,hf⟩
    have h₀ := hf 0
    have h₁ := hf 1
    have h₂ := hf 2
    simp [colPay,exampleBoard,Fin.sum_univ_succ] at h₀ h₁ h₂
    have e₂ : p 2 = 0 := by linarith [hn 2]
    simp [Fin.sum_univ_succ,e₂] at hs
    refine ⟨p 0,⟨by linarith,by linarith⟩,?_⟩
    funext i
    fin_cases i <;> (simp [exampleP,e₂]; try linarith)
  · rintro ⟨t,⟨ht,hu⟩,rfl⟩
    constructor
    · refine ⟨?_,by simp [Fin.sum_univ_succ,exampleP]⟩
      intro i
      fin_cases i <;> simp [exampleP] <;> linarith
    · intro j
      fin_cases j <;> simp [exampleP,exampleBoard,colPay,Fin.sum_univ_succ] <;> linarith

theorem example_tight : tightRows exampleBoard 0 exampleQ = {0,1} := by
  ext i
  fin_cases i <;> norm_num [tightRows,exampleBoard,exampleQ,rowPay,Fin.sum_univ_succ]

theorem example_support : support exampleQ = {0} := by
  ext i
  fin_cases i <;> norm_num [support,exampleQ]

/-- Every tight-row deletion has value −1 while the undeleted game has value 0. -/
theorem example_tight_deletion (i : Fin 3) (hi : i ∈ tightRows exampleBoard 0 exampleQ) :
    ∃ p q, RowOptimalAt (omitRow i exampleBoard) (-1) p ∧
      ColOptimalAt (omitRow i exampleBoard) (-1) q := by
  rw [example_tight] at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · refine ⟨![1,0],![0,1,0],⟨⟨?_,?_⟩,?_⟩,⟨⟨?_,?_⟩,?_⟩⟩
    all_goals first | (intro j; fin_cases j <;> norm_num [colPay,rowPay,omitRow,exampleBoard,Fin.sum_univ_succ,Fin.succAbove]) | norm_num [Fin.sum_univ_succ]
    change (-1 : ℝ) ≤ -1
    rfl
  · refine ⟨![1,0],![0,0,1],⟨⟨?_,?_⟩,?_⟩,⟨⟨?_,?_⟩,?_⟩⟩
    all_goals first | (intro j; fin_cases j <;> norm_num [colPay,rowPay,omitRow,exampleBoard,Fin.sum_univ_succ,Fin.succAbove]) | norm_num [Fin.sum_univ_succ]
    change (-1 : ℝ) ≤ -1
    rfl

end GameUniqueness.AtomicBridge
