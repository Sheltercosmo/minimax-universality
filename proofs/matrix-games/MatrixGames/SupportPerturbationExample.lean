import MatrixGames.TightRowDeletionExample
import MatrixGames.MeasurableSaddleSelectors

/-! On the limiting board every optimal strategy has support two. A vanishing
one-parameter perturbation has a unique optimal strategy of support three. -/
namespace GameUniqueness.SupportPerturbationExample
open scoped BigOperators

def board (t : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0,t,-1,2],![-t,0,2,-1],![1,-2,0,0],![-2,1,0,0]]

noncomputable def saddle (t : ℝ) : Fin 4 → ℝ := ![2/(3+t),1/(3+t),t/(3+t),0]

private theorem skew (t : ℝ) (i j : Fin 4) : board t i j= -board t j i := by
  fin_cases i <;> fin_cases j <;> simp [board]

private theorem row_iff (t : ℝ) (w : Fin 4 → ℝ) : RowOptimalAt (board t) 0 w ↔ ColOptimalAt (board t) 0 w := by
  have eqn (j : Fin 4) : colPay (board t) w j= -rowPay (board t) w j := by
    unfold rowPay colPay
    rw [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [skew t i j]; ring)
  constructor
  · rintro ⟨st,h⟩; refine ⟨st,fun j => ?_⟩
    simpa [eqn] using h j
  · rintro ⟨st,h⟩; refine ⟨st,fun j => ?_⟩
    simpa [eqn] using h j

theorem saddle_optimal {t : ℝ} (ht : 0≤t) :
    RowOptimalAt (board t) 0 (saddle t) ∧ ColOptimalAt (board t) 0 (saddle t) := by
  have h : 0<3+t := by linarith
  have col : ColOptimalAt (board t) 0 (saddle t) := by
    refine ⟨⟨fun i => ?_,?_⟩,fun i => ?_⟩
    · fin_cases i <;> simp [saddle] <;> positivity
    · simp [saddle,Fin.sum_univ_succ]; field_simp; ring
    · fin_cases i
      · apply le_of_eq; simp [rowPay,board,saddle,Fin.sum_univ_succ]; ring
      · apply le_of_eq; simp [rowPay,board,saddle,Fin.sum_univ_succ]; ring
      · apply le_of_eq; simp [rowPay,board,saddle,Fin.sum_univ_succ]; ring
      · calc
          _ = -(3/(3+t)) := by simp [rowPay,board,saddle,Fin.sum_univ_succ]; ring
          _ ≤ 0 := neg_nonpos.mpr (div_nonneg (by norm_num) h.le)
  exact ⟨(row_iff ..).mpr col,col⟩

def limitStrategy (s : ℝ) : Fin 4 → ℝ := ![s,1-s,0,0]

theorem original_face (w : Fin 4 → ℝ) :
    ColOptimalAt (board 0) 0 w ↔ ∃ s ∈ Set.Icc (1/3 : ℝ) (2/3), w=limitStrategy s := by
  constructor
  · intro col
    have a := col.2 0
    have b := col.2 1
    have c := col.2 2
    have d := col.2 3
    have s := col.1.2
    simp [rowPay,board,Fin.sum_univ_succ] at a b c d
    simp [Fin.sum_univ_succ] at s
    have h2 : w 2=0 := by linarith [col.1.1 2,col.1.1 3]
    have h3 : w 3=0 := by linarith [col.1.1 2,col.1.1 3]
    refine ⟨w 0,⟨by linarith,by linarith⟩,?_⟩
    funext i; fin_cases i <;> simp [limitStrategy,h2,h3]
    linarith
  · rintro ⟨s,⟨lo,hi⟩,rfl⟩
    refine ⟨⟨fun i => ?_,?_⟩,fun i => ?_⟩
    · fin_cases i <;> simp [limitStrategy] <;> linarith
    · simp [limitStrategy,Fin.sum_univ_succ]
    · fin_cases i <;> simp [board,limitStrategy,rowPay,Fin.sum_univ_succ] <;> linarith

theorem original_size (w : Fin 4 → ℝ)
    (hw : RowOptimalAt (board 0) 0 w ∨ ColOptimalAt (board 0) 0 w) : (support w).card=2 := by
  obtain ⟨s,⟨lo,hi⟩,rfl⟩ := (original_face w).mp (hw.elim ((row_iff ..).mp) id)
  have h0 : 0<s := by linarith
  have h1 : 0<1-s := by linarith
  have eqn : support (limitStrategy s) = {0,1} := by
    ext i; fin_cases i <;> simp [support,limitStrategy,h0,h1]
  rw [eqn]; decide

theorem perturbed_unique {t : ℝ} (ht : 0<t) (w : Fin 4 → ℝ)
    (hw : RowOptimalAt (board t) 0 w ∨ ColOptimalAt (board t) 0 w) : w=saddle t := by
  have col := hw.elim ((row_iff ..).mp) id
  have a := col.2 0
  have b := col.2 1
  have c := col.2 2
  have s := col.1.2
  simp [rowPay,board,Fin.sum_univ_succ] at a b c
  simp [Fin.sum_univ_succ] at s
  have rel : t*(w 0-2*w 1)≤0 := mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith)
  have h3 : w 3=0 := by nlinarith only [a,b,rel,col.1.1 3]
  have z : t*(w 0-2*w 1)=0 := by nlinarith only [a,b,rel,h3]
  have c0 : w 0=2*w 1 := by linarith only [(mul_eq_zero.mp z).resolve_left ht.ne']
  have c2 : w 2=t*w 1 := by simp only [c0,h3] at a b; linarith only [a,b]
  have den : 3+t≠0 := by linarith
  have one : w 1*(3+t)=1 := by rw [c0,c2,h3] at s; linarith only [s]
  have c1 := (eq_div_iff den).2 one
  funext i
  fin_cases i <;> simp [saddle,c0,c2,c1,h3] <;> ring

theorem perturbed_size {t : ℝ} (ht : 0<t) (w : Fin 4 → ℝ)
    (hw : RowOptimalAt (board t) 0 w ∨ ColOptimalAt (board t) 0 w) : (support w).card=3 := by
  rw [perturbed_unique ht w hw]
  have h : 0<3+t := by linarith
  have eqn : support (saddle t)={0,1,2} := by
    ext i
    fin_cases i <;> simp [support,saddle,h,ht]
  rw [eqn]; decide

theorem continuous_board : Continuous board := by
  apply continuous_pi; intro i; apply continuous_pi; intro j
  fin_cases i <;> fin_cases j <;> simp [board] <;> fun_prop

end GameUniqueness.SupportPerturbationExample
