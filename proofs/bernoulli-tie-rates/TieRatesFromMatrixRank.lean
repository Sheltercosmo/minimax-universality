import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false

section

/- Extracted from GameUniqueness.Geometry. -/

namespace GameUniqueness

open scoped BigOperators

variable {R C : Type*} [Fintype R] [Fintype C]

def IsStrategy (p : R → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

def rowPay (A : R → C → ℝ) (q : C → ℝ) (i : R) : ℝ := ∑ j, A i j * q j

def colPay (A : R → C → ℝ) (p : R → ℝ) (j : C) : ℝ := ∑ i, p i * A i j

def RowOptimalAt (A : R → C → ℝ) (v : ℝ) (p : R → ℝ) : Prop :=
  IsStrategy p ∧ ∀ j, v ≤ colPay A p j

def ColOptimalAt (A : R → C → ℝ) (v : ℝ) (q : C → ℝ) : Prop :=
  IsStrategy q ∧ ∀ i, rowPay A q i ≤ v

theorem expectedPay_comm (A : R → C → ℝ) (p : R → ℝ) (q : C → ℝ) :
    (∑ i, p i * rowPay A q i) = ∑ j, colPay A p j * q j := by
  simp only [rowPay, colPay, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- A row guarantee cannot exceed any column guarantee, even if the
strategies and their two proposed game values came from different pairs. -/
theorem weak_duality {A : R → C → ℝ} {p : R → ℝ} {q : C → ℝ} {u v : ℝ}
    (hp : RowOptimalAt A u p) (hq : ColOptimalAt A v q) : u ≤ v := calc
  u = ∑ j, u * q j := by rw [← Finset.mul_sum, hq.1.2, mul_one]
  _ ≤ ∑ j, colPay A p j * q j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hp.2 j) (hq.1.1 j)
  _ = ∑ i, p i * rowPay A q i := (expectedPay_comm A p q).symm
  _ ≤ ∑ i, p i * v :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hq.2 i) (hp.1.1 i)
  _ = v := by rw [← Finset.sum_mul, hp.1.2, one_mul]

theorem saddle_value_unique {A : R → C → ℝ} {p p' : R → ℝ} {q q' : C → ℝ} {u v : ℝ}
    (hp : RowOptimalAt A u p) (hq : ColOptimalAt A u q)
    (hp' : RowOptimalAt A v p') (hq' : ColOptimalAt A v q') : u = v :=
  le_antisymm (weak_duality hp hq') (weak_duality hp' hq)

end GameUniqueness

end

section

/- Extracted from GameUniqueness.Minimax. -/

namespace GameUniqueness
open Set
open scoped BigOperators

variable {R C : Type*} [Fintype R] [Fintype C]

private theorem functional_expansion [DecidableEq R] (f : (R → ℝ) →L[ℝ] ℝ) (x : R → ℝ) :
    f x = ∑ i, x i * f (Pi.single i 1) := by
  have hx : x = ∑ i, x i • (Pi.single i (1 : ℝ) : R → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply]
  conv_lhs => rw [hx]
  simp

/-- Von Neumann minimax in guarantee form. Both players attain the same
value. Action sets only need to be finite and nonempty. -/
theorem exists_saddle [Nonempty R] [Nonempty C] (A : Matrix R C ℝ) :
    ∃ v p q, RowOptimalAt A v p ∧ ColOptimalAt A v q := by
  classical
  let L := Matrix.mulVecLin A
  let worst := fun q : C → ℝ => Finset.univ.sup' Finset.univ_nonempty (rowPay A q)
  have hwc : Continuous worst := Continuous.finset_sup'_apply _ fun i _ =>
    continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j)
  let j₀ := Classical.arbitrary C
  have hn : (stdSimplex ℝ C).Nonempty := ⟨_, single_mem_stdSimplex ℝ j₀⟩
  obtain ⟨q, hq, hmin⟩ := (isCompact_stdSimplex ℝ C).exists_isMinOn hn hwc.continuousOn
  let v := worst q
  let D : Set (R → ℝ) := Set.univ.pi fun _ => Iio v
  let T := L '' (stdSimplex ℝ C)
  have hD : Convex ℝ D := convex_pi fun _ _ => convex_Iio _
  have hO : IsOpen D := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Iio)
  have hT : Convex ℝ T := (convex_stdSimplex ℝ C).linear_image L
  have hdis : Disjoint D T := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨z, hz, rfl⟩ := hx'
    have hlt : worst z < v := (Finset.sup'_lt_iff _).mpr (fun i _ => hx i (mem_univ _))
    exact (not_le_of_gt hlt) (hmin hz)
  obtain ⟨f, u, hfD, hfT⟩ := geometric_hahn_banach_open hD hO hT hdis
  have hclosed : closure D ⊆ {x | f x ≤ u} :=
    closure_minimal (fun x hx => (hfD x hx).le) (isClosed_le f.continuous continuous_const)
  have hbound (x : R → ℝ) (hx : ∀ i, x i ≤ v) : f x ≤ u := by
    apply hclosed
    simp only [D, closure_pi_set, closure_Iio, Set.mem_univ_pi, Set.mem_Iic]
    exact hx
  let w := fun i : R => f (Pi.single i 1)
  let b : R → ℝ := fun _ => v
  have hb : f b ≤ u := hbound b (fun _ => le_rfl)
  have hw (i : R) : 0 ≤ w i := by
    apply le_of_not_gt
    intro hneg
    let d := (u - f b + 1) / (-w i)
    have hd : 0 ≤ d := div_nonneg (by linarith) (by linarith)
    have hh := hbound (b - d • (Pi.single i 1 : R → ℝ)) (fun j => by
      change v - d * (Pi.single i 1 : R → ℝ) j ≤ v
      have : 0 ≤ (Pi.single i 1 : R → ℝ) j := by
        by_cases h : j = i <;> simp [Pi.single_apply, h]
      linarith [mul_nonneg hd this])
    rw [map_sub, map_smul] at hh
    change f b - d * w i ≤ u at hh
    have heq : d * (-w i) = u - f b + 1 := div_mul_cancel₀ _ (by linarith)
    linarith
  have col_lower (j : C) : u ≤ f (fun i => A i j) := by
    apply hfT
    refine ⟨Pi.single j 1, single_mem_stdSimplex ℝ j, ?_⟩
    exact Matrix.mulVec_single_one A j
  let S := ∑ i, w i
  have hS : 0 < S := by
    apply lt_of_not_ge
    intro hnS
    have hzero (i : R) : w i = 0 :=
      le_antisymm ((Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ i)).trans hnS) (hw i)
    have hfzero (x : R → ℝ) : f x = 0 := by
      rw [functional_expansion]
      change (∑ i, x i * w i) = 0
      simp [hzero]
    have hlo := hfD (fun _ => v - 1) (fun i _ => by change v - 1 < v; linarith)
    have hup := col_lower j₀
    rw [hfzero] at hlo hup
    exact (not_le_of_gt hlo) hup
  have hbas : f b = v * S := by
    rw [functional_expansion, Finset.mul_sum]
  refine ⟨v, (fun i => w i / S), q, ⟨⟨fun i => div_nonneg (hw i) hS.le, ?_⟩, ?_⟩,
    ⟨hq, fun i => Finset.le_sup' _ (Finset.mem_univ i)⟩⟩
  · rw [← Finset.sum_div]
    exact div_self hS.ne'
  · intro j
    have hh := hb.trans (col_lower j)
    rw [hbas, functional_expansion] at hh
    change v * S ≤ ∑ i, A i j * w i at hh
    calc
      v ≤ (∑ i, A i j * w i) / S := (le_div_iff₀ hS).mpr hh
      _ = colPay A (fun i => w i / S) j := by
        unfold colPay
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring

end GameUniqueness

end

section

/- Extracted from GameUniqueness.ValueBounds. -/

namespace GameUniqueness

open scoped ENNReal BigOperators
open MeasureTheory

variable {R C : Type*} [Fintype R] [Fintype C]

/-- The maximizer can ensure a payoff strictly greater than the threshold. -/
def guaranteesAbove (A : R → C → ℝ) (t : ℝ) : Prop :=
  ∃ p, IsStrategy p ∧ ∀ j, t < colPay A p j

theorem weighted_strict_lower {I : Type*} [Fintype I] {p x : I → ℝ}
    (hp : IsStrategy p) {t : ℝ} (h : ∀ i, t < x i) :
    t < ∑ i, p i * x i := by
  classical
  have hpos : ∃ i, 0 < p i := by
    by_contra! hall
    have hzero (i : I) : p i = 0 := le_antisymm (hall i) (hp.1 i)
    have hs := hp.2
    simp [hzero] at hs
  obtain ⟨i, hi⟩ := hpos
  have hsum : 0 < ∑ j, p j * (x j - t) :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hp.1 j) (sub_nonneg.mpr (h j).le))
      ⟨i, Finset.mem_univ i, mul_pos hi (sub_pos.mpr (h i))⟩
  simp_rw [mul_sub] at hsum
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul] at hsum
  exact sub_pos.mp hsum

/-- At any saddle value the strict-guarantee event has exactly the intended meaning. -/
theorem guaranteesAbove_iff {A : R → C → ℝ} {v t : ℝ} {p : R → ℝ} {q : C → ℝ}
    (hp : RowOptimalAt A v p) (hq : ColOptimalAt A v q) :
    guaranteesAbove A t ↔ t < v := by
  constructor
  · rintro ⟨s, hs, hst⟩
    have hl := weighted_strict_lower hq.1 hst
    simp_rw [mul_comm (q _) (colPay A s _)] at hl
    rw [← expectedPay_comm] at hl
    refine hl.trans_le ?_
    calc
      _ ≤ ∑ i, s i * v := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hq.2 i) (hs.1 i)
      _ = v := by rw [← Finset.sum_mul, hs.2, one_mul]
  · intro h
    exact ⟨p, hp.1, fun j => h.trans_le (hp.2 j)⟩

/-- A board is stored by columns; every cell is drawn independently from the real law μ. -/
noncomputable def iidColumns (μ : Measure ℝ) (n : ℕ) : Measure (Fin n → Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => μ

def aboveEvent (n : ℕ) (t : ℝ) : Set (Fin n → Fin n → ℝ) :=
  {b | guaranteesAbove (fun i j => b j i) t}

end GameUniqueness

end

section

/- Extracted from GameUniqueness.ValueMoments. -/

namespace GameUniqueness
open MeasureTheory Set
open scoped BigOperators

/-- The exact saddle value of the board stored by columns. -/
noncomputable def boardValue {n : ℕ} (hn : 0 < n) (b : Fin n → Fin n → ℝ) : ℝ := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Classical.choose (exists_saddle (R := Fin n) (C := Fin n) (fun i j => b j i))

theorem boardValue_spec {n : ℕ} (hn : 0 < n) (b : Fin n → Fin n → ℝ) :
    ∃ p q, RowOptimalAt (fun i j => b j i) (boardValue hn b) p ∧
      ColOptimalAt (fun i j => b j i) (boardValue hn b) q := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Classical.choose_spec (exists_saddle (R := Fin n) (C := Fin n) (fun i j => b j i))

theorem boardValue_threshold {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (boardValue hn) ⁻¹' Ioi t = aboveEvent n t := by
  ext b
  obtain ⟨p, q, hp, hq⟩ := boardValue_spec hn b
  exact (guaranteesAbove_iff hp hq).symm

theorem measurable_boardValue {n : ℕ} (hn : 0 < n) : Measurable (boardValue hn) := by
  classical
  apply measurable_of_Ioi
  intro t
  rw [boardValue_threshold]
  apply IsOpen.measurableSet
  let U := fun p : Fin n → ℝ =>
    ⋂ j : Fin n, {b : Fin n → Fin n → ℝ | t < colPay (fun i j => b j i) p j}
  have hU (p : Fin n → ℝ) : IsOpen (U p) := by
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_lt continuous_const
    dsimp [colPay]
    fun_prop
  have he : aboveEvent n t = ⋃ (p : Fin n → ℝ) (_ : IsStrategy p), U p := by
    ext b
    simp [aboveEvent, guaranteesAbove, U]
  rw [he]
  exact isOpen_iUnion (fun p => isOpen_iUnion (fun _ => hU p))

end GameUniqueness

end

section

/- Extracted from GameUniqueness.BandLaw. -/

namespace GameUniqueness
open Set MeasureTheory
open scoped BigOperators ENNReal

namespace BandLaw
open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

abbrev Board (n : ℕ) := Fin n → Fin n → ℝ

theorem preserve_coordinates {α : Type*} [MeasurableSpace α] {I : Type*}
    [Fintype I] (μ : Measure α) [IsProbabilityMeasure μ] (f : I → α → α)
    (hf : ∀ i, MeasurePreserving (f i) μ μ) :
    MeasurePreserving (fun x i => f i (x i)) (Measure.pi fun _ : I => μ)
      (Measure.pi fun _ : I => μ) := by
  have hm : Measurable (fun (x : I → α) i => f i (x i)) :=
    measurable_pi_lambda _ (fun i => (hf i).measurable.comp (measurable_pi_apply i))
  refine ⟨hm, (Measure.pi_eq ?_).symm⟩
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : (fun (x : I → α) i => f i (x i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => (f i) ⁻¹' s i) := by ext; rfl
  rw [he, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => (hf i).measure_preimage (hs i).nullMeasurableSet

end BandLaw
end GameUniqueness

end

section

/- Extracted from GameUniqueness.RectangularBand. -/

namespace GameUniqueness.RectangularBand
open Set MeasureTheory
open scoped BigOperators NNReal ENNReal Classical


/-- A board with r rows and c columns, stored by columns. -/
abbrev Board (r c : ℕ) := Fin c → Fin r → ℝ

noncomputable def iid (μ : Measure ℝ) (r c : ℕ) : Measure (Board r c) :=
  Measure.pi fun _ : Fin c => Measure.pi fun _ : Fin r => μ

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (r c : ℕ) :
    IsProbabilityMeasure (iid μ r c) := ⟨by simp [iid,Measure.pi_univ]⟩

noncomputable def boardValue {r c : ℕ} (hr : 0 < r) (hc : 0 < c) (b : Board r c) : ℝ := by
  haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  haveI : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  exact Classical.choose (exists_saddle (fun i j => b j i))

theorem boardValue_spec {r c : ℕ} (hr : 0 < r) (hc : 0 < c) (b : Board r c) :
    ∃ p q, RowOptimalAt (fun i j => b j i) (boardValue hr hc b) p ∧
      ColOptimalAt (fun i j => b j i) (boardValue hr hc b) q := by
  haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  haveI : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  exact Classical.choose_spec (exists_saddle (fun i j => b j i))

theorem measurable_boardValue {r c : ℕ} (hr : 0 < r) (hc : 0 < c) :
    Measurable (boardValue hr hc) := by
  classical
  apply measurable_of_Ioi
  intro t
  let U := fun p : Fin r → ℝ =>
    ⋂ j : Fin c, {b : Board r c | t < colPay (fun i j => b j i) p j}
  have hU (p : Fin r → ℝ) : IsOpen (U p) := by
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_lt continuous_const
    dsimp [colPay]
    fun_prop
  have he : (boardValue hr hc) ⁻¹' Ioi t = ⋃ (p : Fin r → ℝ) (_ : IsStrategy p), U p := by
    ext b
    obtain ⟨p,q,hp,hq⟩ := boardValue_spec hr hc b
    simpa [U, guaranteesAbove] using (guaranteesAbove_iff (t := t) hp hq).symm
  rw [he]
  exact (isOpen_iUnion fun p => isOpen_iUnion fun _ => hU p).measurableSet

end GameUniqueness.RectangularBand

end

section

/- Extracted from GameUniqueness.Arrangements. -/

open Set
open Classical
namespace GameUniqueness.Arrangements
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ

def pos (f : Form E) : Set E := {x | 0 < f x}
def neg (f : Form E) : Set E := {x | f x < 0}

private noncomputable def hit (K : Submodule ℝ E) (C : Set E) : ℤ := by
  classical
  exact if ∃ x ∈ K, x ∈ C then 1 else 0

private theorem crossing (K : Submodule ℝ E) (C : Set E) (hC : IsOpen C)
    (f : Form E) (hn : ¬ K ≤ (LinearMap.ker f.toLinearMap)) (x : E) (hx : x ∈ K) (hxc : x ∈ C) (hz : f x = 0) :
    (∃ y ∈ K, y ∈ C ∩ pos f) ∧ (∃ y ∈ K, y ∈ C ∩ neg f) := by
  classical
  have hex : ∃ y ∈ K, f y ≠ 0 := by
    by_contra! h
    exact hn (fun y hy => h y hy)
  obtain ⟨y, hy, hfy⟩ := hex
  obtain ⟨ε,hε,ball⟩ := Metric.isOpen_iff.mp hC x hxc
  let a := ε / (2 * (‖y‖+1))
  have ha : 0 < a := by dsimp [a]; positivity
  have hnorm : ‖a • y‖ < ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    dsimp [a]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith only [hε, mul_nonneg hε.le (norm_nonneg y)]
  have hplus : x + a • y ∈ C := ball (by simpa [Metric.mem_ball, dist_eq_norm] using hnorm)
  have hminus : x - a • y ∈ C := ball (by simpa [Metric.mem_ball, dist_eq_norm] using hnorm)
  have plusK := K.add_mem hx (K.smul_mem a hy)
  have minusK := K.sub_mem hx (K.smul_mem a hy)
  rcases lt_or_gt_of_ne hfy with h | h
  · refine ⟨⟨_,minusK,hminus,?_⟩, ⟨_,plusK,hplus,?_⟩⟩
    · change 0 < f (x-a • y)
      simp [hz, smul_eq_mul, mul_neg_of_pos_of_neg ha h]
    · change f (x+a • y) < 0
      simp [hz, smul_eq_mul, mul_neg_of_pos_of_neg ha h]
  · refine ⟨⟨_,plusK,hplus,?_⟩, ⟨_,minusK,hminus,?_⟩⟩
    · change 0 < f (x+a • y)
      simp [hz, smul_eq_mul, mul_pos ha h]
    · change f (x-a • y) < 0
      simp [hz, smul_eq_mul, mul_pos ha h]

private theorem single_cut (K : Submodule ℝ E) (C : Set E)
    (hc : Convex ℝ C) (ho : IsOpen C) (f : Form E) :
    hit K (C ∩ pos f) + hit K (C ∩ neg f) =
      hit K C + (if K ≤ (LinearMap.ker f.toLinearMap) then (-1 : ℤ) else 1) * hit (K ⊓ (LinearMap.ker f.toLinearMap)) C := by
  classical
  by_cases hk : K ≤ (LinearMap.ker f.toLinearMap)
  · have hp : ¬∃ x ∈ K, x ∈ C ∩ pos f := by
      rintro ⟨x,hx,_,h⟩
      exact (ne_of_gt (show 0 < f x from h)) (hk hx)
    have hn : ¬∃ x ∈ K, x ∈ C ∩ neg f := by
      rintro ⟨x,hx,_,h⟩
      exact (ne_of_lt (show f x < 0 from h)) (hk hx)
    simp only [hit, if_pos hk, if_neg hp, if_neg hn, inf_eq_left.mpr hk, neg_one_mul, add_neg_cancel, add_zero]
  · have both : (∃ x ∈ K ⊓ (LinearMap.ker f.toLinearMap), x ∈ C) ↔
        (∃ x ∈ K, x ∈ C ∩ pos f) ∧ ∃ x ∈ K, x ∈ C ∩ neg f := by
      constructor
      · rintro ⟨x,hx,hxc⟩
        exact crossing K C ho f hk x hx.1 hxc hx.2
      · rintro ⟨⟨x,hx,hc₁,hp⟩,⟨y,hy,hc₂,hn⟩⟩
        have hc' := (K.convex.inter hc).linear_image f.toLinearMap
        have zeroIn : (0 : ℝ) ∈ f.toLinearMap '' ((K : Set E) ∩ C) :=
          hc'.ordConnected.out ⟨y,⟨hy,hc₂⟩,rfl⟩ ⟨x,⟨hx,hc₁⟩,rfl⟩
            (show (0 : ℝ) ∈ Icc (f y) (f x) from ⟨le_of_lt hn,le_of_lt hp⟩)
        obtain ⟨z,⟨hz,hzc⟩,he⟩ := zeroIn
        exact ⟨z,⟨hz,he⟩,hzc⟩
    have one : (∃ x ∈ K, x ∈ C) ↔
        (∃ x ∈ K, x ∈ C ∩ pos f) ∨ ∃ x ∈ K, x ∈ C ∩ neg f := by
      constructor
      · rintro ⟨x,hx,hxc⟩
        rcases lt_trichotomy (f x) 0 with h|h|h
        · exact Or.inr ⟨x,hx,hxc,h⟩
        · exact Or.inl (crossing K C ho f hk x hx hxc h).1
        · exact Or.inl ⟨x,hx,hxc,h⟩
      · rintro (⟨x,hx,hxc,_⟩|⟨x,hx,hxc,_⟩) <;> exact ⟨x,hx,hxc⟩
    simp only [hit, if_neg hk, one_mul, both, one]
    by_cases hp : ∃ x ∈ K, x ∈ C ∩ pos f <;>
      by_cases hn : ∃ x ∈ K, x ∈ C ∩ neg f <;> simp only [hp,hn] <;> decide

def cells : List (Form E) → List (Set E)
  | [] => [univ]
  | f :: fs => (cells fs).map (· ∩ pos f) ++ (cells fs).map (· ∩ neg f)

private theorem cells_good (fs : List (Form E)) (C : Set E) (h : C ∈ cells fs) :
    Convex ℝ C ∧ IsOpen C := by
  induction fs generalizing C with
  | nil => simp [cells] at h; subst C; exact ⟨convex_univ,isOpen_univ⟩
  | cons f fs ih =>
    simp only [cells, List.mem_append, List.mem_map] at h
    rcases h with ⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩
    · exact ⟨(ih s hs).1.inter (convex_halfSpace_gt f.toLinearMap.isLinear _),
        (ih s hs).2.inter (isOpen_lt continuous_const f.continuous)⟩
    · exact ⟨(ih s hs).1.inter (convex_halfSpace_lt f.toLinearMap.isLinear _),
        (ih s hs).2.inter (isOpen_lt f.continuous continuous_const)⟩

noncomputable def strictCount (K : Submodule ℝ E) (fs : List (Form E)) : ℤ :=
  ((cells fs).map (hit K)).sum

theorem deletion_restriction (K : Submodule ℝ E) (f : Form E) (fs : List (Form E)) :
    strictCount K (f :: fs) = strictCount K fs +
      (if K ≤ (LinearMap.ker f.toLinearMap) then (-1 : ℤ) else 1) * strictCount (K ⊓ (LinearMap.ker f.toLinearMap)) fs := by
  classical
  let w : ℤ := if K ≤ (LinearMap.ker f.toLinearMap) then -1 else 1
  have collect (L : List (Set E)) (h : ∀ C ∈ L, Convex ℝ C ∧ IsOpen C) :
      (L.map (fun C => hit K (C ∩ pos f))).sum + (L.map (fun C => hit K (C ∩ neg f))).sum =
      (L.map (hit K)).sum + w * (L.map (hit (K ⊓ (LinearMap.ker f.toLinearMap)))).sum := by
    induction L with
    | nil => simp
    | cons C L ih =>
      have hh := h C (List.mem_cons_self)
      have hx := single_cut K C hh.1 hh.2 f
      change _ = hit K C + w * hit (K ⊓ (LinearMap.ker f.toLinearMap)) C at hx
      have ht := ih (fun D hd => h D (List.mem_cons_of_mem _ hd))
      simp only [List.map_cons,List.sum_cons,mul_add]
      linarith
  simpa [strictCount, cells, List.map_map, Function.comp_def, w] using
    collect (cells fs) (cells_good fs)

variable [FiniteDimensional ℝ E]

def restrictSpace (K : Submodule ℝ E) : List (Form E) → Submodule ℝ E
  | [] => K
  | f :: fs => restrictSpace (K ⊓ LinearMap.ker f.toLinearMap) fs

def choices : List (Form E) → List (List (Form E))
  | [] => [[]]
  | f :: fs => choices fs ++ (choices fs).map (List.cons f)

private theorem drop_one (K : Submodule ℝ E) (f : Form E)
    (h : ¬K ≤ LinearMap.ker f.toLinearMap) :
    Module.finrank ℝ (K ⊓ LinearMap.ker f.toLinearMap : Submodule ℝ E) + 1 =
      Module.finrank ℝ K := by
  let g := f.toLinearMap.comp K.subtype
  have hn : g ≠ 0 := by
    intro hg
    exact h (fun x hx => show f x = 0 from DFunLike.congr_fun hg (⟨x,hx⟩ : K))
  have eq := (Submodule.comapSubtypeEquivOfLe
    (show K ⊓ LinearMap.ker f.toLinearMap ≤ K from inf_le_left)).finrank_eq
  rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq] at eq
  have d := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [LinearMap.ker_comp] at d
  omega

private theorem codim_le_length (K : Submodule ℝ E) (s : List (Form E)) :
    Module.finrank ℝ K ≤ s.length + Module.finrank ℝ (restrictSpace K s) := by
  induction s generalizing K with
  | nil =>
    change Module.finrank ℝ K ≤ 0 + Module.finrank ℝ K
    omega
  | cons f fs ih =>
    change Module.finrank ℝ K ≤ fs.length+1 + Module.finrank ℝ (restrictSpace (K ⊓ LinearMap.ker f.toLinearMap) fs)
    by_cases h : K ≤ LinearMap.ker f.toLinearMap
    · rw [inf_eq_left.mpr h]
      have := ih K
      omega
    · have := drop_one K f h
      have := ih (K ⊓ LinearMap.ker f.toLinearMap)
      omega

/-- Number of chosen equations minus the codimension of their common
kernel inside the starting subspace. -/
noncomputable def nullity (K : Submodule ℝ E) (s : List (Form E)) : ℕ :=
  s.length + Module.finrank ℝ (restrictSpace K s) - Module.finrank ℝ K

private theorem sign_step (K : Submodule ℝ E) (f : Form E) (s : List (Form E)) :
    (-1 : ℤ) ^ nullity K (f :: s) =
      (if K ≤ LinearMap.ker f.toLinearMap then (-1 : ℤ) else 1) *
        (-1 : ℤ) ^ nullity (K ⊓ LinearMap.ker f.toLinearMap) s := by
  by_cases h : K ≤ LinearMap.ker f.toLinearMap
  · rw [if_pos h,inf_eq_left.mpr h]
    have hs : nullity K (f::s) = nullity K s + 1 := by
      have := codim_le_length K s
      change s.length + 1 + Module.finrank ℝ (restrictSpace (K ⊓ LinearMap.ker f.toLinearMap) s)
        - Module.finrank ℝ K = (s.length + Module.finrank ℝ (restrictSpace K s) - Module.finrank ℝ K) + 1
      rw [inf_eq_left.mpr h]
      omega
    rw [hs,pow_succ,mul_comm]
  · rw [if_neg h,one_mul]
    have d := drop_one K f h
    congr 1
    change s.length+1+Module.finrank ℝ (restrictSpace (K ⊓ LinearMap.ker f.toLinearMap) s)-Module.finrank ℝ K =
      s.length+Module.finrank ℝ (restrictSpace (K ⊓ LinearMap.ker f.toLinearMap) s)-
        Module.finrank ℝ (K ⊓ LinearMap.ker f.toLinearMap : Submodule ℝ E)
    omega

/-- A finite signed rank sum for all strict sign patterns; the sublist
enumeration preserves multiplicity when two hyperplanes coincide. -/
theorem strictCount_eq_rank_sum (K : Submodule ℝ E) (fs : List (Form E)) :
    strictCount K fs = ((choices fs).map (fun s => (-1 : ℤ) ^ nullity K s)).sum := by
  classical
  induction fs generalizing K with
  | nil =>
    have h : ∃ x : E, x ∈ K := ⟨0,K.zero_mem⟩
    simp [strictCount,cells,hit,choices,nullity,restrictSpace,h]
  | cons f fs ih =>
    rw [deletion_restriction, ih, ih]
    simp only [choices,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      sign_step]
    congr 1
    induction choices fs with
    | nil => simp
    | cons a l ihl => simp only [List.map_cons,List.sum_cons,mul_add]; rw [ihl]

end GameUniqueness.Arrangements

end

section

/- Extracted from GameUniqueness.StrictGame. -/

open scoped BigOperators
namespace GameUniqueness
variable {R C : Type*} [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]

/-- Strict negativity of the game value is an open cone feasibility question,
even for matrices with exact ties. -/
theorem negative_iff_strict_vector {A : R → C → ℝ} {v : ℝ}
    {p : R → ℝ} {q : C → ℝ} (hp : RowOptimalAt A v p) (hq : ColOptimalAt A v q) :
    v < 0 ↔ ∃ x : C → ℝ, (∀ j, 0 < x j) ∧ ∀ i, rowPay A x i < 0 := by
  classical
  constructor
  · intro hv
    let b := 1 + ∑ i : R, |∑ j : C, A i j|
    have hb : 0 < b := by dsimp [b]; positivity
    let ε := -v / (2*b)
    have he : 0 < ε := div_pos (neg_pos.mpr hv) (by positivity)
    refine ⟨fun j => q j + ε, fun j => add_pos_of_nonneg_of_pos (hq.1.1 j) he, ?_⟩
    intro i
    have hsum : (∑ j, A i j) ≤ b := calc
      _ ≤ |∑ j, A i j| := le_abs_self _
      _ ≤ ∑ r : R, |∑ j : C, A r j| :=
        Finset.single_le_sum (f := fun r : R => |∑ j : C, A r j|)
          (fun k _ => abs_nonneg _) (Finset.mem_univ i)
      _ ≤ b := by dsimp [b]; linarith
    have hid : ε * b = -v / 2 := by
      dsimp [ε]
      field_simp [hb.ne']
    have hpay : rowPay A (fun j => q j + ε) i = rowPay A q i + (∑ j, A i j) * ε := by
      simp [rowPay,mul_add,Finset.sum_add_distrib,Finset.sum_mul]
    rw [hpay]
    have hbnd := mul_le_mul_of_nonneg_right hsum he.le
    rw [mul_comm b ε,hid] at hbnd
    linarith only [hq.2 i, hbnd, hv]
  · rintro ⟨x,hpos,hneg⟩
    let s := ∑ j, x j
    have hs : 0 < s := Finset.sum_pos (fun j _ => hpos j) Finset.univ_nonempty
    let z := fun j => x j / s
    have hz : IsStrategy z := ⟨fun j => div_nonneg (hpos j).le hs.le, by
      dsimp [z]; rw [← Finset.sum_div]; exact div_self hs.ne'⟩
    have hzr (i : R) : rowPay A z i < 0 := by
      simpa [rowPay,z,mul_div_assoc,Finset.sum_div] using div_neg_of_neg_of_pos (hneg i) hs
    let ranges := Finset.univ.image (rowPay A z)
    have hn : ranges.Nonempty := Finset.univ_nonempty.image _
    let u := ranges.max' hn
    have hu : u < 0 := by
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (ranges.max'_mem hn)
      change ranges.max' hn < 0
      rw [← hi]
      exact hzr i
    exact (weak_duality hp (show ColOptimalAt A u z from
      ⟨hz,fun i => Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩)).trans_lt hu

def signScalar (b : Bool) : ℝ := if b then 1 else -1
def flipped (A : R → C → ℝ) (r : R → Bool) (c : C → Bool) (i : R) (j : C) :=
  signScalar (r i) * A i j * signScalar (c j)

omit [Fintype R] [Nonempty R] [Nonempty C] in
private theorem rowPay_flip (A : R → C → ℝ) (r : R → Bool) (c : C → Bool)
    (x : C → ℝ) (i : R) :
    rowPay (flipped A r c) x i = signScalar (r i) * rowPay A (fun j => signScalar (c j) * x j) i := by
  unfold rowPay flipped
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem flipped_negative_iff (A : R → C → ℝ) (r : R → Bool) (c : C → Bool)
    {p : R → ℝ} {q : C → ℝ} {v : ℝ}
    (hp : RowOptimalAt (flipped A r c) v p) (hq : ColOptimalAt (flipped A r c) v q) :
    v < 0 ↔ ∃ x : C → ℝ, (∀ j, 0 < signScalar (c j) * x j) ∧
      ∀ i, signScalar (r i) * rowPay A x i < 0 := by
  rw [negative_iff_strict_vector hp hq]
  have cancel (b : Bool) (z : ℝ) : signScalar b * (signScalar b * z) = z := by
    cases b <;> simp [signScalar]
  constructor
  · rintro ⟨x,hx,hy⟩
    refine ⟨fun j => signScalar (c j) * x j,fun j => (cancel _ _).symm ▸ hx j,?_⟩
    intro i
    rw [← rowPay_flip]
    exact hy i
  · rintro ⟨x,hx,hy⟩
    refine ⟨fun j => signScalar (c j) * x j,hx,?_⟩
    intro i
    simpa only [rowPay_flip, cancel] using hy i

end GameUniqueness

end

section

/- Extracted from GameUniqueness.RankGame. -/

namespace GameUniqueness.RankGame
open Set MeasureTheory Arrangements
open scoped BigOperators ENNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def region {n : ℕ} (fs : Fin n → Form E) (s : Fin n → Bool) : Set E :=
  {x | ∀ i, 0 < signScalar (s i) * fs i x}

private theorem sum_split {n : ℕ} (g : (Fin (n+1) → Bool) → ℤ) :
    ∑ s, g s = (∑ s, g (Fin.cons true s)) + ∑ s, g (Fin.cons false s) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp g, Fintype.sum_prod_type]
  exact Fintype.sum_bool _

theorem sum_cells {n : ℕ} (fs : Fin n → Form E) (tail : List (Form E))
    (H : Set E → ℤ) :
    ((cells (List.ofFn fs ++ tail)).map H).sum =
      ∑ s : Fin n → Bool, ((cells tail).map (fun C => H (C ∩ region fs s))).sum := by
  induction n generalizing H with
  | zero =>
    have h (s : Fin 0 → Bool) : region fs s = Set.univ := by ext; simp [region]
    simp [h]
  | succ n ih =>
    rw [List.ofFn_succ, List.cons_append, cells, List.map_append, List.sum_append, sum_split]
    simp only [List.map_map,Function.comp_def]
    rw [ih, ih]
    have he (C : Set E) (s : Fin n → Bool) (b : Bool) :
        C ∩ region fs (Fin.cons b s) =
        (C ∩ region (fun i : Fin n => fs i.succ) s) ∩
          (if b then pos (fs 0) else neg (fs 0)) := by
      ext x
      cases b <;> simp [region,Fin.forall_fin_succ,signScalar,pos,neg] <;> tauto
    simp only [he, if_true, Bool.false_eq_true, if_false]

abbrev Board (n : ℕ) := BandLaw.Board n

def flipBoard {n : ℕ} (r c : Fin n → Bool) (b : Board n) : Board n :=
  fun j i => flipped (fun i j => b j i) r c i j

noncomputable def rowForms {n k : ℕ} (b : Fin n → Fin k → ℝ) (i : Fin k) : Form (Fin n → ℝ) :=
  -((LinearMap.proj i).comp (Matrix.mulVecLin (fun i j => b j i))).toContinuousLinearMap

noncomputable def colForms {n : ℕ} (j : Fin n) : Form (Fin n → ℝ) :=
  ContinuousLinearMap.proj j

noncomputable def gameArrangement {n k : ℕ} (b : Fin n → Fin k → ℝ) : List (Form (Fin n → ℝ)) :=
  List.ofFn (rowForms b) ++ List.ofFn colForms

noncomputable def gameRankSum {n k : ℕ} (b : Fin n → Fin k → ℝ) : ℤ :=
  ((choices (gameArrangement b)).map (fun s => (-1 : ℤ) ^ nullity ⊤ s)).sum

/-- Number of exact sign flips giving negative value, retaining all degeneracies. -/
theorem signed_board_count {n : ℕ} (hn : 0 < n) (b : Board n) :
    (∑ r : Fin n → Bool, ∑ c : Fin n → Bool,
      (if boardValue hn (flipBoard r c b) < 0 then 1 else 0 : ℤ)) = gameRankSum b := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have eq_neg (r c : Fin n → Bool) :
      boardValue hn (flipBoard r c b) < 0 ↔
        (region colForms c ∩ region (rowForms b) r).Nonempty := by
    obtain ⟨p,q,hp,hq⟩ := boardValue_spec hn (flipBoard r c b)
    rw [flipped_negative_iff (fun i j => b j i) r c hp hq]
    apply exists_congr
    intro x
    apply and_congr_right
    intro _
    apply forall_congr'
    intro i
    change signScalar (r i) * rowPay (fun i j => b j i) x i < 0 ↔
      0 < signScalar (r i) * -rowPay (fun i j => b j i) x i
    simp
  let H := fun C : Set (Fin n → ℝ) => if ∃ x ∈ (⊤ : Submodule ℝ (Fin n → ℝ)), x ∈ C then (1 : ℤ) else 0
  have h₁ := sum_cells (rowForms b) (List.ofFn colForms) H
  have h₂ (r : Fin n → Bool) := sum_cells (colForms (n := n)) [] (fun C => H (C ∩ region (rowForms b) r))
  simp only [List.append_nil] at h₂
  simp_rw [h₂] at h₁
  change _ = ((choices (gameArrangement b)).map _).sum
  rw [← strictCount_eq_rank_sum]
  change _ = ((cells (List.ofFn (rowForms b) ++ List.ofFn colForms)).map H).sum
  rw [h₁]
  simp only [cells, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, univ_inter]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro c _
  simp [H, eq_neg, Set.Nonempty]

theorem iid_preserves_flipBoard (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) {n : ℕ} (r c : Fin n → Bool) :
    MeasurePreserving (flipBoard r c) (iidColumns μ n) (iidColumns μ n) := by
  let g := fun (j i : Fin n) (x : ℝ) => signScalar (r i) * x * signScalar (c j)
  have hg (j i) : MeasurePreserving (g j i) μ μ := by
    cases hr : r i <;> cases hc : c j <;>
      first | simpa [g, hr, hc, signScalar] using hsymm
            | rw [show g j i = id by funext x; simp [g, hr, hc, signScalar, id]]
              exact MeasurePreserving.id μ
  exact BandLaw.preserve_coordinates (Measure.pi fun _ : Fin n => μ)
    (fun j x i => g j i (x i)) (fun j => BandLaw.preserve_coordinates μ (g j) (hg j))

private theorem mem_restrictSpace (K : Submodule ℝ E) (fs : List (Form E)) (x : E) :
    x ∈ restrictSpace K fs ↔ x ∈ K ∧ ∀ f ∈ fs, f x = 0 := by
  induction fs generalizing K with
  | nil => simp [restrictSpace]
  | cons f fs ih =>
    rw [restrictSpace, ih]
    simp only [Submodule.mem_inf,LinearMap.mem_ker, List.mem_cons,forall_eq_or_imp]
    tauto

noncomputable def selectedForms {n k : ℕ} (b : Fin n → Fin k → ℝ) (I : Finset (Fin k)) (J : Finset (Fin n)) :=
  I.toList.map (rowForms b) ++ Jᶜ.toList.map colForms

noncomputable def selectedMatrix {n k : ℕ} (b : Fin n → Fin k → ℝ) (I : Finset (Fin k)) (J : Finset (Fin n)) :
    Matrix (↑I) (↑J) ℝ := fun i j => b j.1 i.1

private theorem selected_ker {n k : ℕ} (b : Fin n → Fin k → ℝ) (I : Finset (Fin k)) (J : Finset (Fin n)) (x : Fin n → ℝ) :
    x ∈ restrictSpace ⊤ (selectedForms b I J) ↔
      (∀ i ∈ I, (∑ j, b j i * x j) = 0) ∧ ∀ j ∉ J, x j = 0 := by
  rw [mem_restrictSpace]
  simp only [selectedForms, Submodule.mem_top, true_and, List.mem_append, List.mem_map,
    Finset.mem_toList, Finset.mem_compl, forall_eq_or_imp]
  constructor
  · intro h
    constructor
    · intro i hi
      have hv := h (rowForms b i) (Or.inl ⟨i,hi,rfl⟩)
      exact neg_eq_zero.mp hv
    · exact fun j hj => h (colForms j) (Or.inr ⟨j,hj,rfl⟩)
  · rintro ⟨hI,hJ⟩ f (⟨i,hi,rfl⟩|⟨j,hj,rfl⟩)
    · exact neg_eq_zero.mpr (hI i hi)
    · exact hJ j hj

private theorem restrict_sum {n k} (b : Fin n → Fin k → ℝ) (J : Finset (Fin n)) (x : Fin n → ℝ)
    (h : ∀ j ∉ J, x j = 0) (i : Fin k) :
    (∑ j : J, b j.1 i * x j.1) = ∑ j, b j i * x j := by
  rw [← Finset.sum_subtype J (p := fun j => j ∈ J) (fun _ => Iff.rfl) (fun j => b j i * x j)]
  exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by simp [h j hj])

noncomputable def selectedKernelEquiv {n k : ℕ} (b : Fin n → Fin k → ℝ) (I : Finset (Fin k)) (J : Finset (Fin n)) :
    restrictSpace ⊤ (selectedForms b I J) ≃ₗ[ℝ] LinearMap.ker (selectedMatrix b I J).mulVecLin where
  toFun x := ⟨fun j => x.1 j.1, by
    apply funext
    intro i
    obtain ⟨hI,hJ⟩ := (selected_ker b I J x.1).mp x.2
    exact (restrict_sum b J x.1 hJ i.1).trans (hI i.1 i.2)⟩
  invFun y := ⟨fun j => if hj : j ∈ J then y.1 ⟨j,hj⟩ else 0, by
    rw [selected_ker]
    have h₀ : ∀ j ∉ J, (if hj : j ∈ J then y.1 ⟨j,hj⟩ else 0) = 0 :=
      fun j hj => dif_neg hj
    refine ⟨?_, h₀⟩
    intro i hi
    rw [← restrict_sum b J _ h₀ i]
    simpa only [dif_pos (Subtype.property _)] using
      (show (∑ j : J, b j.1 i * y.1 j) = 0 from congrFun (LinearMap.mem_ker.mp y.2) ⟨i,hi⟩)⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ J
    · exact dif_pos hj
    · exact (dif_neg hj).trans (((selected_ker b I J x.1).mp x.2).2 j hj).symm
  right_inv y := by
    apply Subtype.ext
    funext j
    exact dif_pos j.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For the chosen row and free-column masks the arrangement exponent is rows
minus the rank of the actual rectangular submatrix, including empty masks. -/
theorem submatrix_nullity {n k : ℕ} (b : Fin n → Fin k → ℝ) (I : Finset (Fin k)) (J : Finset (Fin n)) :
    nullity ⊤ (selectedForms b I J) =
      I.card - Module.finrank ℝ (LinearMap.range (selectedMatrix b I J).mulVecLin) := by
  have h := (selectedMatrix b I J).mulVecLin.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi,Fintype.card_coe] at h
  rw [nullity, (selectedKernelEquiv b I J).finrank_eq]
  simp only [selectedForms, List.length_append, List.length_map, Finset.length_toList,
    Finset.card_compl,Fintype.card_fin,finrank_top,Module.finrank_pi]
  have hj : J.card ≤ n := by simpa using J.card_le_univ
  omega

private def indices {n : ℕ} (s : Fin n → Bool) := (List.finRange n).filter s

private theorem sum_selections {n : ℕ} (fs : Fin n → Form E) (tail : List (Form E))
    (H : List (Form E) → ℤ) :
    ((choices (List.ofFn fs ++ tail)).map H).sum =
      ∑ s : Fin n → Bool, ((choices tail).map (fun l => H ((indices s).map fs ++ l))).sum := by
  induction n generalizing H with
  | zero =>
    simp [indices]
  | succ n ih =>
    rw [List.ofFn_succ, List.cons_append, choices, List.map_append, List.sum_append, sum_split]
    simp only [List.map_map,Function.comp_def]
    rw [ih, ih]
    simp [indices, List.finRange_succ, List.filter_map, List.map_map,Function.comp_def,add_comm]

private noncomputable def subsetEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun s := (indices s).toFinset
  invFun I := fun i => decide (i ∈ I)
  left_inv s := by funext i; cases h : s i <;> simp [indices,h]
  right_inv I := by ext i; simp [indices]

private noncomputable def freeEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) :=
  (subsetEquiv n).trans
    { toFun := fun S => Sᶜ, invFun := fun S => Sᶜ, left_inv := compl_compl, right_inv := compl_compl }

theorem gameRankSum_submatrices {n k : ℕ} (b : Fin n → Fin k → ℝ) :
    gameRankSum b = ∑ I : Finset (Fin k), ∑ J : Finset (Fin n),
      (-1 : ℤ) ^ (I.card - Module.finrank ℝ (LinearMap.range (selectedMatrix b I J).mulVecLin)) := by
  classical
  let H := fun s : List (Form (Fin n → ℝ)) => (-1 : ℤ) ^ nullity ⊤ s
  have h₁ := sum_selections (rowForms b) (List.ofFn colForms) H
  have h₂ (r : Fin k → Bool) := sum_selections (colForms (n := n)) []
    (fun l => H ((indices r).map (rowForms b) ++ l))
  simp only [List.append_nil] at h₂
  simp_rw [h₂] at h₁
  change ((choices (List.ofFn (rowForms b) ++ List.ofFn colForms)).map H).sum = _
  rw [h₁, ← (subsetEquiv k).sum_comp]
  apply Finset.sum_congr rfl
  intro r _
  rw [← (freeEquiv n).sum_comp]
  apply Finset.sum_congr rfl
  intro c _
  simp only [choices,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,List.append_nil,H]
  rw [← submatrix_nullity]
  congr 1
  let fs := (indices r).map (rowForms b) ++ (indices c).map colForms
  let gs := selectedForms b (subsetEquiv k r) (freeEquiv n c)
  change nullity ⊤ fs = nullity ⊤ gs
  have hset (f) : f ∈ fs ↔ f ∈ gs := by
    simp [fs,gs,selectedForms,subsetEquiv,freeEquiv]
  have hlen {m : ℕ} (s : Fin m → Bool) : (indices s).toFinset.card = (indices s).length :=
    List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)
  have hl : fs.length = gs.length := by
    simp [fs,gs,selectedForms,subsetEquiv,freeEquiv,hlen]
  have hk : restrictSpace ⊤ fs = restrictSpace ⊤ gs := by
    ext x
    simp only [mem_restrictSpace, hset]
  have hd := congrArg (fun S : Submodule ℝ (Fin n → ℝ) => Module.finrank ℝ S) hk
  change Module.finrank ℝ (restrictSpace ⊤ fs) = Module.finrank ℝ (restrictSpace ⊤ gs) at hd
  unfold nullity
  rw [hl, hd]

def reflected {n : ℕ} (b : Board n) : Board n := fun j i => -b i j

theorem reflected_value {n : ℕ} (hn : 0 < n) (b : Board n) :
    boardValue hn (reflected b) = -boardValue hn b := by
  obtain ⟨p,q,hp,hq⟩ := boardValue_spec hn b
  obtain ⟨p',q',hp',hq'⟩ := boardValue_spec hn (reflected b)
  apply saddle_value_unique hp' hq' (p' := q) (q' := p)
  · refine ⟨hq.1,fun j => ?_⟩
    simpa [reflected,colPay,rowPay,mul_neg,Finset.sum_neg_distrib,mul_comm] using neg_le_neg (hq.2 j)
  · refine ⟨hp.1,fun i => ?_⟩
    simpa [reflected,colPay,rowPay,neg_mul,Finset.sum_neg_distrib,mul_comm] using neg_le_neg (hp.2 i)

theorem positive_board_count {n : ℕ} (hn : 0 < n) (b : Board n) :
    (∑ r : Fin n → Bool, ∑ c : Fin n → Bool,
      (if 0 < boardValue hn (flipBoard r c b) then 1 else 0 : ℤ)) =
      ∑ I : Finset (Fin n), ∑ J : Finset (Fin n), (-1 : ℤ) ^ (J.card - (selectedMatrix b I J).rank) := by
  have e (r c : Fin n → Bool) : flipBoard c r (reflected b) = reflected (flipBoard r c b) := by
    ext j i
    dsimp [flipBoard, flipped, reflected]
    ring
  have h := (signed_board_count hn (reflected b)).trans (gameRankSum_submatrices (reflected b))
  simp_rw [e, reflected_value, neg_lt_zero] at h
  rw [Finset.sum_comm, h, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro J _
  have hm : selectedMatrix (reflected b) J I = -(selectedMatrix b I J).transpose := rfl
  rw [hm]
  have hneg (M : Matrix (↑J) (↑I) ℝ) : (-M).mulVecLin = -M.mulVecLin := by
    ext x i
    simp [Matrix.mulVecLin_apply, Matrix.neg_mulVec]
  rw [hneg, LinearMap.range_neg]
  change (-1 : ℤ) ^ (J.card - (selectedMatrix b I J).transpose.rank) = _
  rw [Matrix.rank_transpose]

private theorem parity_local {i j r : ℕ} (hi : r ≤ i) (hj : r ≤ j) :
    (1 : ℤ) + (-1 : ℤ) ^ (i+j) - (-1 : ℤ) ^ (i-r) - (-1 : ℤ) ^ (j-r) =
      if i % 2 = j % 2 ∧ (min i j - r) % 2 = 1 then 4 else 0 := by
  simp only [neg_one_pow_eq_ite, Nat.even_iff]
  split_ifs <;> norm_num <;> omega

def oddDefect {n : ℕ} (b : Board n) (I J : Finset (Fin n)) : Prop :=
  I.card % 2 = J.card % 2 ∧ (min I.card J.card - (selectedMatrix b I J).rank) % 2 = 1

theorem zero_board_count {n : ℕ} (hn : 0 < n) (b : Board n) :
    (∑ r : Fin n → Bool, ∑ c : Fin n → Bool,
      (if boardValue hn (flipBoard r c b) = 0 then 1 else 0 : ℤ)) =
      ∑ I : Finset (Fin n), ∑ J : Finset (Fin n), (if oddDefect b I J then (4 : ℤ) else 0) := by
  classical
  let V := fun r c => boardValue hn (flipBoard r c b)
  have hneg := (signed_board_count hn b).trans (gameRankSum_submatrices b)
  have hpos := positive_board_count hn b
  have partition (r c) : (if V r c = 0 then (1 : ℤ) else 0) =
      1 - (if V r c < 0 then 1 else 0) - (if 0 < V r c then 1 else 0) := by
    rcases lt_trichotomy (V r c) 0 with h|h|h
    · simp [h, h.ne, not_lt_of_ge h.le]
    · simp [h]
    · simp [h, h.ne', not_lt_of_ge h.le]
  have hj : (∑ J : Finset (Fin n), (-1 : ℤ) ^ J.card) = 0 := by
    haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    simpa using Finset.sum_powerset_neg_one_pow_card_of_nonempty (Finset.univ_nonempty (α := Fin n))
  have hcross : (∑ I : Finset (Fin n), ∑ J : Finset (Fin n), (-1 : ℤ) ^ (I.card + J.card)) = 0 := by
    simp_rw [pow_add, ← Finset.mul_sum, hj, mul_zero, Finset.sum_const_zero]
  change (∑ r, ∑ c, (if V r c = 0 then (1 : ℤ) else 0)) = _
  simp_rw [partition, Finset.sum_sub_distrib]
  dsimp only [V]
  rw [hneg,hpos]
  have hid (I J : Finset (Fin n)) := parity_local
    (show (selectedMatrix b I J).rank ≤ I.card by simpa using (selectedMatrix b I J).rank_le_card_height)
    (show (selectedMatrix b I J).rank ≤ J.card by simpa using (selectedMatrix b I J).rank_le_card_width)
  have step (I J : Finset (Fin n)) :
      (if oddDefect b I J then (4 : ℤ) else 0) =
      1 + (-1 : ℤ) ^ (I.card + J.card) - (-1 : ℤ) ^ (I.card - (selectedMatrix b I J).rank) -
        (-1 : ℤ) ^ (J.card - (selectedMatrix b I J).rank) := by
    rw [hid]
    unfold oddDefect
    split_ifs <;> first | rfl | contradiction
  simp_rw [step,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [hcross,add_zero]
  simp [Fintype.card_fun,Matrix.rank]

/-- With independent uniform row and column masks, the exact tie probability
is four times the mean conditional frequency of the parity-and-rank defect. -/
theorem iid_tie_rank_parity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) {n : ℕ} (hn : 0 < n) :
    (2 : ℝ≥0∞) ^ n * ((2 : ℝ≥0∞) ^ n * iidColumns μ n {b | boardValue hn b = 0}) =
      ∫⁻ b, ∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
        (if oddDefect b I J then (4 : ℝ≥0∞) else 0) ∂(iidColumns μ n) := by
  classical
  let ν := iidColumns μ n
  let S : Set (Board n) := {b | boardValue hn b = 0}
  have hS : MeasurableSet S := (measurable_boardValue hn) (measurableSet_singleton 0)
  let D := fun r c : Fin n → Bool => flipBoard r c ⁻¹' S
  have hinv := iid_preserves_flipBoard μ hsymm (n := n)
  have hD (r c) : MeasurableSet (D r c) := (hinv r c).measurable hS
  let F := fun (r c : Fin n → Bool) => (D r c).indicator (fun _ => (1 : ℝ≥0∞))
  have hm (r c) : Measurable (F r c) := measurable_const.indicator (hD r c)
  have hpoint (b : Board n) : (∑ r, ∑ c, F r c b) =
      ∑ I : Finset (Fin n), ∑ J : Finset (Fin n), (if oddDefect b I J then (4 : ℝ≥0∞) else 0) := by
    have hnat : (∑ r : Fin n → Bool, ∑ c : Fin n → Bool,
      (if boardValue hn (flipBoard r c b) = 0 then 1 else 0 : ℕ)) =
      ∑ I : Finset (Fin n), ∑ J : Finset (Fin n), (if oddDefect b I J then (4 : ℕ) else 0) := by
      apply Int.ofNat_inj.mp
      simpa [apply_ite] using zero_board_count hn b
    have hc := congrArg (fun m : ℕ => (m : ℝ≥0∞)) hnat
    simpa [F,D,S,Set.indicator_apply,apply_ite] using hc
  rw [← lintegral_congr hpoint, lintegral_finset_sum _ (fun r _ => Finset.measurable_sum _ (fun c _ => hm r c))]
  have hrow (r : Fin n → Bool) : (∫⁻ b, ∑ c, F r c b ∂ν) = (2 : ℝ≥0∞)^n * ν S := by
    rw [lintegral_finset_sum _ (fun c _ => hm r c)]
    have hh (c) : (∫⁻ b, F r c b ∂ν) = ν S :=
      (lintegral_indicator_one (hD r c)).trans ((hinv r c).measure_preimage hS.nullMeasurableSet)
    simp [hh, Fintype.card_fun, nsmul_eq_mul]
  change _ = ∑ r, (∫⁻ b, ∑ c, F r c b ∂ν)
  simp [hrow,Fintype.card_fun,nsmul_eq_mul,S,ν]

end GameUniqueness.RankGame

end

section

/- Extracted from GameUniqueness.TieRates. -/

namespace GameUniqueness.TieRates
open MeasureTheory Set RankGame
open scoped Classical ENNReal BigOperators

theorem iid_restrict {I J X : Type*} [Fintype I] [Fintype J] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (e : J ↪ I) :
    MeasurePreserving (fun (x : I → X) j => x (e j))
      (Measure.pi fun _ : I => μ) (Measure.pi fun _ : J => μ) := by
  classical
  have hm : Measurable (fun (x : I → X) j => x (e j)) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply (e j))
  refine ⟨hm,(Measure.pi_eq ?_).symm⟩
  intro s hs
  let E := Equiv.ofInjective e e.injective
  let S := fun i : I => if h : i ∈ Set.range e then s (E.symm ⟨i,h⟩) else univ
  have hS (j : J) : S (e j) = s j := by
    have h : e j ∈ Set.range e := ⟨j,rfl⟩
    dsimp only [S]
    rw [dif_pos h]
    exact congrArg s (E.symm_apply_apply j)
  have he : (fun (x : I → X) j => x (e j)) ⁻¹' Set.univ.pi s = Set.univ.pi S := by
    ext x
    constructor
    · intro h i _
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hi
        rw [hS]
        exact h j (Set.mem_univ j)
      · simp only [S,dif_neg hi,mem_univ]
    · exact fun h j _ => hS j ▸ h (e j) (Set.mem_univ _)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),he,Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ ((Finset.univ : Finset J).image e))
    (f := fun i => μ (S i)) (by
      intro i _ hi
      have h : i ∉ Set.range e := by simpa using hi
      simp only [S,dif_neg h,measure_univ])]
  rw [Finset.prod_image (fun a _ b _ h => e.injective h)]
  simp_rw [hS]

theorem iid_select_square (μ : Measure ℝ) [IsProbabilityMeasure μ] {k n : ℕ}
    (r c : Fin k ↪ Fin n) :
    MeasurePreserving (fun (b : Board n) (j i : Fin k) => b (c j) (r i))
      (iidColumns μ n) (iidColumns μ k) := by
  let cut := iid_restrict (Measure.pi fun _ : Fin n => μ) c
  let f := fun (x : Fin k → Fin n → ℝ) (j i : Fin k) => x j (r i)
  let ν := Measure.pi fun _ : Fin n => μ
  let η := Measure.pi fun _ : Fin k => μ
  have hm : Measurable f := measurable_pi_lambda _ fun j =>
    (iid_restrict μ r).measurable.comp (measurable_pi_apply j)
  have h : MeasurePreserving f (Measure.pi fun _ : Fin k => ν) (Measure.pi fun _ : Fin k => η) := by
    refine ⟨hm,(Measure.pi_eq ?_).symm⟩
    intro s hs
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have he : f ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun j => (fun (x : Fin n → ℝ) i => x (r i)) ⁻¹' s j) := by ext; rfl
    rw [he,Measure.pi_pi]
    exact Finset.prod_congr rfl fun j _ => (iid_restrict μ r).measure_preimage (hs j).nullMeasurableSet
  exact h.comp cut

def singular (k : ℕ) : Set (Board k) := {b | Matrix.det (n := Fin k) b = 0}

theorem weighted_subset_sum {R : Type*} [CommSemiring R] (b : R) (n : ℕ) :
    (∑ I : Finset (Fin n), b ^ I.card) = (1+b)^n := by
  simpa using (Finset.prod_one_add (s := (Finset.univ : Finset (Fin n))) (f := fun _ => b)).symm

noncomputable def diagonalTransform (b : ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)^2 * b^k) / 4^n

noncomputable def transformedBase (b : ℝ) : ℝ := (1 + Real.sqrt b)^2 / 4

/-- Matching upper and lower exponential rates for the square-size diagonal of
the independent binomial masks. Only a factor n+1 is lost at finite n. -/
theorem diagonal_sandwich {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    (transformedBase b)^n / (n+1) ≤ diagonalTransform b n ∧
    diagonalTransform b n ≤ (transformedBase b)^n := by
  let f := fun k : ℕ => (Real.sqrt b)^k * n.choose k
  let s := Finset.range (n+1)
  have hsum : (∑ k ∈ s, f k) = (1+Real.sqrt b)^n := by
    simpa [f,s, add_comm (1 : ℝ) (Real.sqrt b)] using ((Commute.all (Real.sqrt b) 1).add_pow n).symm
  have hpow (k) : f k ^ 2 = (n.choose k : ℝ)^2 * b^k := by
    rw [show f k = _ from rfl, mul_pow, pow_right_comm, Real.sq_sqrt hb, mul_comm]
  have hlo := sq_sum_le_card_mul_sum_sq (s := s) (f := f)
  have hhi := Finset.sum_sq_le_sq_sum_of_nonneg (s := s) (f := f) (fun i _ => by dsimp [f]; positivity)
  rw [hsum] at hlo hhi
  simp_rw [hpow] at hlo hhi
  simp only [s,Finset.card_range,Nat.cast_add,Nat.cast_one] at hlo hhi
  have hbase : (transformedBase b)^n = ((1+Real.sqrt b)^n)^2 / 4^n := by
    rw [transformedBase,div_pow,pow_right_comm]
  rw [hbase]
  unfold diagonalTransform
  constructor
  · apply (div_le_iff₀ (by positivity : (0:ℝ)<n+1)).mpr
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by simpa [mul_comm] using hlo) (by positivity)
  · exact div_le_div_of_nonneg_right hhi (by positivity)

end GameUniqueness.TieRates

end

section

/- Extracted from GameUniqueness.RectangularCover. -/

namespace GameUniqueness.RectangularCover
open Set MeasureTheory Arrangements
open RectangularBand (Board iid boardValue boardValue_spec measurable_boardValue)
open RankGame (region sum_cells rowForms colForms gameRankSum gameArrangement gameRankSum_submatrices selectedMatrix)
open scoped Classical ENNReal BigOperators

def flipBoard {m n : ℕ} (r : Fin m → Bool) (c : Fin n → Bool) (b : Board m n) : Board m n :=
  fun j i => flipped (fun i j => b j i) r c i j

theorem signed_board_count {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (b : Board m n) :
    (∑ r : Fin m → Bool, ∑ c : Fin n → Bool,
      (if RectangularBand.boardValue hm hn (flipBoard r c b) < 0 then 1 else 0 : ℤ)) = gameRankSum b := by
  classical
  haveI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have eq_neg (r : Fin m → Bool) (c : Fin n → Bool) :
      RectangularBand.boardValue hm hn (flipBoard r c b) < 0 ↔
        (region colForms c ∩ region (rowForms b) r).Nonempty := by
    obtain ⟨p,q,hp,hq⟩ := RectangularBand.boardValue_spec hm hn (flipBoard r c b)
    rw [flipped_negative_iff (fun i j => b j i) r c hp hq]
    apply exists_congr
    intro x
    apply and_congr_right
    intro _
    apply forall_congr'
    intro i
    change signScalar (r i) * rowPay (fun i j => b j i) x i < 0 ↔
      0 < signScalar (r i) * -rowPay (fun i j => b j i) x i
    simp
  let H := fun C : Set (Fin n → ℝ) => if ∃ x ∈ (⊤ : Submodule ℝ (Fin n → ℝ)), x ∈ C then (1 : ℤ) else 0
  have h₁ := sum_cells (rowForms b) (List.ofFn colForms) H
  have h₂ (r : Fin m → Bool) := sum_cells (colForms (n := n)) [] (fun C => H (C ∩ region (rowForms b) r))
  simp only [List.append_nil] at h₂
  simp_rw [h₂] at h₁
  change _ = ((choices (gameArrangement b)).map _).sum
  rw [← strictCount_eq_rank_sum]
  change _ = ((cells (List.ofFn (rowForms b) ++ List.ofFn colForms)).map H).sum
  rw [h₁]
  simp only [cells, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, univ_inter]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro c _
  simp [H, eq_neg, Set.Nonempty]

theorem iid_preserves_flipBoard (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) {m n : ℕ} (r : Fin m → Bool) (c : Fin n → Bool) :
    MeasurePreserving (flipBoard r c) (iid μ m n) (iid μ m n) := by
  let g := fun (j : Fin n) (i : Fin m) (x : ℝ) => signScalar (r i) * x * signScalar (c j)
  have hg (j i) : MeasurePreserving (g j i) μ μ := by
    cases hr : r i <;> cases hc : c j <;>
      first | simpa [g, hr, hc, signScalar] using hsymm
            | rw [show g j i = id by funext x; simp [g, hr, hc, signScalar, id]]
              exact MeasurePreserving.id μ
  exact BandLaw.preserve_coordinates (Measure.pi fun _ : Fin m => μ)
    (fun j x i => g j i (x i)) (fun j => BandLaw.preserve_coordinates μ (g j) (hg j))

theorem iid_select (μ : Measure ℝ) [IsProbabilityMeasure μ] {m n k l : ℕ}
    (r : Fin k ↪ Fin m) (c : Fin l ↪ Fin n) :
    MeasurePreserving (fun (b : Board m n) (j : Fin l) (i : Fin k) => b (c j) (r i))
      (iid μ m n) (iid μ k l) :=
  (measurePreserving_pi _ _ (fun _ : Fin l => TieRates.iid_restrict μ r)).comp
    (TieRates.iid_restrict (Measure.pi fun _ : Fin m => μ) c)

end GameUniqueness.RectangularCover

end

section

/- Extracted from GameUniqueness.RectangularTie. -/

namespace GameUniqueness.RectangularTie
open Set MeasureTheory
open RectangularBand (Board iid)
open RectangularCover (flipBoard signed_board_count iid_preserves_flipBoard)
open RankGame (gameRankSum_submatrices selectedMatrix)
open scoped Classical ENNReal BigOperators

private def reflected {m n : ℕ} (b : Board m n) : Board n m := fun j i => -b i j

private theorem reflected_value {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (b : Board m n) :
    RectangularBand.boardValue hn hm (reflected b) = -RectangularBand.boardValue hm hn b := by
  obtain ⟨p,q,hp,hq⟩ := RectangularBand.boardValue_spec hm hn b
  obtain ⟨p',q',hp',hq'⟩ := RectangularBand.boardValue_spec hn hm (reflected b)
  apply saddle_value_unique hp' hq' (p' := q) (q' := p)
  · refine ⟨hq.1,fun j => ?_⟩
    simpa [reflected,colPay,rowPay,mul_neg,Finset.sum_neg_distrib,mul_comm] using neg_le_neg (hq.2 j)
  · refine ⟨hp.1,fun i => ?_⟩
    simpa [reflected,colPay,rowPay,neg_mul,Finset.sum_neg_distrib,mul_comm] using neg_le_neg (hp.2 i)

theorem positive_board_count {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (b : Board m n) :
    (∑ r : Fin m → Bool, ∑ c : Fin n → Bool,
      (if 0 < RectangularBand.boardValue hm hn (flipBoard r c b) then 1 else 0 : ℤ)) =
      ∑ I : Finset (Fin m), ∑ J : Finset (Fin n), (-1 : ℤ) ^ (J.card - (selectedMatrix b I J).rank) := by
  have e (r : Fin m → Bool) (c : Fin n → Bool) : flipBoard c r (reflected b) = reflected (flipBoard r c b) := by
    ext j i
    dsimp [flipBoard, flipped, reflected]
    ring
  have h := (signed_board_count hn hm (reflected b)).trans (gameRankSum_submatrices (reflected b))
  simp_rw [e, reflected_value, neg_lt_zero] at h
  rw [Finset.sum_comm, h, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro J _
  have hm : selectedMatrix (reflected b) J I = -(selectedMatrix b I J).transpose := rfl
  rw [hm]
  have hneg (M : Matrix (↑J) (↑I) ℝ) : (-M).mulVecLin = -M.mulVecLin := by
    ext x i
    simp [Matrix.mulVecLin_apply, Matrix.neg_mulVec]
  rw [hneg, LinearMap.range_neg]
  change (-1 : ℤ) ^ (J.card - (selectedMatrix b I J).transpose.rank) = _
  rw [Matrix.rank_transpose]

private theorem parity_local {i j r : ℕ} (hi : r ≤ i) (hj : r ≤ j) :
    (1 : ℤ) + (-1 : ℤ) ^ (i+j) - (-1 : ℤ) ^ (i-r) - (-1 : ℤ) ^ (j-r) =
      if i % 2 = j % 2 ∧ (min i j - r) % 2 = 1 then 4 else 0 := by
  simp only [neg_one_pow_eq_ite, Nat.even_iff]
  split_ifs <;> norm_num <;> omega

def oddDefect {m n : ℕ} (b : Board m n) (I : Finset (Fin m)) (J : Finset (Fin n)) : Prop :=
  I.card % 2 = J.card % 2 ∧ (min I.card J.card - (selectedMatrix b I J).rank) % 2 = 1

theorem zero_board_count {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (b : Board m n) :
    (∑ r : Fin m → Bool, ∑ c : Fin n → Bool,
      (if RectangularBand.boardValue hm hn (flipBoard r c b) = 0 then 1 else 0 : ℤ)) =
      ∑ I : Finset (Fin m), ∑ J : Finset (Fin n), (if oddDefect b I J then (4 : ℤ) else 0) := by
  classical
  let V := fun r c => RectangularBand.boardValue hm hn (flipBoard r c b)
  have hneg := (signed_board_count hm hn b).trans (gameRankSum_submatrices b)
  have hpos := positive_board_count hm hn b
  have partition (r c) : (if V r c = 0 then (1 : ℤ) else 0) =
      1 - (if V r c < 0 then 1 else 0) - (if 0 < V r c then 1 else 0) := by
    rcases lt_trichotomy (V r c) 0 with h|h|h
    · simp [h, h.ne, not_lt_of_ge h.le]
    · simp [h]
    · simp [h, h.ne', not_lt_of_ge h.le]
  have hj : (∑ J : Finset (Fin n), (-1 : ℤ) ^ J.card) = 0 := by
    haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    simpa using Finset.sum_powerset_neg_one_pow_card_of_nonempty (Finset.univ_nonempty (α := Fin n))
  have hcross : (∑ I : Finset (Fin m), ∑ J : Finset (Fin n), (-1 : ℤ) ^ (I.card + J.card)) = 0 := by
    simp_rw [pow_add, ← Finset.mul_sum, hj, mul_zero, Finset.sum_const_zero]
  change (∑ r, ∑ c, (if V r c = 0 then (1 : ℤ) else 0)) = _
  simp_rw [partition, Finset.sum_sub_distrib]
  dsimp only [V]
  rw [hneg,hpos]
  have hid (I : Finset (Fin m)) (J : Finset (Fin n)) := parity_local
    (show (selectedMatrix b I J).rank ≤ I.card by simpa using (selectedMatrix b I J).rank_le_card_height)
    (show (selectedMatrix b I J).rank ≤ J.card by simpa using (selectedMatrix b I J).rank_le_card_width)
  have step (I : Finset (Fin m)) (J : Finset (Fin n)) :
      (if oddDefect b I J then (4 : ℤ) else 0) =
      1 + (-1 : ℤ) ^ (I.card + J.card) - (-1 : ℤ) ^ (I.card - (selectedMatrix b I J).rank) -
        (-1 : ℤ) ^ (J.card - (selectedMatrix b I J).rank) := by
    rw [hid]
    unfold oddDefect
    split_ifs <;> first | rfl | contradiction
  simp_rw [step,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [hcross,add_zero]
  simp [Fintype.card_fun,Matrix.rank]

theorem iid_tie_rank_parity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : MeasurePreserving (fun x : ℝ => -x) μ μ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (2 : ℝ≥0∞) ^ m * ((2 : ℝ≥0∞) ^ n * iid μ m n {b | RectangularBand.boardValue hm hn b = 0}) =
      ∫⁻ b, ∑ I : Finset (Fin m), ∑ J : Finset (Fin n),
        (if oddDefect b I J then (4 : ℝ≥0∞) else 0) ∂(iid μ m n) := by
  classical
  let ν := iid μ m n
  let S : Set (Board m n) := {b | RectangularBand.boardValue hm hn b = 0}
  have hS : MeasurableSet S := (RectangularBand.measurable_boardValue hm hn) (measurableSet_singleton 0)
  let D := fun (r : Fin m → Bool) (c : Fin n → Bool) => flipBoard r c ⁻¹' S
  have hinv := iid_preserves_flipBoard μ hsymm (m := m) (n := n)
  have hD (r c) : MeasurableSet (D r c) := (hinv r c).measurable hS
  let F := fun (r : Fin m → Bool) (c : Fin n → Bool) => (D r c).indicator (fun _ => (1 : ℝ≥0∞))
  have hmF (r c) : Measurable (F r c) := measurable_const.indicator (hD r c)
  have hpoint (b : Board m n) : (∑ r, ∑ c, F r c b) =
      ∑ I : Finset (Fin m), ∑ J : Finset (Fin n), (if oddDefect b I J then (4 : ℝ≥0∞) else 0) := by
    have hnat : (∑ r : Fin m → Bool, ∑ c : Fin n → Bool,
      (if RectangularBand.boardValue hm hn (flipBoard r c b) = 0 then 1 else 0 : ℕ)) =
      ∑ I : Finset (Fin m), ∑ J : Finset (Fin n), (if oddDefect b I J then (4 : ℕ) else 0) := by
      apply Int.ofNat_inj.mp
      simpa [apply_ite] using zero_board_count hm hn b
    have hc := congrArg (fun m : ℕ => (m : ℝ≥0∞)) hnat
    simpa [F,D,S,Set.indicator_apply,apply_ite] using hc
  rw [← lintegral_congr hpoint, lintegral_finset_sum _ (fun r _ => Finset.measurable_sum _ (fun c _ => hmF r c))]
  have hrow (r : Fin m → Bool) : (∫⁻ b, ∑ c, F r c b ∂ν) = (2 : ℝ≥0∞)^n * ν S := by
    rw [lintegral_finset_sum _ (fun c _ => hmF r c)]
    have hh (c) : (∫⁻ b, F r c b ∂ν) = ν S :=
      (lintegral_indicator_one (hD r c)).trans ((hinv r c).measure_preimage hS.nullMeasurableSet)
    simp [hh, Fintype.card_fun, nsmul_eq_mul]
  change _ = ∑ r, (∫⁻ b, ∑ c, F r c b ∂ν)
  simp [hrow,Fintype.card_fun,nsmul_eq_mul,S,ν]

end GameUniqueness.RectangularTie

end

section

/- Extracted from GameUniqueness.SymmetricEndpoint. -/

namespace GameUniqueness.SymmetricEndpoint
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

/-- Equal point masses at +1 and -1. -/
noncomputable def fairSigns : Measure ℝ :=
  (2:ℝ≥0∞)⁻¹ • Measure.dirac 1 + (2:ℝ≥0∞)⁻¹ • Measure.dirac (-1)

instance : IsProbabilityMeasure fairSigns := by
  constructor
  simp [fairSigns,Measure.add_apply,Measure.smul_apply]
  simpa only [one_div] using ENNReal.add_halves (1:ℝ≥0∞)

theorem fairSigns_symmetric : MeasurePreserving (fun x : ℝ => -x) fairSigns fairSigns := by
  refine ⟨measurable_neg,?_⟩
  simp [fairSigns,Measure.map_add _ _ measurable_neg,Measure.map_smul,Measure.map_dirac,
    add_comm]

end GameUniqueness.SymmetricEndpoint

end

section

/- Extracted from GameUniqueness.RectangularDefect. -/

open MeasureTheory Set Module
open scoped ENNReal NNReal BigOperators

namespace GameUniqueness.RectangularDefect

private theorem singleton_lt_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {x : ℝ}
    (h : μ ≠ Measure.dirac x) : μ {x} < 1 := by
  apply lt_of_le_of_ne prob_le_one
  intro hx
  apply h
  have hc : μ ({x}ᶜ : Set ℝ) = 0 := by rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _),
    measure_univ,hx,tsub_self]
  ext s hs
  by_cases hm : x ∈ s
  · rw [Measure.dirac_apply_of_mem hm]
    exact le_antisymm prob_le_one (hx ▸ measure_mono (Set.singleton_subset_iff.mpr hm))
  · rw [Measure.dirac_apply' _ hs,indicator_of_notMem hm]
    apply measure_mono_null _ hc
    intro z hz he
    have ez : z = x := he
    exact hm (ez ▸ hz)

/-- The explicit ceiling max(P(X=0),1/2) works for every symmetric entry law. -/
theorem symmetric_atom_ceiling (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nonzero : μ ≠ Measure.dirac 0) :
    max (μ {0}) (1/2) < 1 ∧ ∀ x : ℝ, μ {x} ≤ max (μ {0}) (1/2) := by
  refine ⟨max_lt (singleton_lt_one nonzero) (by norm_num),?_⟩
  intro x
  by_cases hx : x = 0
  · subst x; exact le_max_left _ _
  · apply le_trans _ (le_max_right _ _)
    have he := sym.measure_preimage (measurableSet_singleton x).nullMeasurableSet
    have he' : (fun u : ℝ => -u) ⁻¹' {x} = {-x} := by ext u; simp [neg_eq_iff_eq_neg]
    rw [he'] at he
    have dis : Disjoint ({x} : Set ℝ) {-x} := Set.disjoint_singleton.mpr (by intro h; apply hx; linarith)
    have h2 := (measureReal_union (μ := μ) dis (measurableSet_singleton _)
      (measure_ne_top _ _) (measure_ne_top _ _)).symm.le.trans measureReal_le_one
    simp only [measureReal_def,he] at h2
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by norm_num)).mp
    rw [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat]
    linarith

private theorem separating_coordinates {I : Type*} [Fintype I] (W : Submodule ℝ (I → ℝ)) :
    ∃ S : Finset I, S.card ≤ finrank ℝ W ∧
      ∀ x y : W, (∀ i ∈ S, (x:I → ℝ) i = (y:I → ℝ) i) → x = y := by
  classical
  let f := fun i : I => (LinearMap.proj i : (I → ℝ) →ₗ[ℝ] ℝ).comp W.subtype
  obtain ⟨J,u,hu,hspan,hind⟩ := exists_linearIndependent' ℝ f
  letI := Finite.of_injective u hu
  letI := Fintype.ofFinite J
  let S := Finset.univ.map (⟨u,hu⟩ : J ↪ I)
  refine ⟨S,by simpa [S,Subspace.dual_finrank_eq] using hind.fintype_card_le_finrank,?_⟩
  intro x y hh
  let eval := Module.Dual.eval ℝ W (x-y)
  have hker : Submodule.span ℝ (range (f ∘ u)) ≤ LinearMap.ker eval := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change (x:I → ℝ) (u j) - (y:I → ℝ) (u j) = 0
    exact sub_eq_zero.mpr (hh _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  rw [hspan] at hker
  apply Subtype.ext
  funext i
  exact sub_eq_zero.mp (hker (Submodule.subset_span (Set.mem_range_self i)))

/-- A random vector with independent identically distributed entries hits a
fixed subspace of codimension d with probability at most a^d, where a bounds
each single-entry atom. -/
theorem subspace_mass {I : Type*} [Fintype I] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℝ≥0∞) (ha : a ≤ 1) (atoms : ∀ x : ℝ, μ {x} ≤ a) (W : Submodule ℝ (I → ℝ)) :
    (Measure.pi fun _ : I => μ) (W : Set (I → ℝ)) ≤ a^(Fintype.card I - finrank ℝ W) := by
  classical
  obtain ⟨S,hcard,hcoord⟩ := separating_coordinates W
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ) (fun i => i ∈ S)
  let X := (i : {i // i ∈ S}) → ℝ
  let Y := (i : {i // i ∉ S}) → ℝ
  let L : Measure X := Measure.pi fun _ : {i // i ∈ S} => μ
  let M : Measure Y := Measure.pi fun _ : {i // i ∉ S} => μ
  letI : IsProbabilityMeasure L := by dsimp [L]; infer_instance
  let D : Set (X × Y) := e.symm ⁻¹' (W : Set (I → ℝ))
  have hme : MeasurableSet D := e.symm.measurable W.closed_of_finiteDimensional.measurableSet
  have H : MeasurePreserving e (Measure.pi fun _ : I => μ) (L.prod M) := by
    dsimp only [e,L,M]
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : I => μ) (fun i => i ∈ S) using 1
    congr 2
    apply Subsingleton.elim
  have hsame (x : X) : (Prod.mk x ⁻¹' D).Subsingleton := by
    intro y hy y' hy'
    let w : W := ⟨e.symm (x,y),hy⟩
    let w' : W := ⟨e.symm (x,y'),hy'⟩
    have hww := hcoord w w' (fun i hi => by
      have h := congrFun (congrArg Prod.fst (e.apply_symm_apply (x,y))) ⟨i,hi⟩
      have h' := congrFun (congrArg Prod.fst (e.apply_symm_apply (x,y'))) ⟨i,hi⟩
      exact h.trans h'.symm)
    exact congrArg Prod.snd (e.symm.injective (congrArg Subtype.val hww))
  have hbound (x : X) : M (Prod.mk x ⁻¹' D) ≤ a^(Fintype.card I - S.card) := by
    by_cases hn : (Prod.mk x ⁻¹' D).Nonempty
    · obtain ⟨y,hy⟩ := hn
      calc
        _ ≤ M {y} := measure_mono fun w hw => (hsame x hw hy : w = y)
        _ = ∏ i : {i // i ∉ S}, μ {y i} := by
          rw [← Set.univ_pi_singleton y]; exact Measure.pi_pi _ _
        _ ≤ ∏ _i : {i // i ∉ S}, a := Finset.prod_le_prod' fun i _ => atoms (y i)
        _ = _ := by simp
    · simp [Set.not_nonempty_iff_eq_empty.mp hn]
  have he : (Measure.pi fun _ : I => μ) (W : Set (I → ℝ)) = (L.prod M) D := by
    have hpre : e ⁻¹' D = (W : Set (I → ℝ)) := by ext z; simp [D]
    rw [← hpre]
    exact H.measure_preimage hme.nullMeasurableSet
  rw [he,Measure.prod_apply hme]
  apply (lintegral_mono hbound).trans
  simpa using pow_le_pow_right_of_le_one' ha (Nat.sub_le_sub_left hcard (Fintype.card I))

private def dependent (k d : ℕ) : Set (Fin k → Fin d → ℝ) := {x | ¬ LinearIndependent ℝ x}

private theorem dep_meas (k d : ℕ) : MeasurableSet (dependent k d) := by
  exact (isOpen_setOf_linearIndependent (𝕜 := ℝ) (E := Fin d → ℝ) (ι := Fin k)).measurableSet.compl

private def flat (m n : ℕ) :
    (Fin m → Fin n → ℝ) ≃ᵐ (Fin m × Fin n → ℝ) where
  toFun x := fun p => x p.1 p.2
  invFun z := fun i j => z (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun p =>
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  measurable_invFun := measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => measurable_pi_apply (i,j)

private theorem flat_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] (m n : ℕ) :
    MeasurePreserving (flat m n) (RectangularBand.iid μ n m) (Measure.pi fun _ : Fin m × Fin n => μ) := by
  refine ⟨(flat m n).measurable,(Measure.pi_eq ?_).symm⟩
  intro s hs
  rw [Measure.map_apply (flat m n).measurable (MeasurableSet.univ_pi hs)]
  have he : flat m n ⁻¹' univ.pi s =
      univ.pi (fun i : Fin m => univ.pi (fun j : Fin n => s (i,j))) := by
    ext z; simp [flat,mem_pi]
  rw [he]
  simp only [RectangularBand.iid,Measure.pi_pi,Fintype.prod_prod_type]

/-- Transposing a genuinely rectangular board sends its iid law to the iid law
in the reversed dimensions. -/
theorem transpose_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] (i j : ℕ) :
    MeasurePreserving (fun b : RectangularBand.Board i j => fun u v => b v u)
      (RectangularBand.iid μ i j) (RectangularBand.iid μ j i) :=
  (MeasurePreserving.symm (flat i j) (flat_preserving μ i j)).comp
    ((TieRates.iid_restrict μ (Equiv.prodComm (Fin i) (Fin j)).toEmbedding).comp (flat_preserving μ j i))

private theorem rank_lt_rows_iff {k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ) :
    A.rank < k ↔ ¬ LinearIndependent ℝ A.row := by
  rw [A.rank_eq_finrank_span_row]
  have hle : finrank ℝ (Submodule.span ℝ (range A.row)) ≤ k := by
    simpa [Set.finrank] using (finrank_range_le_card (R := ℝ) A.row)
  rw [linearIndependent_iff_card_eq_finrank_span,Fintype.card_fin,Set.finrank]
  omega

theorem rank_defect_measurable (i j : ℕ) :
    MeasurableSet {b : RectangularBand.Board i j | Matrix.rank (b : Matrix (Fin j) (Fin i) ℝ) < min i j} := by
  rcases le_total j i with h|h
  · have he : {b : RectangularBand.Board i j |
        Matrix.rank (b : Matrix (Fin j) (Fin i) ℝ) < min i j} = dependent j i := by
      ext b
      change Matrix.rank (b : Matrix (Fin j) (Fin i) ℝ) < min i j ↔
        ¬ LinearIndependent ℝ (Matrix.row b)
      rw [min_eq_right h,rank_lt_rows_iff]
    rw [he]
    exact dep_meas j i
  · have ht : Measurable (fun b : RectangularBand.Board i j => fun (u : Fin i) (v : Fin j) => b v u) := by
      fun_prop
    have he : {b : RectangularBand.Board i j | Matrix.rank (b : Matrix (Fin j) (Fin i) ℝ) < min i j} =
        (fun b : RectangularBand.Board i j => fun u v => b v u) ⁻¹' dependent i j := by
      ext b
      change Matrix.rank (b : Matrix (Fin j) (Fin i) ℝ) < min i j ↔
        ¬ LinearIndependent ℝ (Matrix.row (Matrix.transpose b))
      rw [min_eq_left h,← rank_lt_rows_iff,Matrix.rank_transpose]
    rw [he]
    exact (dep_meas i j).preimage ht

end GameUniqueness.RectangularDefect

end

section

/- Extracted from GameUniqueness.AtomicBridgeSingular. -/

open MeasureTheory Set Finset Classical Module
open scoped BigOperators ENNReal

namespace GameUniqueness.AtomicBridge

theorem span_event_meas {I J : Type*} [Fintype I] [Fintype J] : MeasurableSet
    {z : (I → J → ℝ) × (J → ℝ) |
      z.2 ∈ Submodule.span ℝ (range z.1)} := by
  let D := (I → J → ℝ) × (J → ℝ)
  let Q := I → ℝ
  let G (k : ℕ) : Set D := {z | ∃ c ∈ Metric.closedBall (0 : Q) (k:ℝ), ∑ i, c i • z.1 i = z.2}
  have hc (k : ℕ) : IsClosed (G k) := by
    let S := Metric.closedBall (0 : Q) (k:ℝ)
    letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let T : Set (D × S) := {w | ∑ i, w.2.val i • w.1.1 i = w.1.2}
    have hT : IsClosed T := by
      change IsClosed {w : (((I → J → ℝ) × (J → ℝ)) × S) |
        ∑ i, w.2.val i • w.1.1 i = w.1.2}
      apply isClosed_eq _ (continuous_snd.comp continuous_fst)
      apply continuous_finset_sum
      intro i _
      exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
        ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
    have eqn : Prod.fst '' T = G k := by
      ext z
      constructor
      · rintro ⟨⟨_,c⟩,h,rfl⟩
        exact ⟨c.val,c.property,h⟩
      · rintro ⟨c,hc,h⟩
        exact ⟨(z,⟨c,hc⟩),h,rfl⟩
    rw [←eqn]
    exact isClosedMap_fst_of_compactSpace T hT
  have eqn : {z : D | z.2 ∈ Submodule.span ℝ (range z.1)} = ⋃ k, G k := by
    ext z
    constructor
    · rintro hz
      obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
      obtain ⟨k,hk⟩ := exists_nat_gt ‖c‖
      exact mem_iUnion.mpr ⟨k,c,by simpa [Metric.mem_closedBall] using hk.le,hc⟩
    · intro hz
      obtain ⟨k,c,_,hc⟩ := mem_iUnion.mp hz
      exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c,hc⟩
  rw [eqn]
  exact MeasurableSet.iUnion fun k => (hc k).measurableSet

end GameUniqueness.AtomicBridge

end

section

/- Extracted from GameUniqueness.ReverseTieRank. -/

namespace GameUniqueness.ReverseTieRank
open MeasureTheory Set Module Real RankGame
open scoped Classical ENNReal BigOperators

noncomputable def rnk {m d : ℕ} (A : Fin m → Fin d → ℝ) : ℕ := Matrix.rank (A : Matrix (Fin m) (Fin d) ℝ)

private theorem rank_cons {m d : ℕ} (A : Fin m → Fin d → ℝ) (r : Fin d → ℝ) :
    rnk (Fin.cons r A) = if r∈Submodule.span ℝ (range A) then rnk A else rnk A+1 := by
  change Matrix.rank (Fin.cons r A : Matrix _ _ ℝ) = _
  simp only [rnk,Matrix.rank_eq_finrank_span_row,Matrix.row,Fin.range_cons]
  split_ifs with h
  · change finrank ℝ (Submodule.span ℝ (range (Fin.cons r A : Fin (m+1) → Fin d → ℝ))) = _
    rw [Fin.range_cons r A,Submodule.span_insert_eq_span h]
  · let W := Submodule.span ℝ (range A)
    have hz : r≠0 := by intro z; exact h (z ▸ W.zero_mem)
    have hd : Disjoint W (Submodule.span ℝ {r}) := Submodule.disjoint_span_singleton_of_notMem h
    change finrank ℝ (Submodule.span ℝ (range (Fin.cons r A : Fin (m+1) → Fin d → ℝ))) = _
    rw [Fin.range_cons r A,Submodule.span_insert,sup_comm]
    have hh := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {r})
    rw [hd.eq_bot,finrank_bot,add_zero,finrank_span_singleton hz] at hh
    exact hh

theorem measurable_rank (m d : ℕ) : Measurable (@rnk m d) := by
  induction m with
  | zero =>
    have hh : @rnk 0 d = fun _ => 0 := by funext A; simp [rnk,Matrix.rank_eq_finrank_span_row]
    rw [hh]; exact measurable_const
  | succ m ih =>
    let tail := fun A : Fin (m+1) → Fin d → ℝ => fun i : Fin m => A i.succ
    have hm : Measurable tail := measurable_pi_iff.mpr fun i => measurable_pi_apply _
    have he := (AtomicBridge.span_event_meas (I := Fin m) (J := Fin d)).preimage (hm.prodMk (measurable_pi_apply 0))
    have eqn (A : Fin (m+1) → Fin d → ℝ) : rnk A =
        (if A 0 ∈ Submodule.span ℝ (range (tail A)) then rnk (tail A) else rnk (tail A)+1) := by
      convert rank_cons (tail A) (A 0) using 2
      exact (Fin.cons_self_tail A).symm
    rw [show @rnk (m+1) d = _ from funext eqn]
    exact Measurable.ite he (ih.comp hm) ((ih.comp hm).add_const 1)

noncomputable def rankMass (μ : Measure ℝ) (m d : ℕ) (S : Set ℕ) : ℝ≥0∞ :=
  RectangularBand.iid μ d m ((@rnk m d) ⁻¹' S)

private theorem grow (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ≥0∞) (ha : a≤1)
    (atoms : ∀ x : ℝ, μ {x}≤a) (m d : ℕ) (S T : Set ℕ)
    (prop : ∀ r∈S, r<d ∧ r+1∈T) :
    (1-a)*rankMass μ m d S ≤ rankMass μ (m+1) d T := by
  let ν := Measure.pi fun _ : Fin d => μ
  let ρ := RectangularBand.iid μ d m
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Fin d → ℝ) 0
  have H : MeasurePreserving e.symm (ν.prod ρ) (RectangularBand.iid μ d (m+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => ν) 0).symm
  let E := (@rnk m d) ⁻¹' S
  let F := (@rnk (m+1) d) ⁻¹' T
  have hmE : MeasurableSet E := measurable_rank _ _ (Set.to_countable _).measurableSet
  have hmF : MeasurableSet F := measurable_rank _ _ (Set.to_countable _).measurableSet
  let B := e.symm ⁻¹' F
  have hmB : MeasurableSet B := e.symm.measurable hmF
  have pt (u : Fin m → Fin d → ℝ) : E.indicator (fun _ => 1-a) u ≤ ν ((fun r => (r,u)) ⁻¹' B) := by
    by_cases hu : u ∈ E
    · rw [indicator_of_mem hu]
      let W := Submodule.span ℝ (range u)
      have inc : (W : Set _)ᶜ ⊆ (fun r => (r,u)) ⁻¹' B := by
        intro r hr
        change rnk (e.symm (r,u)) ∈ T
        have eqn : e.symm (r,u)=Fin.cons r u := by simp [e,MeasurableEquiv.piFinSuccAbove]; rfl
        change r∉Submodule.span ℝ (range u) at hr
        rw [eqn,rank_cons,if_neg hr]
        exact (prop _ hu).2
      apply (le_trans _ (measure_mono inc))
      rw [measure_compl W.closed_of_finiteDimensional.measurableSet (measure_ne_top _ _),measure_univ]
      apply tsub_le_tsub_left
      have bd := RectangularDefect.subspace_mass μ a ha atoms W
      have dim : finrank ℝ W=rnk u := (Matrix.rank_eq_finrank_span_row _).symm
      rw [Fintype.card_fin,dim] at bd
      exact bd.trans (by simpa using pow_le_pow_right_of_le_one' ha (show 1≤d-rnk u by have hd := (prop _ hu).1; omega))
    · rw [indicator_of_notMem hu]; exact zero_le
  change (1-a)*ρ E ≤ (RectangularBand.iid μ d (m+1)) F
  rw [←H.measure_preimage hmF.nullMeasurableSet,Measure.prod_apply_symm hmB]
  exact (lintegral_indicator_const hmE _).symm.trans_le (lintegral_mono pt)

private theorem rankMass_transpose (μ : Measure ℝ) [IsProbabilityMeasure μ] (m d : ℕ) (S : Set ℕ) :
    rankMass μ m d S = rankMass μ d m S := by
  let H := RectangularDefect.transpose_preserving μ d m
  unfold rankMass
  rw [←H.measure_preimage ((measurable_rank _ _) (Set.to_countable S).measurableSet).nullMeasurableSet]
  congr 1
  ext A
  change rnk A∈S ↔ Matrix.rank (Matrix.transpose A)∈S
  rw [Matrix.rank_transpose]; rfl

noncomputable def oddMass (μ : Measure ℝ) (n : ℕ) := rankMass μ n n {r | (n-r)%2=1}

theorem singular_le_odd_neighbors (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ≥0∞) (ha : a≤1)
    (atoms : ∀ x : ℝ, μ {x}≤a) (k : ℕ) :
    (1-a)^2 * iidColumns μ k (TieRates.singular k) ≤ (1-a)^2*oddMass μ k+oddMass μ (k+1) := by
  let E := {r : ℕ | r<k ∧ (k-r)%2=0}
  let T := (·+1) '' E
  let U := {r : ℕ | ((k+1)-r)%2=1}
  have one := grow μ a ha atoms k k E T (fun r hr => ⟨hr.1,⟨r,hr,rfl⟩⟩)
  have two := grow μ a ha atoms k (k+1) T U (by
    rintro _ ⟨r,hr,rfl⟩
    obtain ⟨h1,h2⟩ := hr
    change (k-r)%2=0 at h2
    change r+1<k+1 ∧ ((k+1)-(r+1+1))%2=1
    omega)
  rw [rankMass_transpose μ (k+1) k T] at one
  have evenBd : (1-a)^2*rankMass μ k k E ≤ oddMass μ (k+1) := by
    rw [pow_two,mul_assoc]
    exact (mul_le_mul_right one _).trans two
  let O := {r : ℕ | (k-r)%2=1}
  have sub : TieRates.singular k ⊆ (@rnk k k ⁻¹' O)∪(@rnk k k ⁻¹' E) := by
    intro A hA
    have hli : ¬ LinearIndependent ℝ A := fun h => ((Matrix.isUnit_iff_isUnit_det (A : Matrix _ _ ℝ)).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero hA
    have lt : rnk A<k := by
      rw [linearIndependent_iff_card_eq_finrank_span,Fintype.card_fin] at hli
      have bound := Matrix.rank_le_card_height (A : Matrix _ _ ℝ)
      simp only [Fintype.card_fin] at bound
      change Matrix.rank (A : Matrix _ _ ℝ) < k
      rw [Matrix.rank_eq_finrank_span_row] at bound ⊢
      change k≠finrank ℝ (Submodule.span ℝ (range A)) at hli
      change finrank ℝ (Submodule.span ℝ (range A)) ≤ k at bound
      change finrank ℝ (Submodule.span ℝ (range A)) < k
      omega
    change (k-rnk A)%2=1 ∨ rnk A<k ∧ (k-rnk A)%2=0
    omega
  apply le_trans (mul_le_mul_right ((measure_mono (μ := iidColumns μ k) sub).trans (measure_union_le _ _)) _)
  rw [mul_add]
  exact add_le_add_right evenBd _

/-- Equal-size masks have the true iid square law. Their odd corank contribution
alone bounds the probability of a tie in the original game. -/
theorem equal_masks (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {n : ℕ} (hn : 0<n) (k : ℕ) :
    ((n.choose k : ℝ≥0∞)^2)*(4*oddMass μ k) ≤
    (2:ℝ≥0∞)^n*(2^n*iidColumns μ n {b | boardValue hn b=0}) := by
  classical
  let P := iidColumns μ n
  let M := (Finset.univ : Finset (Fin n)).powersetCard k
  let O := {b : Board k | (k-rnk b)%2=1}
  have mO : MeasurableSet O := (measurable_rank _ _) (Set.to_countable {r : ℕ | (k-r)%2=1}).measurableSet
  let D := fun (I J : M) => {b : Board n | oddDefect b I J}
  have transfer (I J : M) : MeasurableSet (D I J) ∧ P (D I J)=oddMass μ k := by
    have hi := (Finset.mem_powersetCard.mp I.property).2
    have hj := (Finset.mem_powersetCard.mp J.property).2
    let ri : Fin k ≃ (I.val : Type) := (finCongr hi.symm).trans I.val.equivFin.symm
    let cj : Fin k ≃ (J.val : Type) := (finCongr hj.symm).trans J.val.equivFin.symm
    let cut := fun (b : Board n) (j i : Fin k) => b (cj j).val (ri i).val
    have mp : MeasurePreserving cut P (iidColumns μ k) :=
      TieRates.iid_select_square μ (ri.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩)
        (cj.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩)
    have eqn : D I J = cut ⁻¹' O := by
      ext b
      change oddDefect b I J ↔ (k-rnk (cut b))%2=1
      have hr : rnk (cut b)=(selectedMatrix b I J).rank :=
        (Matrix.rank_transpose _).symm.trans (Matrix.rank_submatrix (selectedMatrix b I J) ri cj)
      simp [oddDefect,hi,hj,hr]
    rw [eqn]
    exact ⟨mp.measurable mO,mp.measure_preimage mO.nullMeasurableSet⟩
  let f := fun (b : Board n) (I J : Finset (Fin n)) => if oddDefect b I J then (4:ℝ≥0∞) else 0
  let g := fun (I J : M) => (D I J).indicator (fun _ => (4:ℝ≥0∞))
  have gm (I J : M) : Measurable (g I J) := measurable_const.indicator (transfer I J).1
  have pt (b : Board n) : (∑ I : M, ∑ J : M, g I J b) ≤ (∑ I, ∑ J, f b I J) := by
    change (∑ I : M, ∑ J : M, f b I J)≤_
    have sumM (f' : Finset (Fin n) → ℝ≥0∞) : (∑ i : M, f' i.val) ≤ ∑ i, f' i := by
      have hh := Finset.sum_attach M f'
      rw [Finset.attach_eq_univ] at hh
      rw [hh]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    exact (Finset.sum_le_sum (s := Finset.univ) (fun (I : M) _ => sumM (f b I.val))).trans (sumM fun I => ∑ J, f b I J)
  rw [iid_tie_rank_parity μ sym hn]
  apply le_trans _ (lintegral_mono (μ := P) pt)
  rw [lintegral_finset_sum _ (fun I _ => Finset.measurable_sum _ (fun J _ => gm I J))]
  simp_rw [lintegral_finset_sum _ (fun J _ => gm _ J)]
  have each (I J : M) : (∫⁻ b, g I J b ∂P)=4*oddMass μ k := by
    rw [show (∫⁻ b, g I J b ∂P)=4*P (D I J) from lintegral_indicator_const (transfer I J).1 _,(transfer I J).2]
  simp [each,M,Fintype.card_coe,Finset.card_powersetCard,nsmul_eq_mul,pow_two,mul_assoc]

theorem real_singular_comparison (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nonzero : μ ≠ Measure.dirac 0) :
    ∃ L>0, ∀ k, (iidColumns μ k).real (TieRates.singular k) ≤
      (oddMass μ k).toReal+L*(oddMass μ (k+1)).toReal := by
  obtain ⟨ha,atoms⟩ := RectangularDefect.symmetric_atom_ceiling μ sym nonzero
  let a := max (μ {0}) (1/2)
  have da : 0<(1-a).toReal := ENNReal.toReal_pos (tsub_pos_of_lt ha).ne'
    ((tsub_le_self : 1-a≤1).trans_lt ENNReal.one_lt_top).ne
  let d := (1-a).toReal^2
  have dp : 0<d := by dsimp [d]; positivity
  refine ⟨1/d,by positivity,fun k => ?_⟩
  haveI (i : ℕ) : IsProbabilityMeasure (RectangularBand.iid μ i i) := by infer_instance
  have ofn (i : ℕ) : oddMass μ i≠∞ := measure_ne_top (RectangularBand.iid μ i i) _
  have hf : (1-a)^2≠∞ := ENNReal.pow_ne_top ((tsub_le_self : 1-a≤1).trans_lt ENNReal.one_lt_top).ne
  have h := singular_le_odd_neighbors μ a ha.le atoms k
  have r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hf (ofn k),ofn _⟩) h
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hf (ofn k)) (ofn _)] at r
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow] at r
  change d * (iidColumns μ k).real (TieRates.singular k) ≤ d*(oddMass μ k).toReal+(oddMass μ (k+1)).toReal at r
  apply le_of_mul_le_mul_left (a := d) _ dp
  exact r.trans_eq (by field_simp)

end GameUniqueness.ReverseTieRank

end

section

/- Extracted from GameUniqueness.SharpTieUpper. -/

namespace GameUniqueness.SharpTieUpper
open MeasureTheory Set Real Finset RectangularBand RectangularTie
open scoped Classical ENNReal BigOperators

private theorem full_rows {i j : ℕ} {A : Matrix (Fin i) (Fin j) ℝ}
    (h : LinearIndependent ℝ A.row) : A.rank=i := by
  rw [A.rank_eq_finrank_span_row]
  symm
  simpa only [linearIndependent_iff_card_eq_finrank_span,Fintype.card_fin,Set.finrank] using h

theorem rectangle_le_square (μ : Measure ℝ) [IsProbabilityMeasure μ] (i j : ℕ) :
    iid μ i j {b | Matrix.rank (b : Matrix (Fin j) (Fin i) ℝ) < min i j} ≤
      iidColumns μ (max i j) (TieRates.singular _) := by
  let E := {b : Board i j | Matrix.rank (b : Matrix (Fin j) (Fin i) ℝ) < min i j}
  have hm : MeasurableSet E := RectangularDefect.rank_defect_measurable i j
  rcases le_total j i with h|h
  · rw [max_eq_left h]
    let e := Fin.castLEEmb h
    have p := RectangularCover.iid_select μ (Function.Embedding.refl (Fin i)) e
    rw [← p.measure_preimage hm.nullMeasurableSet]
    apply measure_mono
    intro A hd
    by_contra det
    have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (show Matrix.det A≠0 from det).isUnit
    have rows := (Matrix.linearIndependent_rows_iff_isUnit.mpr unit).comp e e.injective
    have rk := full_rows (A:=fun j i => A (e j) i) rows
    change Matrix.rank (fun (j : Fin j) (i : Fin i) => A (e j) i) < min i j at hd
    rw [rk,min_eq_right h] at hd
    exact (lt_irrefl _ hd)
  · rw [max_eq_right h]
    let e := Fin.castLEEmb h
    have p := RectangularCover.iid_select μ e (Function.Embedding.refl (Fin j))
    rw [← p.measure_preimage hm.nullMeasurableSet]
    apply measure_mono
    intro A hd
    by_contra det
    have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (show Matrix.det A≠0 from det).isUnit
    have cols := (Matrix.linearIndependent_cols_iff_isUnit.mpr unit).comp e e.injective
    let W : Matrix (Fin j) (Fin i) ℝ := fun j i => A j (e i)
    have rk := full_rows (A:=W.transpose) cols
    change W.rank < min i j at hd
    rw [Matrix.rank_transpose] at rk
    rw [rk,min_eq_left h] at hd
    exact (lt_irrefl _ hd)

private theorem mask_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {m n : ℕ}
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    MeasurableSet {b : Board m n | (RankGame.selectedMatrix b I J).rank < min I.card J.card} ∧
    iid μ m n {b | (RankGame.selectedMatrix b I J).rank < min I.card J.card} ≤
      iidColumns μ (max I.card J.card) (TieRates.singular _) := by
  let ri := I.equivFin.symm
  let cj := J.equivFin.symm
  let e := ri.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let f := cj.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let cut := fun (A : Board m n) (j : Fin J.card) (i : Fin I.card) => A (f j) (e i)
  have p : MeasurePreserving cut (iid μ m n) (iid μ I.card J.card) := RectangularCover.iid_select μ e f
  let E := {B : Board I.card J.card | Matrix.rank (B : Matrix (Fin J.card) (Fin I.card) ℝ) < min I.card J.card}
  have eqn : {b : Board m n | (RankGame.selectedMatrix b I J).rank < min I.card J.card} = cut ⁻¹' E := by
    ext b
    have r : Matrix.rank (cut b : Matrix (Fin J.card) (Fin I.card) ℝ)=(RankGame.selectedMatrix b I J).rank :=
      (Matrix.rank_transpose _).symm.trans (Matrix.rank_submatrix (RankGame.selectedMatrix b I J) ri cj)
    change _ < min I.card J.card ↔ Matrix.rank (cut b : Matrix _ _ ℝ) < min I.card J.card
    rw [r]
  rw [eqn]
  have hm := RectangularDefect.rank_defect_measurable I.card J.card
  exact ⟨p.measurable hm,(p.measure_preimage hm.nullMeasurableSet).le.trans (rectangle_le_square μ I.card J.card)⟩

/-- A nonasymptotic upper bound with the rectangular exponents averaging
to the sharp square transform whenever a sharp singularity bound is known. -/
theorem transfer (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {C b : ℝ}
    (hC : 0≤C) (hb : 0≤b) (h1 : b≤1)
    (sing : ∀ k : ℕ, (iidColumns μ k).real (TieRates.singular k) ≤ C*b^k)
    {m n : ℕ} (hm : 0 < m) (hn : 0<n) :
    (iid μ m n).real {A | RectangularBand.boardValue hm hn A=0} ≤
      4*C*((1+sqrt b)/2)^m*((1+sqrt b)/2)^n := by
  classical
  let P := iid μ m n
  let E := fun (I : Finset (Fin m)) (J : Finset (Fin n)) =>
    {A : Board m n | (RankGame.selectedMatrix A I J).rank < min I.card J.card}
  let g := fun I J => (E I J).indicator (fun _ => (4:ℝ≥0∞))
  have meas I J : Measurable (g I J) := measurable_const.indicator (mask_bound μ I J).1
  have top := iid_tie_rank_parity μ sym hm hn
  have raw : (2:ℝ≥0∞)^m*(2^n*P {A | RectangularBand.boardValue hm hn A=0}) ≤
      ∫⁻ A, ∑ I, ∑ J, g I J A ∂P := by
    rw [top]
    apply lintegral_mono
    intro A
    apply sum_le_sum
    intro I _
    apply sum_le_sum
    intro J _
    by_cases h : oddDefect A I J
    · have hE : A∈E I J := by
        have e := h.2
        change (RankGame.selectedMatrix A I J).rank < min I.card J.card
        omega
      simp [h,g,hE]
    · simp [h]
  rw [lintegral_finset_sum _ (fun I _ => Finset.measurable_sum _ (fun J _ => meas I J))] at raw
  simp_rw [lintegral_finset_sum _ (fun J _ => meas _ J)] at raw
  have each I J : (∫⁻ A, g I J A ∂P)=4*P (E I J) := lintegral_indicator_const (mask_bound μ I J).1 4
  simp_rw [each,←Finset.mul_sum] at raw
  have f I J : P (E I J)≠∞ := measure_ne_top _ _
  have finite : (4:ℝ≥0∞)*(∑ I, ∑ J, P (E I J)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.sum_ne_top.mpr (fun I _ => ENNReal.sum_ne_top.mpr (fun J _ => f I J)))
  have q := ENNReal.toReal_mono finite raw
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,
    ENNReal.toReal_sum (fun I _ => ENNReal.sum_ne_top.mpr (fun J _ => f I J)),ENNReal.toReal_sum (fun J _ => f _ J)] at q
  have bound (I : Finset (Fin m)) (J : Finset (Fin n)) : (P (E I J)).toReal ≤ C*(sqrt b)^I.card*(sqrt b)^J.card := by
    have nf (k : ℕ) : iidColumns μ k (TieRates.singular k) ≠ ∞ := by
      letI : IsProbabilityMeasure (iidColumns μ k) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
      exact measure_ne_top _ _
    have r := (ENNReal.toReal_mono (nf _) (mask_bound μ I J).2).trans (sing _)
    have powb : b^(max I.card J.card)=(sqrt b)^(max I.card J.card+max I.card J.card) := by rw [pow_add,←sq,pow_right_comm,sq_sqrt hb]
    apply r.trans
    rw [powb,mul_assoc,←pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sqrt_nonneg b) (sqrt_le_one.mpr h1) (by omega)) hC
  have U := q.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun I _ => sum_le_sum fun J _ => bound I J) (by norm_num))
  simp only [←Finset.mul_sum,TieRates.weighted_subset_sum] at U
  apply le_of_mul_le_mul_left (a:=(2:ℝ)^n) _ (by positivity)
  apply le_of_mul_le_mul_left (a:=(2:ℝ)^m) _ (by positivity)
  apply U.trans_eq
  rw [←Finset.sum_mul,←Finset.mul_sum,TieRates.weighted_subset_sum]
  rw [div_pow,div_pow]
  field_simp

end GameUniqueness.SharpTieUpper

end

section

/- Extracted from GameUniqueness.SharpTieLower. -/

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

end

section

/- Extracted from GameUniqueness.FairTieBase. -/

namespace GameUniqueness.FairTieBase
open MeasureTheory ProbabilityTheory Real Filter SharpTieLower SymmetricEndpoint
open scoped Topology ENNReal

noncomputable def ties (μ : Measure ℝ) (N : ℕ) :=
  if h : 0<N then (iidColumns μ N).real {A | boardValue h A=0} else 0

noncomputable def root (μ : Measure ℝ) (N : ℕ) := (ties μ N)^(1/(N:ℝ))

private theorem nonneg (μ : Measure ℝ) (N : ℕ) : 0≤ties μ N := by
  unfold ties
  split <;> first | exact measureReal_nonneg | exact le_rfl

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
      field_simp [hL.ne'] <;> ring
    rw [cancel] at r'
    apply le_of_mul_le_mul_left (a:=D*((n:ℝ)+1)^2) _ (by positivity)
    have hnr : (1:ℝ)≤n := by exact_mod_cast hn
    have poly : ((n:ℝ)+1)^2 ≤ 4*(n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
    have rr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left poly hD.le) (pow_nonneg hpos.le (n+2+1))
    have mid : D*(4*(n:ℝ)^2)*a^(n+2+1) ≤ (base μ)^2*L^n := by
      calc
        _ = 4*D*(n:ℝ)^2*a^(n+2+1) := by ring
        _ ≤ _ := r'
    rw [eqn]
    exact (rr.trans mid).trans (by rwa [←eqn])
  · exact .of_forall fun n => (le_of_not_gt hpos).trans (Real.rpow_nonneg (nonneg μ n) _)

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
    have same (A : Fin n → Fin n → ℝ) : RectangularBand.boardValue hn hn A = boardValue hn A := by
      obtain ⟨p,q,hp,hq⟩ := RectangularBand.boardValue_spec hn hn A
      obtain ⟨p',q',hp',hq'⟩ := boardValue_spec hn A
      exact saddle_value_unique hp hq hp' hq'
    simp only [same] at le
    have t : ties μ n≤4*C*L b^n := by simpa only [ties,dif_pos hn,RectangularBand.iid,iidColumns] using le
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

end

#print axioms GameUniqueness.FairTieBase.fair_tendsto_of_singularity
