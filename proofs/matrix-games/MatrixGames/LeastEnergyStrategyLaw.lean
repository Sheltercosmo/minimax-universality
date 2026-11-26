import MatrixGames.RectangularConvexHullBands
import MatrixGames.ResidualMatrixNormBounds

/-! Exact deletion of rows for the value and the least-energy column strategy. -/
namespace GameUniqueness.LexicographicBand
open Set MeasureTheory
open scoped BigOperators Classical ENNReal NNReal

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
abbrev Point (E : Type*) := ℝ × E

private def side (f : E →ₗ[ℝ] ℝ) (d : Bool) : Set (Point E) :=
  if d then {z | f z.2 ≤ z.1} else {z | -f z.2 ≤ z.1}

private theorem convex_side (f : E →ₗ[ℝ] ℝ) (d : Bool) : Convex ℝ (side f d) := by
  intro x hx y hy a b ha hb hab
  cases d <;> simp only [side, Bool.false_eq_true, if_false, if_true, mem_setOf_eq] at *
  all_goals simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, map_add, map_smul,
    smul_eq_mul]
  · nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  · exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private def cut (f : E →ₗ[ℝ] ℝ) (mask d : Bool) : Set (Point E) :=
  if mask then (if d then univ else side f true ∩ side f false) else side f d

private theorem convex_cut (f : E →ₗ[ℝ] ℝ) (mask d : Bool) : Convex ℝ (cut f mask d) := by
  cases mask <;> cases d <;> simp [cut,convex_univ,convex_side,(convex_side f true).inter (convex_side f false)]

private theorem split_hits (f : E →ₗ[ℝ] ℝ) {S : Set (Point E)} (hS : Convex ℝ S)
    (ht : ∀ z ∈ S, 0 ≤ z.1) :
    Bands.hit (S ∩ side f true) + Bands.hit (S ∩ side f false) =
    Bands.hit S + Bands.hit (S ∩ (side f true ∩ side f false)) := by
  have hOr : S.Nonempty ↔ (S ∩ side f true).Nonempty ∨ (S ∩ side f false).Nonempty := by
    constructor
    · rintro ⟨x,hx⟩
      by_cases h : f x.2 ≤ x.1
      · exact Or.inl ⟨x,hx,h⟩
      · exact Or.inr ⟨x,hx,show -f x.2 ≤ x.1 by linarith [ht x hx]⟩
    · rintro (⟨x,hx,_⟩ | ⟨x,hx,_⟩) <;> exact ⟨x,hx⟩
  have hAnd : (S ∩ (side f true ∩ side f false)).Nonempty ↔
      (S ∩ side f true).Nonempty ∧ (S ∩ side f false).Nonempty := by
    constructor
    · rintro ⟨x,hx,hL,hU⟩; exact ⟨⟨x,hx,hL⟩,⟨x,hx,hU⟩⟩
    · rintro ⟨⟨x,hx,hL⟩,⟨y,hy,hU⟩⟩
      by_cases hu : -f x.2 ≤ x.1
      · exact ⟨x,hx,hL,hu⟩
      by_cases hl : f y.2 ≤ y.1
      · exact ⟨y,hy,hl,hU⟩
      let F := f.comp (LinearMap.snd ℝ ℝ E)
      have hz : (0:ℝ) ∈ F '' S := (hS.linear_image F).ordConnected.out
        ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ (show (0:ℝ) ∈ Icc (f x.2) (f y.2) from
          ⟨by linarith [ht x hx], by linarith [ht y hy]⟩)
      obtain ⟨z,hz,he⟩ := hz
      change f z.2 = 0 at he
      exact ⟨z,hz,show f z.2 ≤ z.1 by rw [he]; exact ht z hz,
        show -f z.2 ≤ z.1 by rw [he,neg_zero]; exact ht z hz⟩
  simp only [Bands.hit,hOr,hAnd]
  by_cases hL : (S ∩ side f true).Nonempty <;>
    by_cases hU : (S ∩ side f false).Nonempty <;> simp [hL,hU]

private def region {n : ℕ} (f : Fin n → E →ₗ[ℝ] ℝ) (mask : Bool) (s : Fin n → Bool) :
    Set (Point E) := ⋂ i, cut (f i) mask (s i)

private theorem cons_region {n : ℕ} (f : Fin (n+1) → E →ₗ[ℝ] ℝ) (mask d : Bool)
    (s : Fin n → Bool) :
    region f mask (Fin.cons d s) = cut (f 0) mask d ∩ region (fun i => f i.succ) mask s := by
  ext x
  simp [region, Fin.forall_fin_succ]

private theorem sum_split {n : ℕ} (g : (Fin (n+1) → Bool) → ℕ) :
    ∑ s, g s = (∑ s, g (Fin.cons true s)) + ∑ s, g (Fin.cons false s) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp g, Fintype.sum_prod_type]
  exact Fintype.sum_bool _

private theorem count_region {n : ℕ} (f : Fin n → E →ₗ[ℝ] ℝ) (S : Set (Point E))
    (hS : Convex ℝ S) (ht : ∀ z ∈ S, 0 ≤ z.1) :
    (∑ s, Bands.hit (S ∩ region f false s)) = ∑ s, Bands.hit (S ∩ region f true s) := by
  induction n generalizing S with
  | zero => simp [region]
  | succ n ih =>
    rw [sum_split,sum_split (fun s => Bands.hit (S ∩ region f true s))]
    simp_rw [cons_region, ← inter_assoc]
    have hstep (d : Bool) := ih (fun i => f i.succ) (S ∩ cut (f 0) false d)
      (hS.inter (convex_cut ..)) (fun z hz => ht z hz.1)
    rw [hstep true,hstep false,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    let T := region (fun i => f i.succ) true s
    have hs : Convex ℝ T := convex_iInter fun i => convex_cut _ _ _
    have swap (L : Set (Point E)) : (S ∩ L) ∩ T = (S ∩ T) ∩ L := by
      ext; simp only [mem_inter_iff]; tauto
    change Bands.hit ((S ∩ side (f 0) true) ∩ T) + Bands.hit ((S ∩ side (f 0) false) ∩ T) =
      Bands.hit ((S ∩ univ) ∩ T) + Bands.hit ((S ∩ (side (f 0) true ∩ side (f 0) false)) ∩ T)
    rw [inter_univ,swap (side (f 0) true),swap (side (f 0) false),swap (side (f 0) true ∩ side (f 0) false)]
    exact split_hits _ (hS.inter hs) fun z hz => ht z hz.1

open Residual (energy)
open RectangularBand (Board flip bandDistance)
abbrev Q (c : ℕ) := Fin c → ℝ

private def forms {r c : ℕ} (b : Board r c) (i : Fin r) : Q c →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (Matrix.mulVecLin (fun i j => b j i))

def feasible {r c : ℕ} (b : Board r c) (mask : Bool) (s : Fin r → Bool) (u : ℝ) (q : Q c) : Prop :=
  IsStrategy q ∧ 0 ≤ u ∧ ∀ i, if mask then (s i = false → |∑ j, b j i*q j| ≤ u)
    else ∑ j, flip s b j i*q j ≤ u

private theorem feasible_region {r c : ℕ} (b : Board r c) (mask : Bool) (s : Fin r → Bool)
    (z : Point (Q c)) : feasible b mask s z.1 z.2 ↔
    z ∈ (Ici (0:ℝ) ×ˢ stdSimplex ℝ (Fin c)) ∩ region (forms b) mask s := by
  simp only [feasible, mem_inter_iff, mem_prod, mem_Ici, region, mem_iInter]
  constructor
  · rintro ⟨hq,hu,h⟩
    refine ⟨⟨hu,hq⟩,fun i => ?_⟩
    specialize h i
    have hf : forms b i z.2 = ∑ j, b j i*z.2 j := rfl
    cases mask <;> cases hi : s i <;>
      simp [cut,side,RectangularBand.flip,hi,abs_le,hf,neg_mul,Finset.sum_neg_distrib] at h ⊢
    all_goals first | assumption | constructor <;> linarith [h.1,h.2]
  · rintro ⟨⟨hu,hq⟩,h⟩
    refine ⟨hq,hu,fun i => ?_⟩
    specialize h i
    have hf : forms b i z.2 = ∑ j, b j i*z.2 j := rfl
    cases mask <;> cases hi : s i <;>
      simp [cut,side,RectangularBand.flip,hi,abs_le,hf,neg_mul,Finset.sum_neg_distrib] at h ⊢
    all_goals first | assumption | constructor <;> linarith [h.1,h.2]

/-- The ordinary positive part on a signed board, or the retained-band distance. -/
noncomputable def threshold {r c : ℕ} (hr : 0<r) (hc : 0<c) (b : Board r c)
    (mask : Bool) (s : Fin r → Bool) : ℝ :=
  if mask then bandDistance hr hc s b else max (RectangularBand.boardValue hr hc (flip s b)) 0

theorem threshold_sublevel {r c : ℕ} (hr : 0<r) (hc : 0<c) (b : Board r c)
    (mask : Bool) (s : Fin r → Bool) (u : ℝ) :
    threshold hr hc b mask s ≤ u ↔ ∃ q, feasible b mask s u q := by
  cases mask with
  | false =>
    obtain ⟨p,q,hp,hq⟩ := RectangularBand.boardValue_spec hr hc (flip s b)
    rw [threshold,if_neg (by decide),max_le_iff]
    constructor
    · rintro ⟨hv,hu⟩; exact ⟨q,hq.1,hu,fun i => (hq.2 i).trans hv⟩
    · rintro ⟨w,hw,hu,h⟩; exact ⟨weak_duality hp ⟨hw,h⟩,hu⟩
  | true =>
    change bandDistance hr hc s b ≤ u ↔ _
    by_cases hu : 0≤u
    · have he := Set.ext_iff.mp (RectangularBand.bandDistance_sublevel hr hc s hu) b
      change (bandDistance hr hc s b ≤ u) ↔ ∃ q, IsStrategy q ∧ _ at he
      rw [he]
      exact exists_congr fun _ => and_congr_right fun _ => ⟨fun h => ⟨hu,h⟩,fun h => h.2⟩
    · exact iff_of_false (fun h => hu ((RectangularBand.bandDistance_nonneg ..).trans h))
        fun ⟨_,h⟩ => hu h.2.1

private theorem feasible_compact {r c : ℕ} (b : Board r c) (mask : Bool) (s : Fin r → Bool)
    (u : ℝ) : IsCompact {q | feasible b mask s u q} := by
  let S : Set (Q c) := {q | 0 ≤ u ∧ ∀ i, if mask then
      (s i = false → |∑ j, b j i*q j| ≤ u) else ∑ j, flip s b j i*q j ≤ u}
  change IsCompact (stdSimplex ℝ (Fin c) ∩ S)
  apply (isCompact_stdSimplex _).inter_right
  have h (i : Fin r) : IsClosed {q : Q c | if mask then
      (s i = false → |∑ j, b j i*q j| ≤ u) else ∑ j, flip s b j i*q j ≤ u} := by
    cases mask <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact isClosed_le (by fun_prop) continuous_const
    · by_cases hi : s i = false
      · simp only [hi, true_implies]; exact isClosed_le (by fun_prop) continuous_const
      · simp [hi]
  change IsClosed ({q : Q c | 0≤u} ∩ {q | ∀ i, _})
  have he : {q : Q c | ∀ i, if mask then (s i = false → |∑ j, b j i*q j| ≤ u)
      else ∑ j, flip s b j i*q j ≤ u} = ⋂ i : Fin r, {q | if mask then (s i = false → |∑ j, b j i*q j| ≤ u) else ∑ j, flip s b j i*q j ≤ u} := by
    ext; simp
  rw [he]
  exact (isClosed_le continuous_const continuous_const).inter (isClosed_iInter h)

private theorem exists_least {r c : ℕ} (hr : 0<r) (hc : 0<c) (b : Board r c)
    (mask : Bool) (s : Fin r → Bool) :
    ∃ q, feasible b mask s (threshold hr hc b mask s) q ∧
      ∀ p, feasible b mask s (threshold hr hc b mask s) p → energy q ≤ energy p := by
  let u := threshold hr hc b mask s
  have hn : {q | feasible b mask s u q}.Nonempty := (threshold_sublevel hr hc b mask s _).mp le_rfl
  have hcont : Continuous (energy (J:=Fin c)) := by unfold energy; fun_prop
  obtain ⟨q,hq,hm⟩ := (feasible_compact b mask s u).exists_isMinOn hn hcont.continuousOn
  exact ⟨q,hq,fun p hp => hm hp⟩

noncomputable def leastStrategy {r c : ℕ} (hr : 0<r) (hc : 0<c) (b : Board r c)
    (mask : Bool) (s : Fin r → Bool) : Q c := (exists_least hr hc b mask s).choose

theorem leastStrategy_spec {r c : ℕ} (hr : 0<r) (hc : 0<c) (b : Board r c)
    (mask : Bool) (s : Fin r → Bool) :
    feasible b mask s (threshold hr hc b mask s) (leastStrategy hr hc b mask s) ∧
      ∀ p, feasible b mask s (threshold hr hc b mask s) p →
        energy (leastStrategy hr hc b mask s) ≤ energy p :=
  (exists_least hr hc b mask s).choose_spec

private theorem energy_mix {c : ℕ} (p q : Q c) (a b : ℝ) (hab : a+b=1) :
    energy (a • p+b • q) = a*energy p+b*energy q-a*b*energy (p-q) := by
  simp only [energy,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,
    Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  linear_combination (a*p j^2+b*q j^2)*(hab)

private theorem energy_pos_sub {c : ℕ} {p q : Q c} (h : p≠q) : 0<energy (p-q) := by
  obtain ⟨j,hj⟩ : ∃ j, p j≠q j := by simpa [funext_iff] using h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hj)⟩

private def test {c : ℕ} (u : ℝ) (w : Q c) (closed : Bool) : Set (Point (Q c)) :=
  {z | z.1<u ∨ (z.1≤u ∧ (energy z.2<energy w ∨ (closed=true ∧ z.2=w)))}

private theorem convex_test {c : ℕ} (u : ℝ) (w : Q c) (d : Bool) : Convex ℝ (test u w d) := by
  apply convex_iff_forall_pos.mpr
  intro x hx y hy a b ha hb hab
  have hx' : x.1 ≤ u := hx.elim (fun h => h.le) And.left
  have hy' : y.1 ≤ u := hy.elim (fun h => h.le) And.left
  change _ < u ∨ _ ≤ u ∧ _
  simp only [Prod.fst_add,Prod.smul_fst,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
  have blend (v : ℝ) : a*v+b*v=v := by rw [←add_mul,hab,one_mul]
  have hle : a*x.1+b*y.1 ≤ u := by
    linarith [blend u,mul_le_mul_of_nonneg_left hx' ha.le,mul_le_mul_of_nonneg_left hy' hb.le]
  by_cases hlt : a*x.1+b*y.1<u
  · exact Or.inl hlt
  have hxe : x.1=u := by
    by_contra h
    have h' := mul_lt_mul_of_pos_left (lt_of_le_of_ne hx' h) ha
    linarith [blend u,mul_le_mul_of_nonneg_left hy' hb.le]
  have hye : y.1=u := by
    by_contra h
    have h' := mul_lt_mul_of_pos_left (lt_of_le_of_ne hy' h) hb
    linarith [blend u,mul_le_mul_of_nonneg_left hx' ha.le]
  have ex := (hx.resolve_left (by simp [hxe])).2
  have ey := (hy.resolve_left (by simp [hye])).2
  refine Or.inr ⟨hle,?_⟩
  by_cases he : x.2=y.2
  · simpa [he,←add_smul,hab] using ey
  · have ex' : energy x.2≤energy w := ex.elim (fun h => h.le) (fun h => by rw [h.2])
    have ey' : energy y.2≤energy w := ey.elim (fun h => h.le) (fun h => by rw [h.2])
    left
    rw [energy_mix _ _ _ _ hab]
    linarith [blend (energy w),mul_le_mul_of_nonneg_left ex' ha.le,mul_le_mul_of_nonneg_left ey' hb.le,
      mul_pos (mul_pos ha hb) (energy_pos_sub he)]

private theorem convex_feasible {r c : ℕ} (b : Board r c) (mask : Bool) (s : Fin r → Bool) :
    Convex ℝ {z : Point (Q c) | feasible b mask s z.1 z.2} := by
  have he := Set.ext (fun z => feasible_region b mask s z)
  rw [show {z : Point (Q c) | feasible b mask s z.1 z.2} = _ from he]
  exact ((convex_Ici (0:ℝ)).prod (convex_stdSimplex ..)).inter (convex_iInter fun i => convex_cut _ _ _)

/-- Equality in the secondary minimum forces equality of the entire strategy. -/
theorem leastStrategy_unique {r c : ℕ} (hr : 0<r) (hc : 0<c) (b : Board r c)
    (mask : Bool) (s : Fin r → Bool) {p : Q c}
    (hp : feasible b mask s (threshold hr hc b mask s) p)
    (he : energy p ≤ energy (leastStrategy hr hc b mask s)) : p=leastStrategy hr hc b mask s := by
  let u := threshold hr hc b mask s
  let q := leastStrategy hr hc b mask s
  obtain ⟨hq,hm⟩ := leastStrategy_spec hr hc b mask s
  by_contra hn
  have hconv := convex_feasible b mask s
  have hmid := hconv (x:=(u,p)) hp (y:=(u,q)) hq
    (a:=(1/2:ℝ)) (b:=(1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  change feasible b mask s ((1/2:ℝ)*u+(1/2:ℝ)*u) ((1/2:ℝ) • p + (1/2:ℝ) • q) at hmid
  rw [show (1/2:ℝ)*u+(1/2:ℝ)*u=u by ring] at hmid
  have hbound := hm _ hmid
  change energy q ≤ _ at hbound
  rw [energy_mix _ _ _ _ (by norm_num)] at hbound
  change energy p ≤ energy q at he
  nlinarith [energy_pos_sub (show p≠q from hn)]

noncomputable def solution {r c : ℕ} (hr : 0<r) (hc : 0<c) (b : Board r c)
    (mask : Bool) (s : Fin r → Bool) : Point (Q c) :=
  (threshold hr hc b mask s,leastStrategy hr hc b mask s)

private theorem hit_test {r c : ℕ} (hr : 0<r) (hc : 0<c) (b : Board r c)
    (mask : Bool) (s : Fin r → Bool) (u : ℝ) (w : Q c) (d : Bool) :
    (∃ z : Point (Q c), feasible b mask s z.1 z.2 ∧ z ∈ test u w d) ↔
      solution hr hc b mask s ∈ test u w d := by
  let v := threshold hr hc b mask s
  let q := leastStrategy hr hc b mask s
  obtain ⟨hq,hm⟩ := leastStrategy_spec hr hc b mask s
  constructor
  · rintro ⟨⟨t,p⟩,hp,ht⟩
    have hv : v≤t := (threshold_sublevel hr hc b mask s t).mpr ⟨p,hp⟩
    change v<u ∨ v≤u ∧ (energy q<energy w ∨ d=true ∧ q=w)
    rcases ht with hlt | ⟨htu,he⟩
    · exact Or.inl (hv.trans_lt hlt)
    · by_cases hlt : v<u
      · exact Or.inl hlt
      have htv : t=v := le_antisymm (htu.trans (le_of_not_gt hlt)) hv
      subst t
      refine Or.inr ⟨htu,?_⟩
      rcases he with h | ⟨hd,rfl⟩
      · exact Or.inl ((hm _ hp).trans_lt h)
      · rcases (hm _ hp).lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hd,(leastStrategy_unique hr hc b mask s hp h.ge).symm⟩
  · intro h
    exact ⟨_,hq,h⟩

/-- Exact equality of lexicographic sublevel counts. The closed version adds only
the specified strategy at the boundary pair; the open version omits that point. -/
theorem count_sublevel {r c : ℕ} (hr : 0<r) (hc : 0<c) (b : Board r c)
    (u : ℝ) (w : Q c) (d : Bool) :
    (∑ s, if solution hr hc b false s ∈ test u w d then 1 else 0 : ℕ) =
      ∑ s, if solution hr hc b true s ∈ test u w d then 1 else 0 := by
  let D := Ici (0:ℝ) ×ˢ stdSimplex ℝ (Fin c)
  let S := D ∩ test u w d
  have hconv : Convex ℝ S := ((convex_Ici _).prod (convex_stdSimplex ..)).inter (convex_test ..)
  have h (mask : Bool) (s : Fin r → Bool) :
      (S ∩ region (forms b) mask s).Nonempty ↔ solution hr hc b mask s ∈ test u w d := by
    rw [←hit_test]
    constructor
    · rintro ⟨z,⟨hz,ht⟩,hf⟩
      exact ⟨z,(feasible_region ..).2 ⟨hz,hf⟩,ht⟩
    · rintro ⟨z,hz,ht⟩
      obtain ⟨hD,hR⟩ := (feasible_region ..).1 hz
      exact ⟨z,⟨hD,ht⟩,hR⟩
  simpa only [Bands.hit,h] using count_region (forms b) S hconv (fun z hz => hz.1.1)

/-- On each individual rectangular board, the two mask families assign the same
multiplicity to every pair of a threshold and a least Euclidean norm strategy. -/
theorem count_atom {r c : ℕ} (hr : 0<r) (hc : 0<c) (b : Board r c) (z : Point (Q c)) :
    (∑ s, if solution hr hc b false s = z then 1 else 0 : ℕ) =
      ∑ s, if solution hr hc b true s = z then 1 else 0 := by
  have part (x : Point (Q c)) :
      (if x ∈ test z.1 z.2 true then 1 else 0 : ℕ) =
      (if x ∈ test z.1 z.2 false then 1 else 0) + (if x=z then 1 else 0) := by
    by_cases he : x=z
    · subst x; simp [test]
    · have hmem : x ∈ test z.1 z.2 true ↔ x ∈ test z.1 z.2 false := by
        simp only [test,mem_setOf_eq,Bool.false_eq_true,true_and,false_and,or_false]
        constructor
        · rintro (h | ⟨h,h' | eq⟩)
          · exact Or.inl h
          · exact Or.inr ⟨h,h'⟩
          · left; exact h.lt_of_ne (fun h₁ => he (Prod.ext h₁ eq))
        · tauto
      simp [he,hmem]
  have h := count_sublevel hr hc b z.1 z.2 true
  simp_rw [part,Finset.sum_add_distrib] at h
  rw [count_sublevel hr hc b z.1 z.2 false] at h
  omega

theorem solution_multiset {r c : ℕ} (hr : 0<r) (hc : 0<c) (b : Board r c) :
    Finset.univ.val.map (solution hr hc b false) = Finset.univ.val.map (solution hr hc b true) := by
  ext z
  simpa only [Multiset.count_map,← Finset.filter_val,← Finset.card_def,Finset.card_filter,
    eq_comm (a:=z)] using count_atom hr hc b z

private theorem continuous_flip {r c : ℕ} (s : Fin r → Bool) : Continuous (flip (c:=c) s) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  cases h : s i <;> simp only [RectangularBand.flip,h,Bool.false_eq_true,if_false,if_true] <;> fun_prop

theorem measurable_threshold {r c : ℕ} (hr : 0<r) (hc : 0<c) (mask : Bool) (s : Fin r → Bool) :
    Measurable (fun b => threshold hr hc b mask s) := by
  cases mask
  · exact ((RectangularBand.measurable_boardValue hr hc).comp (continuous_flip s).measurable).max measurable_const
  · exact RectangularBand.measurable_bandDistance hr hc s

private def witness {r c : ℕ} (mask : Bool) (s : Fin r → Bool) (D : Set (Q c)) :
    Set ((Board r c × ℝ) × ℝ) :=
  {z | ∃ q ∈ D, feasible z.1.1 mask s z.1.2 q ∧ energy q ≤ z.2}

private theorem closed_witness {r c : ℕ} (mask : Bool) (s : Fin r → Bool) {D : Set (Q c)}
    (hD : IsClosed D) : IsClosed (witness mask s D) := by
  let W := ↥(stdSimplex ℝ (Fin c))
  let X := (Board r c × ℝ) × ℝ
  let q : X × W → Q c := fun z => z.2.val
  let b : X × W → Board r c := fun z => z.1.1.1
  let u : X × W → ℝ := fun z => z.1.1.2
  let e : X × W → ℝ := fun z => z.1.2
  have hq : Continuous q := continuous_subtype_val.comp continuous_snd
  have hb : Continuous b := continuous_fst.comp (continuous_fst.comp continuous_fst)
  have hu : Continuous u := continuous_snd.comp (continuous_fst.comp continuous_fst)
  have he : Continuous e := continuous_snd.comp continuous_fst
  let A (i : Fin r) := {z : X × W | if mask then (s i=false → |∑ j, b z j i*q z j| ≤ u z)
      else ∑ j, flip s (b z) j i*q z j ≤ u z}
  have ha (i) : IsClosed (A i) := by
    dsimp only [A]
    cases mask <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact isClosed_le (continuous_finset_sum _ fun j _ =>
        ((continuous_apply i).comp ((continuous_apply j).comp ((continuous_flip s).comp hb))).mul
          ((continuous_apply j).comp hq)) hu
    · by_cases h : s i=false
      · simp only [h,true_implies]
        exact isClosed_le ((continuous_finset_sum _ fun j _ =>
          ((continuous_apply i).comp ((continuous_apply j).comp hb)).mul
            ((continuous_apply j).comp hq)).abs) hu
      · simp [h]
  let G := (q ⁻¹' D) ∩ {z | 0≤u z} ∩ {z | energy (q z) ≤ e z} ∩ ⋂ i, A i
  have hen : Continuous (energy (J:=Fin c)) := by unfold energy; fun_prop
  have hg : IsClosed G := (((hD.preimage hq).inter (isClosed_le continuous_const hu)).inter
    (isClosed_le (hen.comp hq) he)).inter (isClosed_iInter ha)
  have hge : Prod.fst '' G = witness mask s D := by
    ext x
    constructor
    · rintro ⟨⟨_,p⟩,⟨⟨⟨hd,hu'⟩,he'⟩,ha'⟩,rfl⟩
      exact ⟨p.val,hd,⟨p.property,hu',fun i => (mem_iInter.mp ha' i : _ ∈ A i)⟩,he'⟩
    · rintro ⟨p,hd,⟨hp,hu',ha'⟩,he'⟩
      exact ⟨(x,⟨p,hp⟩),⟨⟨⟨hd,hu'⟩,he'⟩,mem_iInter.mpr ha'⟩,rfl⟩
  rw [←hge]
  exact isClosedMap_fst_of_compactSpace G hg

theorem measurable_solution {r c : ℕ} (hr : 0<r) (hc : 0<c) (mask : Bool) (s : Fin r → Bool) :
    Measurable (fun b => solution hr hc b mask s) := by
  let U := fun b => threshold hr hc b mask s
  let Q₀ := fun b => leastStrategy hr hc b mask s
  have hU : Measurable U := measurable_threshold hr hc mask s
  have hE : Measurable (fun b => energy (Q₀ b)) := by
    apply measurable_of_Iic
    intro a
    have he : (fun b => energy (Q₀ b)) ⁻¹' Iic a =
        (fun b => ((b,U b),a)) ⁻¹' witness mask s univ := by
      ext b
      obtain ⟨hp,hm⟩ := leastStrategy_spec hr hc b mask s
      exact ⟨fun h => ⟨_,mem_univ _,hp,h⟩,fun ⟨p,_,hp',h⟩ => (hm p hp').trans h⟩
    rw [he]
    exact ((measurable_id.prodMk hU).prodMk measurable_const) (closed_witness mask s isClosed_univ).measurableSet
  apply hU.prodMk
  apply measurable_of_isClosed
  intro D hD
  have he : Q₀ ⁻¹' D = (fun b => ((b,U b),energy (Q₀ b))) ⁻¹' witness mask s D := by
    ext b
    obtain ⟨hp,hm⟩ := leastStrategy_spec hr hc b mask s
    constructor
    · intro h; exact ⟨_,h,hp,le_rfl⟩
    · rintro ⟨p,hd,hp',he⟩
      change leastStrategy hr hc b mask s ∈ D
      rw [←leastStrategy_unique hr hc b mask s hp' he]
      exact hd
  change MeasurableSet (Q₀ ⁻¹' D)
  rw [he]
  exact ((measurable_id.prodMk hU).prodMk hE) (closed_witness mask s hD).measurableSet

private theorem flip_plain {r c : ℕ} (b : Board r c) : flip (fun _ => true) b = b := rfl

private theorem signed_flip {r c : ℕ} (hr : 0<r) (hc : 0<c) (b : Board r c) (s : Fin r → Bool) :
    solution hr hc b false s = solution hr hc (flip s b) false (fun _ => true) := by
  have hu : threshold hr hc b false s = threshold hr hc (flip s b) false (fun _ => true) := by
    simp only [threshold,Bool.false_eq_true,if_false,flip_plain]
  have hf (p : Q c) : feasible b false s (threshold hr hc b false s) p ↔
      feasible (flip s b) false (fun _ => true) (threshold hr hc (flip s b) false (fun _ => true)) p := by
    rw [hu]
    simp only [feasible,Bool.false_eq_true,if_false,flip_plain]
  obtain ⟨hp,hm⟩ := leastStrategy_spec hr hc b false s
  obtain ⟨hq,hn⟩ := leastStrategy_spec hr hc (flip s b) false (fun _ => true)
  have hq' := (hf _).mpr hq
  have hp' := (hf _).mp hp
  have he := hm _ hq'
  have eqp := leastStrategy_unique hr hc (flip s b) false (fun _ => true) hp' he
  change (_,_) = (_,_)
  exact Prod.ext hu eqp

/-- Any row-flip invariant rectangular law, including dependent rows, has this
exact equality of Borel joint laws. The right side is the sum over independent
fair retention masks, with the normalization displayed on the left. -/
theorem joint_law_of_invariance {r c : ℕ} (hr : 0<r) (hc : 0<c) (ν : Measure (Board r c))
    (hinv : ∀ s : Fin r → Bool, MeasurePreserving (flip s) ν ν) :
    (2 : ℝ≥0)^r • ν.map (fun b => solution hr hc b false (fun _ => true)) =
      ∑ s : Fin r → Bool, ν.map (fun b => solution hr hc b true s) := by
  classical
  apply Measure.ext
  intro D hD
  let F (d : Bool) (s : Fin r → Bool) := (fun b => solution hr hc b d s) ⁻¹' D
  have hm (d s) : MeasurableSet (F d s) := (measurable_solution hr hc d s) hD
  have hcount (b : Board r c) :
      (∑ s, (F false s).indicator (fun _ => (1:ℝ≥0∞)) b) =
        ∑ s, (F true s).indicator (fun _ => (1:ℝ≥0∞)) b := by
    have h := congrArg (fun m : Multiset (Point (Q c)) =>
      (m.map (fun x => if x ∈ D then (1:ℝ≥0∞) else 0)).sum) (solution_multiset hr hc b)
    simpa only [Finset.sum,Multiset.map_map,Function.comp_apply,F,Set.indicator_apply,Set.mem_preimage] using h
  have avg (d : Bool) :
       (∫⁻ b, ∑ s, (F d s).indicator (fun _ => (1:ℝ≥0∞)) b ∂ν) = ∑ s, ν (F d s) := by
    rw [lintegral_finset_sum _ (fun i _ => measurable_const.indicator (hm d i))]
    exact Finset.sum_congr rfl fun i _ => lintegral_indicator_one (hm d i)
  have h := (avg false).symm.trans ((lintegral_congr hcount).trans (avg true))
  have hl (s) : ν (F false s) = ν (F false (fun _ => true)) := by
    have he : F false s = flip s ⁻¹' F false (fun _ => true) := by
      ext b
      change (solution hr hc b false s ∈ D) ↔ (solution hr hc (flip s b) false (fun _ => true) ∈ D)
      rw [signed_flip hr hc b s]
    rw [he]
    exact (hinv s).measure_preimage (hm false (fun _ => true)).nullMeasurableSet
  rw [Measure.smul_apply,Measure.map_apply (measurable_solution hr hc false (fun _ => true)) hD,Measure.finset_sum_apply]
  simp_rw [Measure.map_apply (measurable_solution hr hc true _) hD]
  simpa only [hl,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,ENNReal.smul_def,ENNReal.coe_pow,ENNReal.coe_ofNat,
    smul_eq_mul,F] using h

theorem iid_joint_law (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) {r c : ℕ} (hr : 0<r) (hc : 0<c) :
    (2 : ℝ≥0)^r • (RectangularBand.iid μ r c).map (fun b => solution hr hc b false (fun _ => true)) =
      ∑ s : Fin r → Bool, (RectangularBand.iid μ r c).map (fun b => solution hr hc b true s) := by
  apply joint_law_of_invariance
  intro s
  let u := fun (i : Fin r) (x : ℝ) => if s i then x else -x
  have h (i : Fin r) : MeasurePreserving (u i) μ μ := by
    cases e : s i <;> first | simpa [u,e] using sym | simpa [u,e] using MeasurePreserving.id μ
  exact BandLaw.preserve_coordinates (Measure.pi fun _ : Fin r => μ)
    (fun _ : Fin c => fun x i => u i (x i)) (fun _ => BandLaw.preserve_coordinates μ u h)

/-- For a nonnegative original value, minimizing the truncated loss selects
the unique least-energy strategy on the actual column-optimal face. -/
theorem actual_column_strategy {r c : ℕ} (hr : 0<r) (hc : 0<c) (b : Board r c)
    (hv : 0 ≤ RectangularBand.boardValue hr hc b) :
    let v := RectangularBand.boardValue hr hc b
    let q := leastStrategy hr hc b false (fun _ => true)
    ColOptimalAt (fun i j => b j i) v q ∧
      (∀ p, ColOptimalAt (fun i j => b j i) v p → energy q ≤ energy p) ∧
      (∀ p, ColOptimalAt (fun i j => b j i) v p → energy p ≤ energy q → p=q) := by
  dsimp only
  have ht : threshold hr hc b false (fun _ => true) = RectangularBand.boardValue hr hc b :=
    max_eq_left hv
  have hf (p : Q c) : feasible b false (fun _ => true) (threshold hr hc b false (fun _ => true)) p ↔
      ColOptimalAt (fun i j => b j i) (RectangularBand.boardValue hr hc b) p := by
    rw [ht]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hv,h.2⟩⟩
  obtain ⟨hp,hm⟩ := leastStrategy_spec hr hc b false (fun _ => true)
  exact ⟨(hf _).mp hp,fun p h => hm p ((hf p).mpr h),
    fun p h he => leastStrategy_unique hr hc b false _ ((hf p).mpr h) he⟩

end GameUniqueness.LexicographicBand
