import MatrixGames.TriangularDistributionIncrements
import MatrixGames.TriangularDirectionExclusion

/-! Typical-board Gaussian tails for the unscaled entry units, uniformly along
a triangular array. Only the winning optimal strategy is needed to control
the value up to the moderate cutoff. -/
namespace GameUniqueness.TriangularTail
open MeasureTheory ProbabilityTheory Real Filter Set ActualDeletion ActualSupport Selector
  ScoreInversion ValueFromShape FeasibleShape
open scoped Topology

structure Bounds (ν : ℕ → Measure ℝ) where
  exceptional (k : ℕ) : Set (Fin (k+1) → Fin (k+1) → ℝ)
  measurable : ∀ k, MeasurableSet (exceptional k)
  C : ℝ
  c : ℝ
  K : ℝ
  a : ℝ
  c_pos : 0 < c
  K_nonneg : 0 ≤ K
  a_pos : 0 < a
  rare : ∀ᶠ k in atTop, (iidColumns (ν k) (k+1)).real (exceptional k) ≤ C*exp (-c*(k+1))
  tail : ∀ᶠ k : ℕ in atTop, ∀ t > 0, (iidColumns (ν k) (k+1)).real
    ((exceptional k)ᶜ ∩ {b | t < |((k+1:ℕ):ℝ)*boardValue (Nat.succ_pos k) b|}) ≤ K*exp (-a*t^2)

private def flat {n : ℕ} (b : Fin n → Fin n → ℝ) : Flat n n := fun ij => b ij.2 ij.1

private theorem pres (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving flat (iidColumns μ n) (law μ n n) :=
  (iidColumns_flatten μ n).comp (iidColumns_transpose μ n)

private theorem value {n : ℕ} (hn : 0<n) (b : Fin n → Fin n → ℝ) :
    scaledValue (flat b)=(n:ℝ)*boardValue hn b := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨p,q,hp,hq⟩ := boardValue_spec hn b
  exact congrArg (fun x : ℝ => (n:ℝ)*x)
    (saddle_value_unique (optimal (readBoard (flat b))).1 (optimal _).2 hp hq)

private theorem threshold_lower {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (k η b : ℝ) (hk : 0<k) (hη : 0<η) (hb : 0<b)
    (gain : ∀ w : Fin (n+1) → ℝ, Close w η → ∀ x : ℝ, 0≤x → x≤sqrt (n+1:ℕ) →
      k ≤ centeredPass μ w (x+1)-centeredPass μ w x)
    (z : Flat (n+1) (n+1)) (col : z ∉ bad n η b) (row : reflected z ∉ bad n η b)
    (t : ℝ) (ht : 2≤t) (cap : t≤sqrt (n+1:ℕ)) (hv : t < |scaledValue z|) :
    (k/4)*t ≤ |diffScore μ z| := by
  let N := n+1
  have hn := Nat.succ_pos n
  have dim : (0:ℝ) < N := by exact_mod_cast hn
  have ht' : 0<t := by linarith
  have up (w : Fin N → ℝ) : 0≤centeredPass μ w t :=
    (ModerateShape.centered_signs μ sym hn w t ht').1.trans (pass_mono μ w ht'.le)
  have down (w : Fin N → ℝ) (h : Close w η) : centeredPass μ w (-t) ≤ -(k/4*t) := by
    have H := ModerateShape.positive_steps μ w hk (t := t/2) (by linarith)
      (ModerateShape.centered_signs μ sym hn w t ht').1
      (fun _ hx hx' => gain w h _ hx (hx'.trans (by linarith)))
    linarith only [H,pass_reflect μ sym hn w ht']
  have opt := optimal (readBoard z)
  rw [diff_eq_threshold μ hn]
  rcases lt_abs.mp hv with high | low
  · have pos : 0 < v (readBoard z) := (mul_pos_iff_of_pos_left dim).mp (ht'.trans high)
    have close := recover hη row (reflected_row opt.1) ((neg_nonpos.mpr pos.le).trans
      (mul_nonneg hb.le (sqrt_nonneg _)))
    have mono := threshold_mono μ z high.le
    rw [threshold_eq μ sym] at mono
    exact (show k/4*t ≤ threshold μ z (scaledValue z) by
      linarith only [mono,down _ close,up (q (readBoard z))]).trans (le_abs_self _)
  · have neg : v (readBoard z) < 0 := by
      by_contra! hv₀
      have hz : 0 ≤ scaledValue z := mul_nonneg dim.le hv₀
      linarith
    have close := recover hη col opt.2 (neg.le.trans (mul_nonneg hb.le (sqrt_nonneg _)))
    have mono := threshold_mono μ z (show scaledValue z ≤ -t by linarith)
    rw [threshold_eq μ sym z (-t),neg_neg] at mono
    exact (show k/4*t ≤ -threshold μ z (scaledValue z) by
      linarith only [mono,down _ close,up (p (readBoard z))]).trans (neg_le_abs _)

theorem bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] (ν : ℕ → Measure ℝ)
    [∀ n, IsProbabilityMeasure (ν n)] [∀ n, NoAtoms (ν n)] (σ : ℝ) (h : TriangularTransfer.Model μ ν σ) :
    Nonempty (Bounds ν) := by
  classical
  letI : ∀ n, IsProbabilityMeasure (h.coupling n) := h.probability
  obtain ⟨k,hk,η,hη,good⟩ := TriangularIncrement.uniform_increment μ ν σ h
  obtain ⟨b,hb,c,hc,rare⟩ := TriangularGeometry.exponential μ h.symmetric h.second σ h.positive h.variance
    ν h.symmetricRows h.coupling h.fst h.snd h.difference h.cost η hη
  let a := (k/8)^2/64
  let K := 4*exp (1/4) + exp (4*a)
  have ha : 0<a := by dsimp [a]; positivity
  let P (n : ℕ) := law (ν n) (n+1) (n+1)
  letI (n : ℕ) : IsProbabilityMeasure (P n) := by dsimp [P,law]; infer_instance
  let S (n : ℕ) := bad n η b
  let T (n : ℕ) (t : ℝ) := {z : Flat (n+1) (n+1) | k/8*t < |diffScore (ν n) z|}
  let D (n : ℕ) := (S n ∪ reflected ⁻¹' S n) ∪ T n (sqrt (n+1:ℕ))
  let E (n : ℕ) := toMeasurable (P n) (D n)
  have meas n : MeasurableSet (E n) := measurableSet_toMeasurable _ _
  have score (n : ℕ) (t : ℝ) (ht : 0<t) :
      (P n).real (T n t) ≤ (4*exp (1/4))*exp (-a*t^2) := by
    apply (ScoreTails.diffuse_diff_tail (ν n) (h.symmetricRows n) (n+1) (Nat.succ_pos n) (k/8*t) (by positivity)).trans_eq
    rw [mul_assoc,←exp_add]
    congr 2; dsimp [a]; ring
  refine ⟨⟨fun n => flat ⁻¹' E n,fun n => (meas n).preimage (pres (ν n) _).measurable,
    2+4*exp (1/4),min c a,K,a,lt_min hc ha,by dsimp [K]; positivity,ha,?_,?_⟩⟩
  · filter_upwards [rare] with n u
    let N := n+1
    have hp : (0:ℝ)<N := by exact_mod_cast Nat.succ_pos n
    have rn : (P n).real (reflected ⁻¹' S n) ≤ (P n).real (S n) :=
      ENNReal.toReal_mono (measure_ne_top _ _) ((reflected_pres (ν n) _ (h.symmetricRows n)).measure_preimage_le _)
    have sc := score n (sqrt N) (sqrt_pos.mpr hp)
    rw [sq_sqrt hp.le] at sc
    have cover := (measureReal_union_le (μ:=P n) (S n ∪ reflected ⁻¹' S n) (T n (sqrt N))).trans
      (add_le_add (measureReal_union_le _ _) sc)
    have fb : (iidColumns (ν n) N).real (flat ⁻¹' E n) = (P n).real (D n) := by
      change ((iidColumns (ν n) N) (flat ⁻¹' E n)).toReal = ((P n) (D n)).toReal
      rw [(pres (ν n) N).measure_preimage (meas n).nullMeasurableSet]
      change ((P n) (toMeasurable (P n) (D n))).toReal = _
      rw [measure_toMeasurable]
    rw [fb]
    change (P n).real (S n) ≤ exp (-c*((n:ℝ)+1)) at u
    change (P n).real (D n) ≤ _ at cover
    have e1 := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left c a)) hp.le)
    have e2 := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right c a)) hp.le)
    have u' : (P n).real (S n) ≤ exp (-(min c a)*N) := (by simpa [N] using u : _ ≤ exp (-c*N)).trans e1
    have sc' := mul_le_mul_of_nonneg_left e2 (show (0:ℝ)≤4*exp (1/4) by positivity)
    change (P n).real (D n) ≤ (2+4*exp (1/4))*exp (-(min c a)*((n:ℝ)+1))
    rw [←Nat.cast_succ]; change _ ≤ (2+4*exp (1/4))*exp (-(min c a)*N)
    linarith only [cover,rn,u',sc']
  · filter_upwards [good,eventually_ge_atTop 3] with n valid nn t ht
    let N := n+1
    have hn := Nat.succ_pos n
    letI : IsProbabilityMeasure (iidColumns (ν n) N) := ⟨by simp [iidColumns,Measure.pi_univ]⟩
    have root : 2≤sqrt N := by
      apply (le_sqrt (by norm_num) (Nat.cast_nonneg N)).mpr
      exact_mod_cast (show 2^2 ≤ N by dsimp [N]; omega)
    by_cases large : 2 ≤ t
    · have incl : (flat ⁻¹' E n)ᶜ ∩ {b | t < |(N:ℝ)*boardValue hn b|} ⊆ flat ⁻¹' T n t := by
        rintro B ⟨notE,hB⟩
        let z := flat B
        have out : z ∉ D n := fun hd => notE (subset_toMeasurable (P n) (D n) hd)
        have col : z ∉ S n := fun w => out (Or.inl (Or.inl w))
        have row : reflected z ∉ S n := fun w => out (Or.inl (Or.inr w))
        have outside : ¬ k/8*sqrt N < |diffScore (ν n) z| := fun w => out (Or.inr w)
        have val : t < |scaledValue z| := by simpa only [z,value hn] using hB
        have bound (y : ℝ) (lo : 2≤y) (hi : y≤sqrt N) (hy : y < |scaledValue z|) :=
          threshold_lower (ν n) (h.symmetricRows n) k η b hk hη hb valid z col row y lo hi hy
        have step (y : ℝ) (hy : 0<y) : k/8*y < k/4*y := mul_lt_mul_of_pos_right (by linarith) hy
        by_cases dim : t≤sqrt N
        · exact (step t ht).trans_le (bound t large dim val)
        · exact (outside ((step _ (by linarith)).trans_le (bound _ root le_rfl ((lt_of_not_ge dim).trans val)))).elim
      have mtu : MeasurableSet (T n t) := measurableSet_lt measurable_const
        (((PoissonBridge.scoreMap_meas (ν n) N).fst.sub (PoissonBridge.scoreMap_meas (ν n) N).snd).abs)
      have trans := (measureReal_mono (μ:=iidColumns (ν n) N) incl).trans_eq
        (congrArg ENNReal.toReal ((pres (ν n) N).measure_preimage mtu.nullMeasurableSet))
      exact (trans.trans (score n t ht)).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (exp_pos _).le) (exp_pos _).le)
    · apply (measureReal_le_one (μ:=iidColumns (ν n) N)).trans
      have small : t^2≤4 := by nlinarith [sq_nonneg t,mul_nonneg (by linarith : 0≤2-t) (by linarith : 0≤2+t)]
      have le : 1≤ exp (4*a)*exp (-a*t^2) := by
        rw [←exp_add,one_le_exp_iff]; nlinarith only [mul_le_mul_of_nonneg_left small ha.le]
      exact le.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (exp_pos _).le)

end GameUniqueness.TriangularTail
