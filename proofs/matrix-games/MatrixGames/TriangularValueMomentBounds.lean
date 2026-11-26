import MatrixGames.TriangularUniversality
import MatrixGames.StandardizedValueMoments

/-! Uniform integrability of random game payoffs along varying cell laws.
The high moment on the rare event only requires a common entry second-moment
bound; the power in the polynomial may depend on the requested moment. -/
namespace GameUniqueness.TriangularMomentBound
open MeasureTheory ProbabilityTheory Real Filter Set ActualDeletion JointGameLimit
open scoped Topology

abbrev Board (n : ℕ) := Fin (n+1) → Fin (n+1) → ℝ
noncomputable def raw (n : ℕ) (b : Board n) := (n+1:ℕ)*boardValue (Nat.succ_pos n) b

theorem raw_meas (n : ℕ) : Measurable (raw n) := measurable_const.mul (measurable_boardValue _)

theorem entry_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)] (σ : ℝ) (h : TriangularTransfer.Model μ ν σ) :
    ∃ D>0, ∀ᶠ n : ℕ in atTop, Integrable (fun x : ℝ => x^2) (ν n) ∧
      (∫ x : ℝ,x^2 ∂ν n)≤D^2 := by
  letI : ∀ n, IsProbabilityMeasure (h.coupling n) := h.probability
  refine ⟨2*(σ+1),by linarith [h.positive],?_⟩
  have hy2 : MemLp (id : ℝ→ℝ) 2 μ := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 h.second
  filter_upwards [h.cost.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n hc
  have ys : MemLp (fun w : ℝ×ℝ => w.2) 2 (h.coupling n) := hy2.comp_measurePreserving (h.snd n)
  have xs : MemLp (fun w : ℝ×ℝ => w.1) 2 (h.coupling n) := by
    simpa only [Pi.add_def,sub_add_cancel] using (h.difference n).add ys
  have hi := xs.integrable_sq
  have hp := (h.fst n).integrable_comp (measurable_id.pow_const 2).aestronglyMeasurable
  refine ⟨hp.mp hi,?_⟩
  have ub := integral_mono hi (((h.difference n).integrable_sq.add ys.integrable_sq).const_mul 2)
    (fun w => (by change w.1^2≤2*((w.1-w.2)^2+w.2^2); nlinarith only [sq_nonneg (w.1-2*w.2)]))
  change (∫ w : ℝ×ℝ,w.1^2 ∂h.coupling n)≤∫ w : ℝ×ℝ,2*((w.1-w.2)^2+w.2^2) ∂h.coupling n at ub
  rw [integral_const_mul,integral_add (h.difference n).integrable_sq ys.integrable_sq] at ub
  have intm (Q : Measure ℝ) (g : ℝ×ℝ → ℝ) (mp : MeasurePreserving g (h.coupling n) Q) :
      (∫ x : ℝ,x^2 ∂Q)=∫ w,(g w)^2 ∂h.coupling n := by
    rw [←mp.map_eq,integral_map (f:=fun x : ℝ => x^2) mp.measurable.aemeasurable (by fun_prop)]
  rw [←intm _ _ (h.fst n),←intm _ _ (h.snd n),h.variance] at ub
  nlinarith only [ub,hc,sq_nonneg σ,h.positive]

private theorem polynomial (μ : Measure ℝ) [IsProbabilityMeasure μ] (h₂ : Integrable (fun x : ℝ => x^2) μ)
    (D : ℝ) (hp : 0<D) (hD : (∫ x : ℝ,x^2 ∂μ)≤D^2) (n : ℕ) (s : ℝ)
    (hs : 0≤s) (hsn : s≤(2*(n+1):ℕ)) :
    Integrable (fun b => |raw n b|^s) (iidColumns μ (n+1)) ∧
      (∫ b, |raw n b|^s ∂iidColumns μ (n+1)) ≤ (D^s*3)*(n+1:ℕ)^(3*s/2) := by
  let f := fun x : ℝ => D⁻¹*x
  have mf : Measurable f := measurable_const_mul _
  let ν := μ.map f
  have p : MeasurePreserving f μ ν := ⟨mf,rfl⟩
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map mf.aemeasurable
  have hi : Integrable (fun x : ℝ => x^2) ν := (p.integrable_comp (measurable_id.pow_const 2).aestronglyMeasurable).mp
    (by simpa only [Function.comp_def,id_eq,f,mul_pow] using h₂.const_mul (D⁻¹^2))
  have va : (∫ x : ℝ,x^2 ∂ν)≤1 := by
    rw [←p.map_eq,integral_map (f:=fun x : ℝ => x^2) mf.aemeasurable (by fun_prop)]
    simp only [f,mul_pow,integral_const_mul,inv_pow]
    rw [inv_mul_eq_div,div_le_one (sq_pos_of_pos hp)]
    exact hD
  let F := fun (b : Board n) i j => f (b i j)
  have pres : MeasurePreserving F (iidColumns μ (n+1)) (iidColumns ν (n+1)) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_pi _ _ fun _ => p
  obtain ⟨hin,bound⟩ := iid_scaled_moment_polynomial ν hi va (Nat.succ_pos n) s hs hsn
  let g := fun b => |raw n b|^s
  have mg : Measurable g := (continuous_rpow_const hs).measurable.comp (raw_meas n).abs
  have e (b : Board n) : g b=D^s*g (F b) := by
    have v := boardValue_affine (Nat.succ_pos n) b D⁻¹ 0 (inv_nonneg.mpr hp.le)
    simp only [add_zero] at v
    have sc : raw n b=D*raw n (F b) := by unfold raw; rw [show boardValue (Nat.succ_pos n) (F b)=_ from v]; field_simp
    change |raw n b|^s = D^s*|raw n (F b)|^s
    rw [sc,abs_mul,abs_of_pos hp,mul_rpow hp.le (abs_nonneg _)]
  have gi : Integrable (g ∘ F) (iidColumns μ (n+1)) := (pres.integrable_comp mg.aestronglyMeasurable).mpr hin
  refine ⟨(gi.const_mul (D^s)).congr (.of_forall fun b => (e b).symm),?_⟩
  change (∫ b,g b ∂_) ≤ _
  calc
    _ = D^s*∫ b,g b ∂iidColumns ν (n+1) := by
      rw [←pres.map_eq,integral_map pres.measurable.aemeasurable mg.aestronglyMeasurable,←integral_const_mul]
      exact integral_congr_ae (.of_forall e)
    _ ≤ _ := (mul_le_mul_of_nonneg_left bound (rpow_nonneg hp.le _)).trans_eq (by ring)

theorem bounded_moment (ν : ℕ→Measure ℝ) [∀ n,IsProbabilityMeasure (ν n)]
    (D : ℝ) (hD : 0<D) (entries : ∀ᶠ n : ℕ in atTop, Integrable (fun x : ℝ => x^2) (ν n) ∧
      (∫ x : ℝ,x^2 ∂ν n)≤D^2)
    (E : (n : ℕ) → Set (Board n)) (meas : ∀ n,MeasurableSet (E n))
    (C c K a : ℝ) (hc : 0<c) (hK : 0≤K) (ha : 0<a)
    (rare : ∀ᶠ n : ℕ in atTop,(iidColumns (ν n) (n+1)).real (E n)≤C*exp (-c*(n+1)))
    (tail : ∀ᶠ n : ℕ in atTop,∀ t>0,(iidColumns (ν n) (n+1)).real ((E n)ᶜ ∩ {b | t < |raw n b|}) ≤ K*exp (-a*t^2))
    (r : ℝ) (hr : 0<r) :
    ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, Integrable (fun b => |raw n b|^r) (iidColumns (ν n) (n+1)) ∧
      (∫ b,|raw n b|^r ∂iidColumns (ν n) (n+1))≤M := by
  have grow : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have expLim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3*r) c hc).comp grow).const_mul C
  rw [mul_zero] at expLim
  refine ⟨(1+D^(r*2)*3)+gaussianMomentBound r K a,?_⟩
  filter_upwards [entries,rare,tail,grow.eventually_ge_atTop r,expLim.eventually_lt_const zero_lt_one] with n ent ex ga dim small
  let N := n+1
  let P := iidColumns (ν n) N
  letI : IsProbabilityMeasure P := ⟨by simp [P,iidColumns,Measure.pi_univ]⟩
  let g := fun b => |raw n b|^r
  have f := polynomial (ν n) ent.1 D hD ent.2 n r hr.le (by push_cast at dim ⊢; linarith)
  have ff := polynomial (ν n) ent.1 D hD ent.2 n (r*2) (by positivity) (by push_cast at dim ⊢; linarith)
  have eq (b : Board n) : (g b)^2=|raw n b|^(r*2) := by rw [rpow_mul (abs_nonneg _),rpow_two]
  let T := (N:ℝ)^(3*r)
  have tp : 0<T := rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) _
  have si : Integrable (fun b => (g b)^2) P := by simpa only [eq] using ff.1
  have comp := integral_mono (μ:=P.restrict (E n)) f.1.integrableOn ((integrable_const T).add (si.integrableOn.div_const T))
    (fun b => (by change g b≤T+(g b)^2/T; rw [←sub_le_iff_le_add',le_div_iff₀ tp]; nlinarith [sq_nonneg (g b-T/2),sq_nonneg T]))
  change (∫ b in E n,g b ∂P)≤∫ b in E n,T+(g b)^2/T ∂P at comp
  rw [integral_add (integrable_const T) (si.integrableOn.div_const T),setIntegral_const,smul_eq_mul,integral_div] at comp
  have h2 : (∫ b in E n,(g b)^2 ∂P)/T≤D^(r*2)*3 := by
    apply (div_le_iff₀ tp).2
    apply (setIntegral_le_integral si (.of_forall fun b => sq_nonneg _)).trans
    simpa only [eq,show 3*(r*2)/2=3*r by ring,T,N] using ff.2
  have h1 : P.real (E n)*T≤1 := by
    apply (mul_le_mul_of_nonneg_right ex tp.le).trans
    change C*(((N:ℝ)^(3*r))*exp (-c*(N:ℝ)))<1 at small
    simpa [T,N,Nat.cast_succ,mul_comm,mul_left_comm,mul_assoc] using small.le
  have good := gaussian_tail_integral_bound (P.restrict (E n)ᶜ) (fun b => |raw n b|) (raw_meas n).abs
    (fun _ => abs_nonneg _) hr hK ha f.1.integrableOn (fun t ht => by
      rw [measureReal_restrict_apply' (meas n).compl,inter_comm]; exact ga t ht)
  refine ⟨f.1,?_⟩
  rw [←integral_add_compl (meas n) f.1]
  exact add_le_add (comp.trans (add_le_add h1 h2)) good

end GameUniqueness.TriangularMomentBound
