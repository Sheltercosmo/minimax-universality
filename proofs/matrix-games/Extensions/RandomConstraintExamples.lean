import MatrixGames.ConvexHullBandLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! A one-variable random linear program and a nonconvex feasibility witness. -/
namespace GameUniqueness.PortableExamples
open MeasureTheory Set Real Filter
open scoped Topology ENNReal

noncomputable def uniform : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure uniform := ⟨by simp [uniform, Real.volume_Icc]⟩

noncomputable def value {n : ℕ} (w : Fin (n+1) → ℝ) :=
  Finset.univ.inf' Finset.univ_nonempty w

/-- The sample minimum is the attained optimum of maximizing x with x ≤ wᵢ. -/
theorem solves {n : ℕ} (w : Fin (n+1) → ℝ) :
    IsGreatest {x : ℝ | ∀ i, x ≤ w i} (value w) := by
  refine ⟨fun i => Finset.inf'_le _ (Finset.mem_univ i),?_⟩
  intro x hx
  exact Finset.le_inf' _ _ (fun i _ => hx i)

private theorem uniform_tail {u : ℝ} (hu : 0 ≤ u) :
    uniform (Ioi u) = ENNReal.ofReal (1-u) := by
  have hi : Ioi u ∩ Icc (0:ℝ) 1 = Ioc u 1 := by
    ext x
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hu.trans h.1.le,h.2⟩⟩
  rw [uniform, Measure.restrict_apply measurableSet_Ioi, hi, Real.volume_Ioc]

/-- Exact survival function on the product of independent uniform measures. -/
theorem survival (n : ℕ) (z : ℝ) (hz : 0 ≤ z) (bound : z ≤ n+1) :
    (Measure.pi (fun _ : Fin (n+1) => uniform)).real
      {w | z < ((n+1:ℕ):ℝ)*value w} = (1-z/(n+1))^(n+1) := by
  let N := n+1
  have pos : 0<(N:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have E : {w : Fin N → ℝ | z<(N:ℝ)*value w} =
      univ.pi (fun _ : Fin N => Ioi (z/(N:ℝ))) := by
    ext w
    simp only [mem_setOf_eq, mem_univ_pi, mem_Ioi, value, ← div_lt_iff₀' pos,
      Finset.lt_inf'_iff, Finset.mem_univ, true_implies]
    rfl
  change ((Measure.pi _ ) {w : Fin N → ℝ | z < (N:ℝ)*value w}).toReal = _
  rw [E, Measure.pi_pi]
  simp only [uniform_tail (div_nonneg hz pos.le), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow]
  have le : z/(N:ℝ)≤1 := (div_le_one pos).mpr (by simpa [N] using bound)
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr le)]
  simp [N]

/-- At every fixed nonnegative threshold the limit is the Exp(1) survival function. -/
theorem survival_limit (z : ℝ) (hz : 0≤z) :
    Tendsto (fun n : ℕ => (Measure.pi (fun _ : Fin (n+1) => uniform)).real
      {w | z < ((n+1:ℕ):ℝ)*value w}) atTop (𝓝 (exp (-z))) := by
  have h := (tendsto_one_plus_div_pow_exp (-z)).comp (tendsto_add_atTop_nat 1)
  apply h.congr'
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop z] with n hn
  rw [survival n z hz (by linarith)]
  simp [Function.comp_def, sub_eq_add_neg, neg_div]

/-- Both directed tests meet a disconnected two-point set, but imposing the
zero-width slab kills both witnesses. -/
theorem nonconvex_counts :
    let C : Set ℝ := {(-1 : ℝ), 1}
    let f := LinearMap.id (R:=ℝ) (M:=ℝ)
    Bands.signCount 0 [f] C = 2 ∧ Bands.bandCount 0 [f] C = 1 := by
  classical
  intro C f
  have left : (C ∩ Bands.lower f 0).Nonempty := ⟨-1,by simp [C],by norm_num [Bands.lower,f]⟩
  have right : (C ∩ Bands.upper f 0).Nonempty := ⟨1,by simp [C], by norm_num [Bands.upper,f]⟩
  have no : ¬(C ∩ Bands.strip f 0).Nonempty := by
    rintro ⟨x,hx,hL,hU⟩
    simp only [Bands.lower, Bands.upper, f, LinearMap.id_apply, mem_setOf_eq, neg_zero] at hL hU
    rcases hx with h|h <;> simp_all [C] <;> norm_num at *
  have some : C.Nonempty := ⟨1,by simp [C]⟩
  simp [Bands.signCount, Bands.bandCount, Bands.hit, left, right, no, some]

end GameUniqueness.PortableExamples
