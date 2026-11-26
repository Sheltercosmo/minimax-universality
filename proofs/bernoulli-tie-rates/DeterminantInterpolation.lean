import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace GameUniqueness.SpecializeDet
open Polynomial

/-- Specializing the coefficients of a matrix cannot remove a polynomial
identity detected at a faithful evaluation. -/
theorem transfer {R S U ι : Type*} [CommRing R] [CommRing S] [CommRing U]
    [Fintype ι] [DecidableEq ι] (φ : R →+* S) (hinj : Function.Injective φ)
    (ψ : R →+* U) (M : Matrix ι ι R) (zero : (M.map φ).det = 0) :
    (M.map ψ).det = 0 := by
  have eq : M.det = 0 := hinj ((φ.map_det M).trans (zero.trans (map_zero φ).symm))
  exact (ψ.map_det M).symm.trans (by rw [eq,map_zero])

private noncomputable def signLift (x : ℝ) : ℚ := if x=1 then 1 else -1

private theorem cast_sign {x : ℝ} (h : x=1 ∨ x= -1) :
    (signLift x : ℝ) = x := by
  rcases h with rfl | rfl <;> norm_num [signLift]

theorem two_signs {n : ℕ} (t : ℝ) (ht : Transcendental ℚ t)
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hB : ∀ i j, B i j = 1 ∨ B i j = -1)
    (h : (Matrix.of (fun i j => (1-t)*A i j + t*B i j)).det = 0) :
    A.det = 0 ∧ B.det = 0 := by
  let P : Matrix (Fin n) (Fin n) (Polynomial ℚ) := Matrix.of fun i j =>
    (1-X)*C (signLift (A i j)) + X*C (signLift (B i j))
  have evalP (z : ℝ) : P.map (aeval z) =
      Matrix.of (fun i j => (1-z)*A i j + z*B i j) := by
    ext i j
    simp [P, Matrix.map_apply, cast_sign (hA i j), cast_sign (hB i j)]
    ring
  have at_t : (P.map (aeval t)).det = 0 := by rwa [evalP]
  have every (z : ℝ) : (P.map (aeval z)).det = 0 :=
    transfer (aeval t).toRingHom (transcendental_iff_injective.mp ht) (aeval z).toRingHom P at_t
  have e₀ : P.map (aeval (0:ℝ)) = A := by rw [evalP]; ext i j; simp
  have e₁ : P.map (aeval (1:ℝ)) = B := by rw [evalP]; ext i j; simp
  exact ⟨e₀ ▸ every 0,e₁ ▸ every 1⟩

end GameUniqueness.SpecializeDet
