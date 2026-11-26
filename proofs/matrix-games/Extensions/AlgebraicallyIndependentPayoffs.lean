import DeterminantSpecialization
import TieAndSingularityRateEquivalence
import CollisionMassUnderTruncation

/-! Reduction of algebraically independent signed countable alphabets to the
finite-support singularity theorem. All approximation levels use the original
entry law, and the finite-dimensional comparison is one-sided. -/
namespace GameUniqueness.AlgebraicLaw
open MeasureTheory Filter SharpTieLower RootRate SharpTieConverse AlgebraicCuts
open scoped Topology

/-- The only external mathematical input here is the full root limit for
nondegenerate finite real alphabets. Its rate of convergence need not be
uniform as the finite alphabet varies. -/
theorem sharp (finite : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
    (∃ S : Finset ℝ, ∀ᵐ x ∂ν, x∈S) → 0<base ν → base ν<1 →
      Tendsto (nth (singular ν)) atTop (𝓝 (base ν)))
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ≠Measure.dirac 0)
    (hp : 0<base μ) (hu : base μ<1) {a : ℕ → ℝ} (ha : AlgebraicIndependent ℚ a)
    (alphabet : ∀ᵐ x ∂μ, x=0 ∨ ∃ k, x=a k ∨ x= -a k) :
    Tendsto (nth (singular μ)) atTop (𝓝 (base μ)) ∧
      Tendsto (FairTieBase.root μ) atTop (𝓝 (TieRates.transformedBase (base μ))) := by
  classical
  let ν := fun m => μ.map (truncate a m)
  have approx : Tendsto (fun m => base (ν m)) atTop (𝓝 (base μ)) :=
    CutMass.base_tendsto μ _ (measurable_truncate a) (eventually_fixes ha μ alphabet)
  obtain ⟨N,H⟩ := eventually_atTop.mp
    ((approx.eventually_const_lt hp).and (approx.eventually_lt_const hu))
  apply SharpEquivalence.of_dominating_laws μ sym nz hp (fun m => ν (m+N)) (fun m => base (ν (m+N)))
  · exact fun m => .of_forall (singular_domination ha μ alphabet (m+N))
  · intro m
    let k := m+N
    letI : IsProbabilityMeasure (ν k) := isProbabilityMeasure_map (measurable_truncate a k).aemeasurable
    have h := H k (by dsimp [k]; omega)
    apply finite (ν k) _ h.1 h.2
    let S := Finset.univ.image (fun i : Fin k => a i)
    let T := Finset.univ.image (fun i : Fin k => -a i)
    refine ⟨insert 0 (S ∪ T), ?_⟩
    filter_upwards [finite_alphabet ha k μ alphabet] with x hx
    rcases hx with rfl | ⟨i,rfl | rfl⟩
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  · have grow : Tendsto (fun m : ℕ => m+N) atTop atTop := by
      apply tendsto_atTop.mpr
      intro l
      filter_upwards [eventually_ge_atTop l] with m hm
      omega
    exact approx.comp grow

end GameUniqueness.AlgebraicLaw

#print axioms GameUniqueness.AlgebraicLaw.sharp
