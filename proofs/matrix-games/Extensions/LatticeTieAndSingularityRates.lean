import FiniteComparatorMeasures
import LatticeFourierInversion
import LatticeTruncationCardinality

/-! Application of the exponent-one case of Bourgain--Vu--Wood, Theorem 2.2,
to a fixed symmetric lattice law. Its numerical singularity theorem for
independent entries is explicitly quantified as a premise. -/
namespace GameUniqueness.LatticeEndpoint
open MeasureTheory Real Filter ClippingRates FourierClipping SharpTieLower RootRate SharpTieConverse
open scoped Topology

/-- The eventual iid, rank-one integer-progression specialization of BVW,
Theorem 2.2 and Definition 2.1, with exponent one. The comparison law and
its finite support and atom floor are fixed as the dimension increases.
Angular frequencies cover the same tests as frequencies multiplied by 2π. -/
def BVWExponentOne : Prop :=
  ∀ (α : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (α n)]
    (r : ℝ) (_ : 1 ≤ r)
    (_ : ∀ n : ℕ, ∀ᵐ x ∂(α n), ∃ z ∈ LatticeProgression.interval r n, (z:ℝ)=x)
    (_ : ∀ δ : ℝ, 0<δ → ∀ᶠ n : ℕ in atTop,
       ((LatticeProgression.interval r n).card : ℝ) ≤ (n:ℝ)^(δ*n))
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (_ : MeasurePreserving (fun x : ℝ => -x) ν ν)
    (_ : ∃ S : Finset ℤ, ∀ᵐ x ∂ν, ∃ z ∈ S, (z:ℝ)=x)
    (p q : ℝ) (_ : 0<p) (_ : p<1) (_ : 0<q) (_ : q≤p)
    (_ : ν.real {0}=p)
    (_ : ∀ x : ℝ, 0 < ν.real {x} → q ≤ ν.real {x})
    (_ : ∀ x : ℝ, ν.real {x} ≤ p)
    (_ : ∀ᶠ n : ℕ in atTop, (∀ x : ℝ, (α n).real {x} ≤ p) ∧
       ∀ u : ℝ, ‖MeasureTheory.charFun (α n) u‖ ≤ cosine ν u)
    (b : ℝ), p < b → ∀ᶠ n : ℕ in atTop, singular (α n) n ≤ b^n

private theorem in_interval (μ : Measure ℝ) (lattice : ∀ᵐ x ∂μ, ∃ z : ℤ, (z:ℝ)=x)
    (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    ∀ᵐ x ∂(μ.map (clip (r^n))), ∃ z ∈ LatticeProgression.interval r n, (z:ℝ)=x := by
  let I := LatticeProgression.interval r n
  have hs : MeasurableSet {x : ℝ | ∃ z ∈ I, (z:ℝ)=x} := by
    have h : {x : ℝ | ∃ z ∈ I, (z:ℝ)=x} = (↑(I.image (fun z : ℤ => (z:ℝ))) : Set ℝ) := by
      ext x
      simp [Set.mem_setOf_eq]
    rw [h]
    exact Finset.measurableSet _
  rw [ae_map_iff (measurable_clip _).aemeasurable hs]
  filter_upwards [lattice] with x hx
  obtain ⟨z,rfl⟩ := hx
  by_cases h : |(z:ℝ)| ≤ r^n
  · exact ⟨z,LatticeProgression.contains h,(if_pos h).symm⟩
  · refine ⟨0,LatticeProgression.contains (by simpa using pow_nonneg hr n),?_⟩
    simp [clip,h]

/-- For a fixed centered lattice law, the BVW singularity theorem is the
only external random-matrix input to these two actual-board rate limits. -/
theorem exact_rates (bvw : BVWExponentOne) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (nz : μ ≠ Measure.dirac 0)
    (second : Integrable (fun x : ℝ => x^2) μ)
    (lattice : ∀ᵐ x ∂μ, ∃ z : ℤ, (z:ℝ)=x) (positive : ∀ t : ℝ, 0 ≤ cosine μ t) :
    Tendsto (nth (singular μ)) atTop (𝓝 (μ.real {0})) ∧
      Tendsto (FairTieBase.root μ) atTop (𝓝 (TieRates.transformedBase (μ.real {0}))) := by
  let p₀ := μ.real {0}
  have hb := LatticeFourier.base_eq_zero_mass μ sym lattice positive
  obtain ⟨hp,hp1⟩ := LatticeFourier.zero_bounds μ sym nz lattice positive
  have hmax (x : ℝ) : μ {x} ≤ μ {0} :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (LatticeFourier.atom_ceiling μ sym lattice positive x)
  let r := p₀⁻¹+1
  have hp' : 0<p₀ := hp
  have hr : 1<r := by dsimp [r]; linarith [inv_pos.mpr hp']
  have fast : (r^2)⁻¹ < base μ := by
    rw [hb]
    apply (inv_lt_comm₀ (sq_pos_of_pos (zero_lt_one.trans hr)) hp).mpr
    change p₀⁻¹ < r^2
    have h : p₀⁻¹<r := by dsimp [r]; linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (show 0≤r by linarith)]
  let A := fun n : ℕ => μ.map (clip (r^n))
  letI : ∀ n, IsProbabilityMeasure (A n) :=
    fun n => isProbabilityMeasure_map (measurable_clip _).aemeasurable
  let ν := fun k : ℕ => μ.map (clip k)
  letI : ∀ k, IsProbabilityMeasure (ν k) :=
    fun k => isProbabilityMeasure_map (measurable_clip _).aemeasurable
  let mass := fun k => (ν k).real {0}
  have lim : Tendsto mass atTop (𝓝 p₀) := zero_mass_limit μ
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((lim.eventually_lt_const hp1).and (lim.eventually_const_lt hp))
  have shift := (tendsto_add_atTop_nat N)
  have good (k : ℕ) := hN (k+N) (Nat.le_add_left ..)
  have P := of_clipped_bounds μ sym nz second (hb ▸ hp) r (zero_lt_one.trans hr) fast
    (fun k => mass (k+N)) (hb ▸ lim.comp shift)
  rw [←hb]
  apply P
  intro k b hb'
  let K := k+N
  have carrier := finite_support μ lattice (K:ℝ) K le_rfl
  obtain ⟨q,qpos,floor⟩ := ComparatorMass.mass_floor (ν K) (alphabet K) carrier
  have fin : ∃ S : Finset ℤ, ∀ᵐ x ∂(ν K), ∃ z ∈ S, (z:ℝ)=x := by
    refine ⟨Finset.Icc (-(K:ℤ)) (K:ℤ),?_⟩
    filter_upwards [carrier] with x hx
    exact Finset.mem_image.mp hx
  have hν := ComparatorMass.sym_clip μ sym (K:ℝ)
  have mo (M : ℝ) (h : (K:ℝ) ≤ M) (x : ℝ) :
      (μ.map (clip M)).real {x} ≤ mass K :=
    ENNReal.toReal_mono (measure_ne_top (ν K) _) (atom_ceiling μ K M h hmax x)
  apply bvw A r hr.le (in_interval μ lattice r (zero_lt_one.trans hr).le)
    (LatticeProgression.cardinality_bound hr.le) (ν K) hν fin (mass K) q
    (good k).2 (good k).1 qpos (floor 0 (good k).2) rfl floor (mo _ le_rfl) ?_ b hb'
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hr).eventually_ge_atTop (K:ℝ)] with n hn
  refine ⟨mo _ hn,fun u => ?_⟩
  have hc := chain μ u K (r^n) hn (positive u)
  rw [LatticeFourier.norm_charFun (A n) (ComparatorMass.sym_clip μ sym _) u (hc.1.trans hc.2.1)]
  exact hc.2.2

end GameUniqueness.LatticeEndpoint
