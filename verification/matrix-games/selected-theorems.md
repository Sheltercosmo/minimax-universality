# Selected endpoint types from Lean 4.19.0

The entries below are extracted directly from the full kernel-replay inventory.

### UnifiedResearch.main

```lean
∀ (μ : MeasureTheory.Measure ℝ) [inst : MeasureTheory.IsProbabilityMeasure μ],   MeasureTheory.MeasurePreserving (fun x => -x) μ μ →     MeasureTheory.Integrable (fun x => x ^ 2) μ →       μ ≠ MeasureTheory.Measure.dirac 0 → GameUniqueness.UnifiedResearch.Conclusion μ
```

### OriginalGame.joint

```lean
∀ (μ : MeasureTheory.Measure ℝ) [inst : MeasureTheory.IsProbabilityMeasure μ] (m : ℝ),   MeasureTheory.MeasurePreserving (fun x => 2 * m - x) μ μ →     MeasureTheory.Integrable (fun x => (x - m) ^ 2) μ →       μ ≠ MeasureTheory.Measure.dirac m →         ∀ (x y : (n : ℕ) → GameUniqueness.BothSupportFluctuations.Selection n),           Filter.Tendsto (fun n => GameUniqueness.OriginalGame.rawLaw μ m (√(∫ (u : ℝ), (u - m) ^ 2 ∂μ)) (x n) (y n))             Filter.atTop (nhds GameUniqueness.BothSupportFluctuations.tripleTarget)
```

### OriginalGame.tie_probability

```lean
∀ (μ : MeasureTheory.Measure ℝ) [inst : MeasureTheory.IsProbabilityMeasure μ] (m : ℝ) {n : ℕ} (hn : 0 < n),   (GameUniqueness.iidColumns μ n).real {A | GameUniqueness.boardValue hn A = m} =     GameUniqueness.FairTieBase.ties (GameUniqueness.CenteredGame.center μ m) n
```

### IidTheory.of_nondegenerate

```lean
∀ (μ : MeasureTheory.Measure ℝ) [inst : MeasureTheory.IsProbabilityMeasure μ],   MeasureTheory.MeasurePreserving (fun x => -x) μ μ →     MeasureTheory.Integrable (fun x => x ^ 2) μ →       μ ≠ MeasureTheory.Measure.dirac 0 →         0 < ProbabilityTheory.variance id μ ∧ GameUniqueness.IidTheory.Conclusions μ √(ProbabilityTheory.variance id μ)
```

### IidTheory.fair_signs

```lean
GameUniqueness.IidTheory.Conclusions GameUniqueness.SymmetricEndpoint.fairSigns 1
```

### IidTheory.atomic_nonunique_sandwich

```lean
∀ (μ : MeasureTheory.Measure ℝ) [inst : MeasureTheory.IsProbabilityMeasure μ],   MeasureTheory.MeasurePreserving (fun x => -x) μ μ →     MeasureTheory.Integrable (fun x => x ^ 2) μ →       0 < ∫ (x : ℝ), x ^ 2 ∂μ →         ∀ (a : ℝ),           0 < μ.real {a} →             ∃ d > 0,               ∃ c > 0,                 ∃ C > 0,                   ∀ (N : ℕ),                     2 ≤ N →                       Real.exp (-d * ↑N) ≤ (GameUniqueness.ActualDeletion.law μ N N).real (GameUniqueness.badBoards N) ∧                         (GameUniqueness.ActualDeletion.law μ N N).real (GameUniqueness.badBoards N) ≤                           C * Real.exp (-c * ↑N)
```

### SharpEquivalence.sharp_iff

```lean
∀ (μ : MeasureTheory.Measure ℝ) [inst : MeasureTheory.IsProbabilityMeasure μ],   MeasureTheory.MeasurePreserving (fun x => -x) μ μ →     μ ≠ MeasureTheory.Measure.dirac 0 →       0 < GameUniqueness.SharpTieLower.base μ →         (Filter.Tendsto (GameUniqueness.FairTieBase.root μ) Filter.atTop             (nhds (GameUniqueness.TieRates.transformedBase (GameUniqueness.SharpTieLower.base μ))) ↔           Filter.Tendsto (GameUniqueness.RootRate.nth (GameUniqueness.SharpTieConverse.singular μ)) Filter.atTop             (nhds (GameUniqueness.SharpTieLower.base μ)))
```

### InformationLaw.sharp

```lean
∀ (μ : MeasureTheory.Measure ℝ) [inst : MeasureTheory.IsProbabilityMeasure μ],   MeasureTheory.MeasurePreserving (fun x => -x) μ μ →     μ ≠ MeasureTheory.Measure.dirac 0 →       0 < GameUniqueness.SharpTieLower.base μ →         GameUniqueness.SharpTieLower.base μ < 1 →           Filter.Tendsto               (fun n => ↑n * (1 - μ.real (GameUniqueness.SmallAtoms.heavy μ (GameUniqueness.SharpTieLower.base μ ^ n))))               Filter.atTop Filter.atTop →             Filter.Tendsto (GameUniqueness.RootRate.nth (GameUniqueness.SharpTieConverse.singular μ)) Filter.atTop                 (nhds (GameUniqueness.SharpTieLower.base μ)) ∧               Filter.Tendsto (GameUniqueness.FairTieBase.root μ) Filter.atTop                 (nhds (GameUniqueness.TieRates.transformedBase (GameUniqueness.SharpTieLower.base μ)))
```

### HighInformationExample.exact_rates

```lean
Filter.Tendsto     (GameUniqueness.RootRate.nth (GameUniqueness.SharpTieConverse.singular GameUniqueness.HighInformationExample.law))     Filter.atTop (nhds (1 / 2)) ∧   Filter.Tendsto (GameUniqueness.FairTieBase.root GameUniqueness.HighInformationExample.law) Filter.atTop     (nhds ((3 + 2 * √2) / 8))
```

### LiteratureRates.singular_of_jss

```lean
∀ (μ : MeasureTheory.Measure ℝ) [inst : MeasureTheory.IsProbabilityMeasure μ],   0 < GameUniqueness.SharpTieLower.base μ →     GameUniqueness.LiteratureRates.JssBound μ →       Filter.Tendsto (GameUniqueness.RootRate.nth (GameUniqueness.SharpTieConverse.singular μ)) Filter.atTop         (nhds (GameUniqueness.SharpTieLower.base μ))
```

### LiteratureRates.independent_alphabet_of_jss

```lean
(∀ (ν : MeasureTheory.Measure ℝ) [inst : MeasureTheory.IsProbabilityMeasure ν],     (∃ S, ∀ᵐ (x : ℝ) ∂ν, x ∈ S) →       0 < GameUniqueness.SharpTieLower.base ν →         GameUniqueness.SharpTieLower.base ν < 1 → GameUniqueness.LiteratureRates.JssBound ν) →   ∀ (μ : MeasureTheory.Measure ℝ) [inst : MeasureTheory.IsProbabilityMeasure μ],     MeasureTheory.MeasurePreserving (fun x => -x) μ μ →       μ ≠ MeasureTheory.Measure.dirac 0 →         0 < GameUniqueness.SharpTieLower.base μ →           GameUniqueness.SharpTieLower.base μ < 1 →             ∀ {a : ℕ → ℝ},               AlgebraicIndependent ℚ a →                 (∀ᵐ (x : ℝ) ∂μ, x = 0 ∨ ∃ k, x = a k ∨ x = -a k) →                   Filter.Tendsto (GameUniqueness.RootRate.nth (GameUniqueness.SharpTieConverse.singular μ)) Filter.atTop                       (nhds (GameUniqueness.SharpTieLower.base μ)) ∧                     Filter.Tendsto (GameUniqueness.FairTieBase.root μ) Filter.atTop                       (nhds (GameUniqueness.TieRates.transformedBase (GameUniqueness.SharpTieLower.base μ)))
```

### LatticeEndpoint.exact_rates

```lean
GameUniqueness.LatticeEndpoint.BVWExponentOne →   ∀ (μ : MeasureTheory.Measure ℝ) [inst : MeasureTheory.IsProbabilityMeasure μ],     MeasureTheory.MeasurePreserving (fun x => -x) μ μ →       μ ≠ MeasureTheory.Measure.dirac 0 →         MeasureTheory.Integrable (fun x => x ^ 2) μ →           (∀ᵐ (x : ℝ) ∂μ, ∃ z, ↑z = x) →             (∀ (t : ℝ), 0 ≤ GameUniqueness.FourierClipping.cosine μ t) →               Filter.Tendsto (GameUniqueness.RootRate.nth (GameUniqueness.SharpTieConverse.singular μ)) Filter.atTop                   (nhds (μ.real {0})) ∧                 Filter.Tendsto (GameUniqueness.FairTieBase.root μ) Filter.atTop                   (nhds (GameUniqueness.TieRates.transformedBase (μ.real {0})))
```

### LatticeExamples.half_rates

```lean
GameUniqueness.LatticeEndpoint.BVWExponentOne →   ∀ (μ : MeasureTheory.Measure ℝ) [inst : MeasureTheory.IsProbabilityMeasure μ],     MeasureTheory.MeasurePreserving (fun x => -x) μ μ →       μ ≠ MeasureTheory.Measure.dirac 0 →         MeasureTheory.Integrable (fun x => x ^ 2) μ →           (∀ᵐ (x : ℝ) ∂μ, ∃ k, ↑k = x) →             1 / 2 ≤ μ.real {0} →               Filter.Tendsto (GameUniqueness.RootRate.nth (GameUniqueness.SharpTieConverse.singular μ)) Filter.atTop                   (nhds (μ.real {0})) ∧                 Filter.Tendsto (GameUniqueness.FairTieBase.root μ) Filter.atTop                   (nhds (GameUniqueness.TieRates.transformedBase (μ.real {0})))
```

### LatticeExamples.difference_rates

```lean
GameUniqueness.LatticeEndpoint.BVWExponentOne →   ∀ (ν : MeasureTheory.Measure ℝ) [inst : MeasureTheory.IsProbabilityMeasure ν],     (∀ (a : ℝ), ν ≠ MeasureTheory.Measure.dirac a) →       MeasureTheory.Integrable (fun x => x ^ 2) ν →         (∀ᵐ (x : ℝ) ∂ν, ∃ k, ↑k = x) →           Filter.Tendsto               (GameUniqueness.RootRate.nth                 (GameUniqueness.SharpTieConverse.singular (GameUniqueness.LatticeExamples.difference ν)))               Filter.atTop (nhds ((GameUniqueness.LatticeExamples.difference ν).real {0})) ∧             Filter.Tendsto (GameUniqueness.FairTieBase.root (GameUniqueness.LatticeExamples.difference ν)) Filter.atTop               (nhds (GameUniqueness.TieRates.transformedBase ((GameUniqueness.LatticeExamples.difference ν).real {0})))
```

### GeometricLaw.typical_and_ties

```lean
GameUniqueness.UnifiedResearch.Conclusion GameUniqueness.GeometricLaw.law
```

### GeometricLaw.lower_base

```lean
GameUniqueness.SharpTieLower.base GameUniqueness.GeometricLaw.law = 1 / 6
```

### GeometricLaw.information_limit_zero

```lean
Filter.Tendsto   (fun n =>     ↑n *       (1 -         GameUniqueness.GeometricLaw.law.real           (GameUniqueness.SmallAtoms.heavy GameUniqueness.GeometricLaw.law             (GameUniqueness.SharpTieLower.base GameUniqueness.GeometricLaw.law ^ n))))   Filter.atTop (nhds 0)
```

### FourierObstruction.strict_comparison

```lean
∀ (μ ν : MeasureTheory.Measure ℝ) [inst : MeasureTheory.IsProbabilityMeasure μ]   [inst : MeasureTheory.IsProbabilityMeasure ν],   MeasureTheory.MeasurePreserving (fun x => -x) μ μ →     μ ≠ MeasureTheory.Measure.dirac 0 →       (∀ᵐ (x : ℝ) ∂μ, ∃ k, ↑k = x) →         (∀ᵐ (x : ℝ) ∂ν, ∃ k, ↑k = x) →           ∀ (r : ℕ),             0 < r →               (∀ (t : ℝ),                   GameUniqueness.FourierObstruction.magnitude μ t ^ r ≤                     GameUniqueness.FourierClipping.cosine ν (2 * Real.pi * t)) →                 GameUniqueness.SharpTieLower.collision μ < ν.real {0} ^ (1 / ↑r)
```

### PortableExamples.survival_limit

```lean
∀ (z : ℝ),   0 ≤ z →     Filter.Tendsto       (fun n =>         (MeasureTheory.Measure.pi fun x => GameUniqueness.PortableExamples.uniform).real           {w | z < ↑(n + 1) * GameUniqueness.PortableExamples.value w})       Filter.atTop (nhds (Real.exp (-z)))
```
