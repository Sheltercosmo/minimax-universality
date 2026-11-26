# Selected endpoint types from Lean 4.33.0

The entries below are extracted directly from the full kernel-replay inventory.

### FairTieBase.fair_tie_root

```lean
Filter.Tendsto (GameUniqueness.FairTieBase.root GameUniqueness.SymmetricEndpoint.fairSigns) Filter.atTop   (nhds ((3 + 2 * √2) / 8))
```

### FourLaw.singular_root

```lean
∀ (t : ℝ),   Transcendental ℚ t →     Filter.Tendsto       (fun n =>         (GameUniqueness.iidColumns (GameUniqueness.FourCell.cell t) n).real (GameUniqueness.TieRates.singular n) ^           (1 / ↑n))       Filter.atTop (nhds (1 / 4))
```

### FourLaw.tie_root

```lean
∀ (t : ℝ),   Transcendental ℚ t →     Filter.Tendsto (GameUniqueness.FairTieBase.root (GameUniqueness.FourCell.cell t)) Filter.atTop (nhds (9 / 16))
```
