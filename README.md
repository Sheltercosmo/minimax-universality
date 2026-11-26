# Minimax Universality in Random Matrix Games

*Equilibrium Fluctuations and Exact Ties in Random Matrix Games*, by Haokun Zhou. Written in collaboration with Codex. [Read the paper (PDF)](paper/equilibrium-fluctuations-and-exact-ties.pdf) · [LaTeX source](paper/equilibrium-fluctuations-and-exact-ties.tex)

In 1987, Faris and Maier simulated square zero-sum games with Gaussian and uniform payoffs of variance one. The standard deviation of the number of unused actions was about $0.35\sqrt n$, and the standard deviation of the game value was about $1.6/n$. We prove in Lean 4 that the exact constants are $1/\sqrt 8$ and $\pi/2$ for every fixed symmetric payoff law of finite, positive variance, including fair signs. [Faris and Maier, pp. 242–243](https://wpmedia.wolfram.com/uploads/sites/13/2018/02/01-2-1.pdf#page=8) · [Formal theorem](proofs/matrix-games/Extensions/FluctuationsAboutTheSymmetryCenter.lean)

Counting used actions gives the same variance as counting unused ones. A binomial model with $n$ actions and inclusion probability $1/2$ gives variance $n/4$. The actual variance is asymptotic to $n/8$. Faris and Maier’s measured fluctuations already exhibit that distinction. Jonasson later proved the Gaussian mean support size is asymptotic to $n/2$, and Cosson and Massoulié proved the $1/n$ order for the Gaussian value standard deviation. [Jonasson (2004)](https://research.chalmers.se/en/publication/25480) · [Cosson and Massoulié (2026)](https://arxiv.org/abs/2601.07759)

## The joint law on the original game

Draw the entries of an $n\times n$ matrix independently from one law symmetric about $m$, with variance $0<\sigma^2<\infty$. Let $V_n$ be the minimax value. Let $K_R,K_C$ be the support sizes of any measurably chosen optimal row and column strategies on that matrix. For independent standard normals $Z_1,Z_2$,

```math
\left(\frac{K_R-n/2}{\sqrt{n/8}},
      \frac{K_C-n/2}{\sqrt{n/8}},
      \frac{n(V_n-m)}{\sigma}\right)
\Longrightarrow
\left(Z_1,Z_1,\frac{\pi}{2}Z_2\right).
```

The players share the same limiting support fluctuation. The value fluctuation is independent of it. For either support size $K$,

```math
\frac{\mathrm{Var}(K)}{n}\longrightarrow\frac{1}{8},
\qquad
\frac{n\,\mathrm{sd}(V_n)}{\sigma}\longrightarrow\frac{\pi}{2}.
```

Every fixed positive absolute moment of the scaled, centered value converges to its Gaussian counterpart. At fixed size $n$, finite entry variance guarantees all absolute moments through order $2n$, inclusive. A single symmetric finite-variance example has infinite value moments at every order above $2n$, for every $n$. [Joint limit](proofs/matrix-games/Extensions/FluctuationsAboutTheSymmetryCenter.lean) · [Moment and variance limits](proofs/matrix-games/Extensions/RandomGameUniversality.lean) · [Sharpness example](proofs/matrix-games/MatrixGames/SharpValueMomentCounterexample.lean)

## What optimal play looks like

**Weights.** For an optimal probability vector $w$ of either player, the empirical distribution of all $n$ weights $nw_i$ converges in probability in quadratic Wasserstein distance ($W_2$) to the law of $\sqrt{2\pi}\max(Z,0)$. Half the limiting mass sits at zero. Among the actions actually played, the limiting profile is the scaled half-normal $\sqrt{2\pi}|Z|$. The energy satisfies $n\sum_i w_i^2\to\pi$ in probability, so the effective number of equally weighted actions, $1/\sum_i w_i^2$, is asymptotic in probability to $n/\pi$. The actual number played is about $n/2$. These conclusions hold across both optimal faces. Berg and Engel studied strategy weights in an earlier statistical-mechanics treatment. [Weight and energy theorem](proofs/matrix-games/MatrixGames/OptimalSimplexWeightShape.lean) · [Transport proof](proofs/matrix-games/MatrixGames/OptimalWeightTransport.lean) · [Positive weights](proofs/matrix-games/MatrixGames/PositiveWeightsAndHullDistance.lean) · [Berg and Engel (1998)](https://arxiv.org/abs/cond-mat/9809265)

**Uniqueness.** Under the joint theorem’s assumptions, the chance that either player has multiple exact optimal strategies is at most $C e^{-cn}$, with law-dependent constants. At every fixed $n\ge2$, for any real i.i.d. payoff law, both players have unique optimal strategies almost surely if and only if the entry law is atomless. This is also equivalent to atomlessness of the game value. If an atom has mass $p$, one prescribed row and two prescribed columns all equal that atom with probability $p^{3n-2}$. This event forces multiple optimal strategies. This establishes exponential order on atomic laws under the joint theorem’s assumptions. [Uniqueness bound](proofs/matrix-games/MatrixGames/ExponentialStrategyUniqueness.lean) · [Finite-size equivalences and lower bound](proofs/matrix-games/MatrixGames/FiniteGameLaws.lean)

## From a convex hull to an exact tie

Center the entries and retain each row independently with probability $1/2$. Let $D_I$ be the distance in the sup norm from zero to the convex hull of the columns projected onto the retained rows, with distance zero for an empty row set. At every positive rectangular size, the positive part of the centered value has exactly the law of $D_I$ for symmetric i.i.d. payoffs, without moment assumptions. For squares with a fixed symmetric law of positive finite variance, $\Pr(D_I>0)\to1/2$ and the conditional law of $nD_I/\sigma$ given $D_I>0$ tends to $(\pi/2)|Z|$. [Finite hull identity](proofs/matrix-games/MatrixGames/RectangularConvexHullBands.lean) · [Conditional distance law](proofs/matrix-games/MatrixGames/PositiveWeightsAndHullDistance.lean)

A second finite-size identity expresses ties through ranks of random submatrices. Write $T_n=\Pr(V_n=m)$ and let $S_n$ be the singularity probability of the centered square matrix. For independent copies $Y,Y'$ of a centered entry, set $\beta=\max\lbrace\Pr(Y=0),\Pr(Y=Y')\rbrace$ and $L(b)=(1+\sqrt b)^2/4$. For every nondegenerate symmetric law with at least one atom, without moment assumptions,

$$
T_n^{1/n}\longrightarrow L(\beta)
\quad\Longleftrightarrow\quad
S_n^{1/n}\longrightarrow\beta .
$$

Under the same positive-atom hypothesis the upper limits always satisfy $\limsup T_n^{1/n}=L(\limsup S_n^{1/n})$. A tie can occur with unique optimal strategies, as in matching pennies. Atomless payoffs give zero tie probability at every positive size. [Rank identity](proofs/matrix-games/MatrixGames/RectangularTieRankFormula.lean) · [Limsup identity](proofs/matrix-games/MatrixGames/ExactTieRootRate.lean) · [Sharp rate equivalence](proofs/matrix-games/Extensions/TieAndSingularityRateEquivalence.lean)

| Payoff law | Proved limit of $T_n^{1/n}$ |
| --- | --- |
| [Fair signs](proofs/bernoulli-tie-rates/RademacherTieRate.lean), using the bundled proof of Tikhomirov’s Bernoulli singularity theorem | $(3+2\sqrt2)/8$ |
| [Uniform on four points](proofs/bernoulli-tie-rates/FourPointTieAndSingularityRates.lean), $\lbrace\pm1,\pm(1-2t)\rbrace$ with $t$ transcendental | $9/16$ |
| [An explicit bounded rational-valued law with infinitely many atoms](proofs/matrix-games/Extensions/RationalAtomicTieRate.lean) | $(3+2\sqrt2)/8$ |

A [small-atom criterion](proofs/matrix-games/Extensions/SmallAtomRateCriterion.lean) proves the sharp rate for a wider class. The general finite-alphabet and Fourier-lattice applications use explicit hypotheses from Jain–Sah–Sawhney and Bourgain–Vu–Wood, respectively. The sharp rate for arbitrary countably supported symmetric laws remains open in this project. [Claim ledger](docs/equilibrium-fluctuations-and-ties.md)

## Concentration, rates and changing payoff laws

- **Without entry moments.** For symmetric atomless i.i.d. payoffs and $0<h\le1$, the finite-size support bound is $\Pr(|K/n-1/2|\ge h)\le4\exp(1/4-nh^2/16)$. [Support concentration](proofs/matrix-games/MatrixGames/SupportConcentration.lean)
- **Arbitrarily slow convergence.** Fix $s>0$ and any positive rate $r_n\to0$. There is one symmetric variance-one law with a smooth positive density for which the Kolmogorov error of the scaled value and its absolute $s$-moment error both exceed every constant multiple of $r_n$ along the same subsequence. [Slow-convergence theorem](proofs/matrix-games/MatrixGames/ArbitrarilySlowMomentConvergence.lean)
- **Changing laws.** Symmetric atomless entry laws that approach a fixed nondegenerate symmetric finite-variance reference law under an $L^2$ coupling retain the joint support–value limit for a square board. The reference may have atoms. A sparse sequence of atomic laws has variance one in every dimension while $nV_n\to0$ in probability. [Triangular-array theorem](proofs/matrix-games/MatrixGames/TriangularUniversality.lean) · [Counterexample](proofs/matrix-games/MatrixGames/SparseTriangularCounterexample.lean)

The proofs follow the active rows and columns. In atomless games, Poissonizing the dimensions separates the unused constraints and conditioning back on $(n,n)$ yields the fluctuation law. For atomic games, deleting a row before choosing candidate strategies leaves the held-out row independent of those candidates. Sign averaging gives the finite convex-hull and rank identities. [Mathematical argument](docs/equilibrium-fluctuations-and-ties.md) · [Transferable lemmas](proofs/matrix-games/Extensions/RandomConstraintLemmas.lean) · [Proof index](docs/proof-index.md)

## Verify the proofs

With Python 3.9 or later and Elan’s `lake` launcher on your path, run this command from the repository root.

```sh
python verify.py --fetch
```

The two Lean 4 projects kernel-replayed **3,300** and **3,123** theorem declarations, including private lemmas, generated declarations and the bundled upstream proof. The projects share some mathematics. Their axiom audits allow only `propext`, `Classical.choice` and `Quot.sound`. The verifier also checks finite examples by exact arithmetic. [Verification record](verification/proof-verification.md) · [Reproduction guide](docs/reproducing-the-proofs.md)
