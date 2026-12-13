# Finite Probability in Lean 4

GitHub repository: [hongjiejiang/finite-probability-lean](https://github.com/hongjiejiang/finite-probability-lean)

This project develops elementary finite probability theory directly from
finite sums and real arithmetic. It uses Mathlib for Lean's real numbers,
finite types, sets, and algebra. The core development does not use Mathlib's 
probability measure, mass-function, expectation, independence, or inequality 
APIs.

## Main theorem

The project formalizes the weak law of large numbers for independent samples
from a finite distribution. Let `X` be a real-valued observation on a finite
probability space, with mean $\mu$ and variance $\sigma^2$. Write $\bar X_n$
for the average of $n$ independent observations with this law, and $P_n$
for their joint law. For every $\varepsilon>0$ and $n\geq 1$,
[`weak_law_bound`](FiniteProbability/WeakLaw.lean#L89) gives

$$
P_n\bigl(|\bar X_n-\mu|\geq\varepsilon\bigr)
\leq \frac{\sigma^2}{n\varepsilon^2}.
$$

The main theorem, [`weak_law_tendsto`](FiniteProbability/WeakLaw.lean#L98),
states that this deviation probability tends to zero as $n\to\infty$.
The proof uses coordinate independence to eliminate cross-covariance terms,
then applies Chebyshev's inequality to the sample mean.

## Modeling choices

- **Finite sums.** A sample space is a Lean type with a `Fintype` instance
  and nonnegative real-valued masses summing to one. Events are sets and
  observations are functions into `ℝ`. This keeps event probabilities and
  expectations explicit as finite sums, so their basic laws follow from
  algebra and order properties.
- **Independence through events.** Two observations are independent when
  the probabilities of all pairs of preimage events factor. In the product
  model, the probability of a rectangle factors by construction. This
  gives independence of distinct coordinates and supports the variance
  calculation for the sample mean.
- **One sample space per sample size.** The space for $n$ draws is
  `Fin n → Ω`, with each sample assigned the product of its coordinate
  masses. This lets every finite sample be represented directly. The limit
  is taken over the resulting sequence of real-valued deviation probabilities.
- **Mathlib interoperability.** The core proofs use Mathlib's finite-sum,
  real arithmetic, and limit results. A separately imported module converts
  the finite mass function to Mathlib's `PMF` and proves agreement on
  measurable events.

## Modules

- `FiniteProbability.Basic` defines a finite probability space by a
  nonnegative probability mass function with total mass one. Event
  probabilities are sums over the outcomes in the event; the module proves
  their basic bounds, monotonicity, complement rule, disjoint additivity, and
  singleton formula.
- `FiniteProbability.Expectation` defines expectation as a weighted finite
  sum and proves its constant, zero, linearity, order, finite-sum, and
  indicator properties.
- `FiniteProbability.Variance` defines variance and covariance and proves
  their second-moment formulas, the variance-of-a-sum identity, and the
  variance scaling rule for affine transformations.
- `FiniteProbability.Inequalities` proves Markov's inequality for nonnegative
  variables and Chebyshev's inequality for absolute deviations from the mean.
- `FiniteProbability.Independence` defines independence of events and random
  variables. It proves that independent variables have factored product
  expectation, zero covariance, and additive variance.
- `FiniteProbability.Product` constructs finite product laws, proves that
  coordinate events have the prescribed marginal probabilities, and proves
  independence of observations on distinct coordinates.
- `FiniteProbability.WeakLaw` defines samples with a common law and their
  arithmetic mean. It proves the mean and variance formulas and the
  finite-sample Chebyshev bound for the sample mean. The theorem
  `weak_law_tendsto` shows that for each positive error threshold, the
  deviation probability tends to zero across the finite product spaces
  indexed by sample size.
- `FiniteProbability.Examples` defines a fair coin on `Bool`.

Import `FiniteProbability` for the core development. Import
`FiniteProbability.MathlibBridge` separately to convert a finite probability
space to a Mathlib `PMF` and verify that its induced measure agrees with
finite event probabilities on measurable sets.

## Build

The project is pinned to Lean 4.36.0 and the matching Mathlib release.
Run `lake build` from the project root.
