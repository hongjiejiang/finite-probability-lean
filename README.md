# Finite Probability in Lean 4

This project develops elementary finite probability theory directly from
finite sums and real arithmetic. It uses Mathlib for Lean's real numbers,
finite types, sets, and algebra, but does not use Mathlib's probability
measure, mass-function, expectation, independence, or inequality APIs.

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

Import `FiniteProbability` to access all modules.

## Build

The project is pinned to Lean 4.36.0 and the matching Mathlib release.
Run `lake build` from the project root.
