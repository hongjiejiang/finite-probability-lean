# Finite Probability in Lean 4

CSCI 1715 Final Project — Hongjie Jiang

## Motivation

- Build finite probability theory from finite sums.
- Use Mathlib for basic mathematics, but not its probability theory API.
- Main goal: prove the weak law of large numbers (WLLN).

## Basic framework

A finite probability space consists of a finite type $\Omega$ and a probability mass function $p : \Omega \to \mathbb R$ satisfying

$$p(\omega)\geq 0, \qquad \sum_{\omega\in\Omega}p(\omega)=1.$$

Events are sets; random variables are functions $\Omega\to\mathbb R$.

$$P(A)=\sum_{\omega\in A}p(\omega),\qquad
\mathbb E[X]=\sum_{\omega\in\Omega}p(\omega)X(\omega).$$

Starting from these definitions:

- Probability and expectation: basic properties.
- Variance, covariance and independence.
- Markov's and Chebyshev's inequalities.

## Independence

Two random variables $X$ and $Y$ are independent if their joint probabilities factor:

$$P(X=x,Y=y)=P(X=x)P(Y=y),\qquad \forall x,y.$$

From this definition, we prove

$$\mathbb E[XY]=\mathbb E[X]\mathbb E[Y],\qquad \operatorname{Cov}(X,Y)=0.$$

Consequently, for pairwise independent random variables,

$$\operatorname{Var}\left(\sum_{i=1}^n X_i\right)=\sum_{i=1}^n\operatorname{Var}(X_i).$$

This is the key step in obtaining the variance of the sample mean.

## Product spaces

A fixed finite probability space cannot support an infinite sequence of nondegenerate i.i.d. observations.

Instead, for each sample size $n$, construct

$$\Omega_n=\Omega^n,\qquad p_n(\omega)=\prod_{i=1}^n p(\omega_i).$$

In Lean, the sample space is `Fin n → Ω`.

The coordinate observations have the original marginal law and are pairwise independent.

## Weak law of large numbers

Let $X_i$ be the coordinate observations, with common mean $\mu$ and variance $\sigma^2$. For $n\geq1$,

$$\overline X_n=\frac1n\sum_{i=1}^n X_i,\qquad
\mathbb E[\overline X_n]=\mu,\qquad
\operatorname{Var}(\overline X_n)=\frac{\sigma^2}{n}.$$

By Chebyshev's inequality, for every $\varepsilon>0$,

$$P_n(|\overline X_n-\mu|\geq\varepsilon)
\leq\frac{\sigma^2}{n\varepsilon^2}\longrightarrow 0.$$

Final Lean theorem: `weak_law_tendsto`.

## Next steps

- Compare our definitions with Mathlib's `PMF` and measure-theoretic probability API, particularly expectation and independence.
- Construct a Mathlib probability measure from our finite probability space and prove that the two definitions of event probability and expectation agree.
