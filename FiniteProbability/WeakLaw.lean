module

public import FiniteProbability.Product
public import FiniteProbability.Inequalities
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # A finite-sample weak law of large numbers -/

public section

open scoped Topology

namespace FiniteProbability

variable {Ω ι : Type*} [Fintype Ω]

theorem covariance_sum_right (P : FiniteProbabilitySpace Ω) (X : Ω → ℝ)
    (Y : ι → Ω → ℝ) (s : Finset ι) :
    covariance P X (fun ω => ∑ i ∈ s, Y i ω) = ∑ i ∈ s, covariance P X (Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [covariance]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, covariance_add_right, ih]

/-- The variance of a sum of pairwise uncorrelated observations is the sum of their variances. -/
theorem variance_sum_of_covariance_eq_zero (P : FiniteProbabilitySpace Ω)
    (X : ι → Ω → ℝ) (s : Finset ι)
    (h : ∀ i j, i ≠ j → covariance P (X i) (X j) = 0) :
    variance P (fun ω => ∑ i ∈ s, X i ω) = ∑ i ∈ s, variance P (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, variance_add, covariance_sum_right, ih]
    have hzero : ∑ j ∈ s, covariance P (X i) (X j) = 0 :=
      Finset.sum_eq_zero fun j hj => h i j (fun hij => hi (hij ▸ hj))
    rw [hzero, mul_zero, add_zero]

/-- The joint law of n independent samples with common law P. -/
noncomputable def iidSpace (P : FiniteProbabilitySpace Ω) (n : ℕ) :
    FiniteProbabilitySpace (Fin n → Ω) :=
  productSpace (fun _ => P)

/-- The arithmetic mean of the observations in a sample. -/
noncomputable def sampleMean {n : ℕ} (X : Ω → ℝ) (ω : Fin n → Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, X (ω i)

theorem expectation_sampleMean (P : FiniteProbabilitySpace Ω) (X : Ω → ℝ)
    {n : ℕ} (hn : n ≠ 0) :
    expectation (iidSpace P n) (sampleMean X) = expectation P X := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold sampleMean iidSpace
  change expectation _ ((n : ℝ)⁻¹ • (fun ω : Fin n → Ω => ∑ i, X (ω i))) = _
  rw [expectation_smul, smul_eq_mul, expectation_sum]
  simp only [expectation_product_coordinate, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem variance_sampleMean (P : FiniteProbabilitySpace Ω) (X : Ω → ℝ)
    {n : ℕ} (hn : n ≠ 0) :
    variance (iidSpace P n) (sampleMean X) = variance P X / n := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let Q := iidSpace P n
  let Y (i : Fin n) (ω : Fin n → Ω) := X (ω i)
  have hcov (i j : Fin n) (hij : i ≠ j) : covariance Q (Y i) (Y j) = 0 :=
    (independent_product_coordinates (fun _ : Fin n => P) hij X X).covariance_eq_zero
  have hvar (i : Fin n) : variance Q (Y i) = variance P X := by
    change variance (productSpace (fun _ : Fin n => P)) (fun ω => X (ω i)) = _
    rw [variance_eq_second_moment_sub, variance_eq_second_moment_sub,
      expectation_product_coordinate (fun _ : Fin n => P) i (fun x => X x ^ 2),
      expectation_product_coordinate (fun _ : Fin n => P) i X]
  calc
    variance Q (sampleMean X) = ((n : ℝ)⁻¹) ^ 2 * variance Q (fun ω => ∑ i, Y i ω) := by
      change variance Q (fun ω => (n : ℝ)⁻¹ * ∑ i, Y i ω) = _
      simpa only [add_zero] using
        variance_affine Q (n : ℝ)⁻¹ 0 (fun ω => ∑ i, Y i ω)
    _ = variance P X / n := by
      rw [variance_sum_of_covariance_eq_zero Q Y Finset.univ hcov]
      simp only [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

/-- The probability of an absolute error of at least ε is at most σ²/(n ε²). -/
theorem weak_law_bound (P : FiniteProbabilitySpace Ω) (X : Ω → ℝ)
    {n : ℕ} (hn : n ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    probability (iidSpace P n) {ω | ε ≤ |sampleMean X ω - expectation P X|} ≤
      variance P X / ((n : ℝ) * ε ^ 2) := by
  simpa only [expectation_sampleMean P X hn, variance_sampleMean P X hn, div_div] using
    chebyshev (iidSpace P n) (sampleMean X) hε

/-- Across the finite product spaces, the probability of an absolute error of at least
ε tends to zero as the sample size grows. -/
theorem weak_law_tendsto (P : FiniteProbabilitySpace Ω) (X : Ω → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ => probability (iidSpace P n) {ω | ε ≤ |sampleMean X ω - expectation P X|})
      Filter.atTop (𝓝 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => probability_nonneg (iidSpace P n) _)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat (variance P X / ε ^ 2))
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  simpa only [div_div, mul_comm (ε ^ 2) (n : ℝ)] using weak_law_bound P X hn0 hε

end FiniteProbability
