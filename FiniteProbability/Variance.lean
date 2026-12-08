module

public import FiniteProbability.Expectation

import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Variance and covariance on a finite probability space -/

public section

namespace FiniteProbability

variable {Ω : Type*} [Fintype Ω]

/-- Covariance is the expected product of the centered random variables. -/
@[expose]
def covariance (P : FiniteProbabilitySpace Ω) (X Y : Ω → ℝ) : ℝ :=
  expectation P (fun ω => (X ω - expectation P X) * (Y ω - expectation P Y))

/-- Variance is the expected squared deviation from the mean. -/
@[expose]
def variance (P : FiniteProbabilitySpace Ω) (X : Ω → ℝ) : ℝ :=
  expectation P (fun ω => (X ω - expectation P X) ^ 2)

theorem covariance_self (P : FiniteProbabilitySpace Ω) (X : Ω → ℝ) :
    covariance P X X = variance P X := by
  simp only [covariance, variance, pow_two]

theorem variance_nonneg (P : FiniteProbabilitySpace Ω) (X : Ω → ℝ) :
    0 ≤ variance P X :=
  expectation_nonneg P (fun ω => sq_nonneg (X ω - expectation P X))

@[simp]
theorem variance_const (P : FiniteProbabilitySpace Ω) (c : ℝ) :
    variance P (fun _ => c) = 0 := by
  simp [variance, expectation_const]

theorem covariance_comm (P : FiniteProbabilitySpace Ω) (X Y : Ω → ℝ) :
    covariance P X Y = covariance P Y X := by
  unfold covariance
  congr 1
  funext ω
  ring

theorem covariance_eq_expectation_mul_sub (P : FiniteProbabilitySpace Ω) (X Y : Ω → ℝ) :
    covariance P X Y =
      expectation P (fun ω => X ω * Y ω) - expectation P X * expectation P Y := by
  unfold covariance
  have expand :
      (fun ω => (X ω - expectation P X) * (Y ω - expectation P Y)) =
        fun ω => X ω * Y ω +
          ((-expectation P Y * X ω + -expectation P X * Y ω) +
            expectation P X * expectation P Y) := by
    funext ω
    ring
  rw [expand, expectation_add, expectation_add, expectation_linear, expectation_const]
  ring

theorem variance_eq_second_moment_sub (P : FiniteProbabilitySpace Ω) (X : Ω → ℝ) :
    variance P X = expectation P (fun ω => X ω ^ 2) - expectation P X ^ 2 := by
  rw [← covariance_self, covariance_eq_expectation_mul_sub]
  simp only [pow_two]

theorem covariance_add_left (P : FiniteProbabilitySpace Ω) (X Y Z : Ω → ℝ) :
    covariance P (fun ω => X ω + Y ω) Z = covariance P X Z + covariance P Y Z := by
  simp only [covariance_eq_expectation_mul_sub, expectation_add, add_mul]
  ring

theorem covariance_add_right (P : FiniteProbabilitySpace Ω) (X Y Z : Ω → ℝ) :
    covariance P X (fun ω => Y ω + Z ω) = covariance P X Y + covariance P X Z := by
  rw [covariance_comm P X, covariance_add_left, covariance_comm P Y, covariance_comm P Z]

theorem variance_add (P : FiniteProbabilitySpace Ω) (X Y : Ω → ℝ) :
    variance P (fun ω => X ω + Y ω) =
      variance P X + variance P Y + 2 * covariance P X Y := by
  rw [← covariance_self, covariance_add_left, covariance_add_right, covariance_add_right,
    covariance_comm P Y X, covariance_self, covariance_self]
  ring

theorem variance_affine (P : FiniteProbabilitySpace Ω) (a b : ℝ) (X : Ω → ℝ) :
    variance P (fun ω => a * X ω + b) = a ^ 2 * variance P X := by
  have hmean : expectation P (fun ω => a * X ω + b) = a * expectation P X + b := by
    simpa only [one_mul, expectation_const] using
      expectation_linear P a 1 X (fun _ => b)
  unfold variance
  rw [hmean]
  have hcenter :
      (fun ω => (a * X ω + b - (a * expectation P X + b)) ^ 2) =
        a ^ 2 • (fun ω => (X ω - expectation P X) ^ 2) := by
    funext ω
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hcenter, expectation_smul, smul_eq_mul]

end FiniteProbability
