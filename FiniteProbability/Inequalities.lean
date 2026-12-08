module

public import FiniteProbability.Variance

import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Markov's and Chebyshev's inequalities -/

public section

namespace FiniteProbability

variable {Ω : Type*} [Fintype Ω]

/-- Markov's inequality for a nonnegative random variable and a positive threshold. -/
theorem markov (P : FiniteProbabilitySpace Ω) (X : Ω → ℝ)
    (hX : ∀ ω, 0 ≤ X ω) {a : ℝ} (ha : 0 < a) :
    probability P {ω | a ≤ X ω} ≤ expectation P X / a := by
  classical
  have hle : expectation P (a • eventIndicator {ω | a ≤ X ω}) ≤ expectation P X := by
    apply expectation_mono
    intro ω
    by_cases hω : a ≤ X ω
    · simp [eventIndicator, hω]
    · simpa [eventIndicator, hω] using hX ω
  rw [expectation_smul, expectation_indicator, smul_eq_mul] at hle
  exact (le_div_iff₀ ha).2 (by simpa only [mul_comm] using hle)

/-- Chebyshev's inequality for absolute deviations from the mean. -/
theorem chebyshev (P : FiniteProbabilitySpace Ω) (X : Ω → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    probability P {ω | ε ≤ |X ω - expectation P X|} ≤ variance P X / ε ^ 2 := by
  calc
    probability P {ω | ε ≤ |X ω - expectation P X|} ≤
        probability P {ω | ε ^ 2 ≤ (X ω - expectation P X) ^ 2} := by
      apply probability_mono
      intro ω hω
      change ε ≤ |X ω - expectation P X| at hω
      change ε ^ 2 ≤ (X ω - expectation P X) ^ 2
      calc
        ε ^ 2 ≤ |X ω - expectation P X| ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hω)
            (add_nonneg (abs_nonneg (X ω - expectation P X)) hε.le)]
        _ = (X ω - expectation P X) ^ 2 := sq_abs _
    _ ≤ variance P X / ε ^ 2 :=
      markov P (fun ω => (X ω - expectation P X) ^ 2) (fun ω => sq_nonneg _)
        (pow_pos hε 2)

end FiniteProbability
