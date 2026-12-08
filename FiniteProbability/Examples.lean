/-
Copyright (c) 2026 FiniteProbability project contributors and maintainers. All rights reserved.
This file is part of the CSCI 1715 finite probability project.
-/
module

public import FiniteProbability.Expectation

import Mathlib.Tactic.NormNum

set_option linter.style.header false

/-!
# A concrete finite probability space

The fair coin provides a small example of the probability-space API.
-/

public section

namespace FiniteProbability

/-- The two-outcome fair coin, represented by `Bool`. -/
noncomputable def fairCoin : FiniteProbabilitySpace Bool where
  pmf _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by norm_num

@[simp]
theorem fairCoin_heads : probability fairCoin {true} = 1 / 2 := by
  simp [fairCoin]

@[simp]
theorem fairCoin_tails : probability fairCoin {false} = 1 / 2 := by
  simp [fairCoin]

end FiniteProbability
