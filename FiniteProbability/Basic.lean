/-
Copyright (c) 2026 FiniteProbability project contributors and maintainers. All rights reserved.
This file is part of the CSCI 1715 finite probability project.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic

import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Basic finite probability

This file defines finite probability spaces directly from probability mass
functions and proves the elementary laws for probabilities of events.
-/

public section

namespace FiniteProbability

/-- A probability mass function on a finite sample space. -/
structure FiniteProbabilitySpace (Ω : Type*) [Fintype Ω] where
  pmf : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ pmf ω
  sum_one : ∑ ω, pmf ω = 1

variable {Ω : Type*} [Fintype Ω]

/-- The probability of an event is the sum of the masses of its outcomes. -/
@[expose]
noncomputable def probability (P : FiniteProbabilitySpace Ω) (A : Set Ω) : ℝ := by
  classical
  exact ∑ ω, if ω ∈ A then P.pmf ω else 0

@[simp]
theorem probability_empty (P : FiniteProbabilitySpace Ω) :
    probability P ∅ = 0 := by
  simp [probability]

@[simp]
theorem probability_univ (P : FiniteProbabilitySpace Ω) :
    probability P Set.univ = 1 := by
  simpa [probability] using P.sum_one

theorem probability_nonneg (P : FiniteProbabilitySpace Ω) (A : Set Ω) :
    0 ≤ probability P A := by
  classical
  apply Finset.sum_nonneg
  intro ω hω
  by_cases hA : ω ∈ A
  · simpa [hA] using P.nonneg ω
  · simp [hA]

theorem probability_mono (P : FiniteProbabilitySpace Ω) {A B : Set Ω}
    (hAB : A ⊆ B) : probability P A ≤ probability P B := by
  classical
  unfold probability
  apply Finset.sum_le_sum
  intro ω hω
  by_cases hA : ω ∈ A
  · have hB : ω ∈ B := hAB hA
    simp [hA, hB]
  · by_cases hB : ω ∈ B
    · simpa [hA, hB] using P.nonneg ω
    · simp [hA, hB]

theorem probability_le_one (P : FiniteProbabilitySpace Ω) (A : Set Ω) :
    probability P A ≤ 1 := by
  calc
    probability P A ≤ probability P Set.univ :=
      probability_mono P (Set.subset_univ A)
    _ = 1 := probability_univ P

/-- Probabilities of disjoint events add. -/
theorem probability_add_of_disjoint (P : FiniteProbabilitySpace Ω)
    {A B : Set Ω} (hdisj : Disjoint A B) :
    probability P (A ∪ B) = probability P A + probability P B := by
  classical
  unfold probability
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω hω
  by_cases hA : ω ∈ A
  · have hB : ω ∉ B := by
      intro hB
      exact (Set.disjoint_left.mp hdisj) hA hB
    simp [hA, hB]
  · by_cases hB : ω ∈ B
    · simp [hA, hB]
    · simp [hA, hB]

theorem probability_compl (P : FiniteProbabilitySpace Ω) (A : Set Ω) :
    probability P Aᶜ = 1 - probability P A := by
  classical
  have hdisj : Disjoint A Aᶜ := by
    refine Set.disjoint_left.mpr ?_
    intro ω hA hAc
    exact hAc hA
  have hadd := probability_add_of_disjoint P hdisj
  have hunion : A ∪ Aᶜ = Set.univ := by
    ext ω
    simp
  rw [hunion, probability_univ] at hadd
  linarith

@[simp]
theorem probability_singleton (P : FiniteProbabilitySpace Ω) (ω₀ : Ω) :
    probability P {ω₀} = P.pmf ω₀ := by
  classical
  simp [probability]

end FiniteProbability
