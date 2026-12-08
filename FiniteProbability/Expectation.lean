/-
Copyright (c) 2026 FiniteProbability project contributors and maintainers. All rights reserved.
This file is part of the CSCI 1715 finite probability project.
-/
module

public import FiniteProbability.Basic

import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Expectation on a finite probability space

Expectation is defined as a finite weighted sum. The lemmas here provide the
linearity, order, and indicator properties needed in later developments.
-/

public section

namespace FiniteProbability

variable {Ω : Type*} [Fintype Ω]

/-- The expectation of a real-valued random variable on a finite space. -/
@[expose]
def expectation (P : FiniteProbabilitySpace Ω) (X : Ω → ℝ) : ℝ :=
  ∑ ω, P.pmf ω * X ω

theorem expectation_const (P : FiniteProbabilitySpace Ω) (c : ℝ) :
    expectation P (fun _ : Ω => c) = c := by
  simp [expectation, ← Finset.sum_mul, P.sum_one]

@[simp]
theorem expectation_zero (P : FiniteProbabilitySpace Ω) :
    expectation P (fun _ : Ω => 0) = 0 := by
  simp [expectation]

theorem expectation_add (P : FiniteProbabilitySpace Ω) (X Y : Ω → ℝ) :
    expectation P (fun ω => X ω + Y ω) =
      expectation P X + expectation P Y := by
  simp [expectation, mul_add, Finset.sum_add_distrib]

theorem expectation_smul (P : FiniteProbabilitySpace Ω) (c : ℝ)
    (X : Ω → ℝ) :
    expectation P (c • X) = c • expectation P X := by
  unfold expectation
  simp only [Pi.smul_apply, smul_eq_mul]
  calc
    (∑ ω, P.pmf ω * (c * X ω)) =
        ∑ ω, c * (P.pmf ω * X ω) := by
      apply Finset.sum_congr rfl
      intro ω hω
      ring
    _ = c * ∑ ω, P.pmf ω * X ω := by
      rw [← Finset.mul_sum]

theorem expectation_linear (P : FiniteProbabilitySpace Ω) (a b : ℝ)
    (X Y : Ω → ℝ) :
    expectation P (fun ω => a * X ω + b * Y ω) =
      a * expectation P X + b * expectation P Y := by
  have hfun : (fun ω => a * X ω + b * Y ω) = (a • X) + (b • Y) := by
    funext ω
    simp [Pi.smul_apply, smul_eq_mul]
  calc
    expectation P (fun ω => a * X ω + b * Y ω) =
        expectation P ((a • X) + (b • Y)) := by rw [hfun]
    _ = expectation P (a • X) + expectation P (b • Y) :=
      expectation_add P (a • X) (b • Y)
    _ = a * expectation P X + b * expectation P Y := by
      rw [expectation_smul, expectation_smul]
      simp only [smul_eq_mul]

theorem expectation_sub (P : FiniteProbabilitySpace Ω) (X Y : Ω → ℝ) :
    expectation P (fun ω => X ω - Y ω) =
      expectation P X - expectation P Y := by
  unfold expectation
  calc
    (∑ ω, P.pmf ω * (X ω - Y ω)) =
        ∑ ω, (P.pmf ω * X ω - P.pmf ω * Y ω) := by
      apply Finset.sum_congr rfl
      intro ω hω
      ring
    _ = (∑ ω, P.pmf ω * X ω) - ∑ ω, P.pmf ω * Y ω := by
      rw [Finset.sum_sub_distrib]

theorem expectation_mono (P : FiniteProbabilitySpace Ω) {X Y : Ω → ℝ}
    (hXY : ∀ ω, X ω ≤ Y ω) :
    expectation P X ≤ expectation P Y := by
  unfold expectation
  apply Finset.sum_le_sum
  intro ω hω
  exact mul_le_mul_of_nonneg_left (hXY ω) (P.nonneg ω)

theorem expectation_nonneg (P : FiniteProbabilitySpace Ω) {X : Ω → ℝ}
    (hX : ∀ ω, 0 ≤ X ω) :
    0 ≤ expectation P X := by
  unfold expectation
  apply Finset.sum_nonneg
  intro ω hω
  exact mul_nonneg (P.nonneg ω) (hX ω)

/-- Expectation commutes with any finite sum of random variables. -/
theorem expectation_sum {ι : Type*} [Fintype ι]
    (P : FiniteProbabilitySpace Ω) (X : ι → Ω → ℝ) :
    expectation P (fun ω => ∑ i, X i ω) =
      ∑ i, expectation P (X i) := by
  unfold expectation
  change (∑ ω, P.pmf ω * (∑ i, X i ω)) = _
  calc
    (∑ ω, P.pmf ω * (∑ i, X i ω)) =
        ∑ ω, ∑ i, P.pmf ω * X i ω := by
      apply Finset.sum_congr rfl
      intro ω hω
      simpa using
        (Finset.mul_sum (s := Finset.univ) (f := fun i => X i ω)
          (a := P.pmf ω))
    _ = ∑ i, ∑ ω, P.pmf ω * X i ω := by
      rw [Finset.sum_comm]

/-- The indicator random variable of an event. -/
@[expose]
noncomputable def eventIndicator (A : Set Ω) : Ω → ℝ := by
  classical
  exact fun ω => if ω ∈ A then 1 else 0

/-- The expectation of an event indicator is the event's probability. -/
theorem expectation_indicator (P : FiniteProbabilitySpace Ω) (A : Set Ω) :
    expectation P (eventIndicator A) = probability P A := by
  classical
  unfold eventIndicator expectation probability
  apply Finset.sum_congr rfl
  intro ω hω
  by_cases hA : ω ∈ A <;> simp [hA]

end FiniteProbability
