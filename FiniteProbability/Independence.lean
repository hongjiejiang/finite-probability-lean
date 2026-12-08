module

public import FiniteProbability.Variance

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Independence on a finite probability space -/

public section

namespace FiniteProbability

variable {Ω : Type*} [Fintype Ω] {α β : Type*}

/-- Two events are independent when their intersection has the product probability. -/
@[expose]
def IndependentEvents (P : FiniteProbabilitySpace Ω) (A B : Set Ω) : Prop :=
  probability P (A ∩ B) = probability P A * probability P B

/-- Random variables are independent when every pair of preimage events is independent. -/
@[expose]
def Independent (P : FiniteProbabilitySpace Ω) (X : Ω → α) (Y : Ω → β) : Prop :=
  ∀ (A : Set α) (B : Set β), IndependentEvents P (X ⁻¹' A) (Y ⁻¹' B)

theorem Independent.symm {P : FiniteProbabilitySpace Ω} {X : Ω → α} {Y : Ω → β}
    (h : Independent P X Y) : Independent P Y X := by
  intro B A
  simpa only [IndependentEvents, Set.inter_comm, mul_comm] using h A B

/-- Expectation can be computed by summing over the possible values of a variable. -/
theorem expectation_comp_eq_sum (P : FiniteProbabilitySpace Ω) (X : Ω → α)
    (f : α → ℝ) (s : Finset α) (hs : ∀ ω, X ω ∈ s) :
    expectation P (fun ω => f (X ω)) =
      ∑ x ∈ s, probability P {ω | X ω = x} * f x := by
  classical
  unfold expectation probability
  simp only [Set.mem_ofPred_eq, Finset.sum_mul]
  rw [Finset.sum_comm (s := s)]
  apply Finset.sum_congr rfl
  intro ω _
  symm
  calc
    _ = (if X ω = X ω then P.pmf ω else 0) * f (X ω) := by
      apply Finset.sum_eq_single (X ω)
      · intro x _ hx
        simp [Ne.symm hx]
      · exact fun h => (h (hs ω)).elim
    _ = _ := by simp

theorem Independent.expectation_mul {P : FiniteProbabilitySpace Ω} {X Y : Ω → ℝ}
    (h : Independent P X Y) :
    expectation P (fun ω => X ω * Y ω) = expectation P X * expectation P Y := by
  classical
  let s := Finset.univ.image X
  let t := Finset.univ.image Y
  have hs (ω : Ω) : X ω ∈ s := Finset.mem_image_of_mem X (Finset.mem_univ ω)
  have ht (ω : Ω) : Y ω ∈ t := Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  have hjoint (x y : ℝ) :
      probability P {ω | (X ω, Y ω) = (x, y)} =
        probability P {ω | X ω = x} * probability P {ω | Y ω = y} := by
    simpa only [IndependentEvents, Set.preimage_singleton, Prod.mk.injEq,
      Set.ofPred_and] using h {x} {y}
  calc
    expectation P (fun ω => X ω * Y ω) =
        ∑ z ∈ s ×ˢ t, probability P {ω | (X ω, Y ω) = z} * (z.1 * z.2) :=
      expectation_comp_eq_sum P (fun ω => (X ω, Y ω)) (fun z => z.1 * z.2)
        (s ×ˢ t) (fun ω => Finset.mem_product.mpr ⟨hs ω, ht ω⟩)
    _ = expectation P X * expectation P Y := by
      have hX := expectation_comp_eq_sum P X (fun x => x) s hs
      have hY := expectation_comp_eq_sum P Y (fun y => y) t ht
      rw [hX, hY, Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [hjoint]
      ring

theorem Independent.covariance_eq_zero {P : FiniteProbabilitySpace Ω} {X Y : Ω → ℝ}
    (h : Independent P X Y) : covariance P X Y = 0 := by
  rw [covariance_eq_expectation_mul_sub, h.expectation_mul, sub_self]

theorem Independent.variance_add {P : FiniteProbabilitySpace Ω} {X Y : Ω → ℝ}
    (h : Independent P X Y) :
    variance P (fun ω => X ω + Y ω) = variance P X + variance P Y := by
  rw [FiniteProbability.variance_add, h.covariance_eq_zero, mul_zero, add_zero]

end FiniteProbability
