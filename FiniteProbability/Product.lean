module

public import FiniteProbability.Independence
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

set_option linter.style.header false

/-! # Finite product probability spaces -/

public section

namespace FiniteProbability

variable {ι Ω α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- The product law of finitely many probability spaces on the same outcome type. -/
@[expose]
noncomputable def productSpace (P : ι → FiniteProbabilitySpace Ω) :
    FiniteProbabilitySpace (ι → Ω) where
  pmf ω := ∏ i, (P i).pmf (ω i)
  nonneg ω := Finset.prod_nonneg (fun i _ => (P i).nonneg (ω i))
  sum_one := by
    rw [← Fintype.prod_sum]
    simp only [FiniteProbabilitySpace.sum_one, Finset.prod_const_one]

/-- The probability that every coordinate lies in its specified event factors. -/
theorem probability_product_rectangle (P : ι → FiniteProbabilitySpace Ω)
    (A : ι → Set Ω) :
    probability (productSpace P) {ω | ∀ i, ω i ∈ A i} =
      ∏ i, probability (P i) (A i) := by
  classical
  unfold probability
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [Set.mem_ofPred_eq, productSpace]
  by_cases h : ∀ i, ω i ∈ A i
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [ite_eq_right h]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Each coordinate of the product law has its prescribed marginal law. -/
theorem probability_product_coordinate (P : ι → FiniteProbabilitySpace Ω)
    (i : ι) (A : Set Ω) :
    probability (productSpace P) {ω | ω i ∈ A} = probability (P i) A := by
  classical
  let B (k : ι) : Set Ω := if k = i then A else Set.univ
  have hB : {ω : ι → Ω | ω i ∈ A} = {ω | ∀ k, ω k ∈ B k} := by
    ext ω
    change (ω i ∈ A) ↔ ∀ k, ω k ∈ B k
    constructor
    · intro h k
      by_cases hk : k = i
      · subst k
        simpa [B] using h
      · simp [B, hk]
    · intro h
      simpa [B] using h i
  rw [hB, probability_product_rectangle]
  calc
    _ = ∏ k, if k = i then probability (P k) A else 1 := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : k = i <;> simp [B, hk]
    _ = _ := Fintype.prod_ite_eq' i _

/-- The expectation of a coordinate observation is computed under its marginal law. -/
theorem expectation_product_coordinate (P : ι → FiniteProbabilitySpace Ω)
    (i : ι) (X : Ω → ℝ) :
    expectation (productSpace P) (fun ω => X (ω i)) = expectation (P i) X := by
  have hProduct := expectation_comp_eq_sum (productSpace P) (fun ω => ω i)
    X Finset.univ (fun ω => Finset.mem_univ (ω i))
  have hMarginal := expectation_comp_eq_sum (P i) (fun x => x)
    X Finset.univ (fun x => Finset.mem_univ x)
  rw [hProduct, hMarginal]
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg (fun p => p * X x) (probability_product_coordinate P i {y | y = x})

/-- Observations on distinct coordinates of a product law are independent. -/
theorem independent_product_coordinates (P : ι → FiniteProbabilitySpace Ω)
    {i j : ι} (hij : i ≠ j) (X : Ω → α) (Y : Ω → β) :
    Independent (productSpace P) (fun ω => X (ω i)) (fun ω => Y (ω j)) := by
  classical
  intro A B
  let C (k : ι) : Set Ω := (if k = i then X ⁻¹' A else Set.univ) ∩
    (if k = j then Y ⁻¹' B else Set.univ)
  change probability (productSpace P) {ω | X (ω i) ∈ A ∧ Y (ω j) ∈ B} =
    probability (productSpace P) {ω | ω i ∈ X ⁻¹' A} *
      probability (productSpace P) {ω | ω j ∈ Y ⁻¹' B}
  have hC : {ω : ι → Ω | X (ω i) ∈ A ∧ Y (ω j) ∈ B} =
      {ω | ∀ k, ω k ∈ C k} := by
    ext ω
    change (_ ∧ _) ↔ ∀ k, ω k ∈ C k
    constructor
    · rintro ⟨hX, hY⟩ k
      change _ ∧ _
      constructor
      · by_cases hk : k = i
        · subst k
          simpa using hX
        · simp [hk]
      · by_cases hk : k = j
        · subst k
          simpa using hY
        · simp [hk]
    · intro h
      constructor
      · have hi := (h i).1
        simpa using hi
      · have hj := (h j).2
        simpa using hj
  rw [hC, probability_product_rectangle, probability_product_coordinate,
    probability_product_coordinate]
  calc
    _ = ∏ k, (if k = i then probability (P k) (X ⁻¹' A) else 1) *
        (if k = j then probability (P k) (Y ⁻¹' B) else 1) := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases hi : k = i
      · subst k
        simp [C, hij]
      · by_cases hj : k = j
        · subst k
          simp [C, hij.symm]
        · simp [C, hi, hj]
    _ = _ := by rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq', Fintype.prod_ite_eq']

end FiniteProbability
