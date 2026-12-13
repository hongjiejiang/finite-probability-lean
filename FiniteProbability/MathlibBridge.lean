module

public import FiniteProbability.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

set_option linter.style.header false

/-! # Compatibility with Mathlib's probability mass functions -/

public section

namespace FiniteProbability

variable {Ω : Type*} [Fintype Ω]

/-- Regard the real-valued masses as extended nonnegative reals. -/
@[expose]
noncomputable def FiniteProbabilitySpace.toPMF (P : FiniteProbabilitySpace Ω) : PMF Ω :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (P.pmf ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => P.nonneg ω), P.sum_one, ENNReal.ofReal_one])

@[simp]
theorem FiniteProbabilitySpace.toPMF_apply (P : FiniteProbabilitySpace Ω) (ω : Ω) :
    P.toPMF ω = ENNReal.ofReal (P.pmf ω) := rfl

/-- The induced measure agrees with finite event probability on measurable sets. -/
theorem FiniteProbabilitySpace.toPMF_toMeasure_apply [MeasurableSpace Ω]
    (P : FiniteProbabilitySpace Ω) {A : Set Ω} (hA : MeasurableSet A) :
    P.toPMF.toMeasure A = ENNReal.ofReal (probability P A) := by
  classical
  rw [PMF.toMeasure_apply _ hA, tsum_fintype]
  unfold probability
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro ω _
    by_cases hω : ω ∈ A <;> simp [Set.indicator, hω]
  · intro ω _
    by_cases hω : ω ∈ A <;> simp [hω, P.nonneg]

end FiniteProbability
