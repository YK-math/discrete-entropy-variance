module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Order.Bounds.Basic

@[expose] public section

/-!
# Minimal Shannon entropy of log-concave laws on the integers

Among log-concave laws on `ℤ` with a given variance, the geometric laws minimize the Shannon entropy
(`DiscreteEntropy.minEntropy_le_entropy`), and they are the only minimizers up to translation and
reflection (`DiscreteEntropy.entropy_eq_iff`).

It follows that `exp 2` is the greatest constant `c` such that `1 + c * variance p ≤ exp (2 * entropy p)`
for all log-concave laws `p` on `ℤ` (`DiscreteEntropy.isGreatest_constant`). This answers a question of
Aravinda (Discrete Math. 347 (2024), 113683, after Theorem 1.4).

The mean, the variance and the entropy are defined by infinite sums;
`DiscreteEntropy.IsLogConcavePMF.finite_moments` shows that these sums converge.
-/

namespace DiscreteEntropy

/-- `p` is a log-concave probability mass function on `ℤ`: it is nonnegative with sum `1`, it satisfies
`p (j - 1) * p (j + 1) ≤ p j ^ 2`, and `{j | 0 < p j}` is an interval of integers. -/
structure IsLogConcavePMF (p : ℤ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ p j
  hasSum_one : HasSum p 1
  log_concave : ∀ j, p (j - 1) * p (j + 1) ≤ p j ^ 2
  interval : ∀ i j k, i ≤ j → j ≤ k → 0 < p i → 0 < p k → 0 < p j

/-- The mean of `p`. -/
noncomputable def mean (p : ℤ → ℝ) : ℝ := ∑' j : ℤ, (j : ℝ) * p j

/-- The variance of `p`. -/
noncomputable def variance (p : ℤ → ℝ) : ℝ := ∑' j : ℤ, ((j : ℝ) - mean p) ^ 2 * p j

/-- The Shannon entropy of `p` in nats, `-∑ p j log (p j)`, with `0 log 0 = 0`. -/
noncomputable def entropy (p : ℤ → ℝ) : ℝ := ∑' j : ℤ, Real.negMulLog (p j)

/-- The geometric law `j ↦ (1 - r) r ^ j` on the nonnegative integers. -/
noncomputable def geometricLaw (r : ℝ) (j : ℤ) : ℝ := if 0 ≤ j then (1 - r) * r ^ j.toNat else 0

/-- `p` is a geometric law up to translation and reflection. -/
def IsGeometric (p : ℤ → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ a : ℤ,
    (∀ j, p j = geometricLaw r (j - a)) ∨ (∀ j, p j = geometricLaw r (a - j))

/-- `(m + 1) log (m + 1) - m log m` with `m = (√(1 + 4 v) - 1) / 2`. For `v > 0` this is the entropy of
the geometric law with variance `v`, whose mean is `m`. -/
noncomputable def minEntropy (v : ℝ) : ℝ :=
  let m := (Real.sqrt (1 + 4 * v) - 1) / 2
  (m + 1) * Real.log (m + 1) - m * Real.log m

/-- The sums defining the mean, the variance and the entropy of a log-concave law converge. -/
theorem IsLogConcavePMF.finite_moments {p : ℤ → ℝ} (hp : IsLogConcavePMF p) :
    Summable (fun j : ℤ => (j : ℝ) * p j) ∧ Summable (fun j : ℤ => ((j : ℝ) - mean p) ^ 2 * p j) ∧
      Summable (fun j : ℤ => Real.negMulLog (p j)) := by
  sorry

/-- **Minimal entropy.** Among log-concave laws on `ℤ` with a given variance, the entropy is at least that
of the geometric law. -/
theorem minEntropy_le_entropy {p : ℤ → ℝ} (hp : IsLogConcavePMF p) :
    minEntropy (variance p) ≤ entropy p := by
  sorry

/-- **Equality.** For positive variance, equality holds exactly for the geometric laws and their images
under translation and reflection. -/
theorem entropy_eq_iff {p : ℤ → ℝ} (hp : IsLogConcavePMF p) (hV : 0 < variance p) :
    entropy p = minEntropy (variance p) ↔ IsGeometric p := by
  sorry

/-- The entropy power inequality with the constant `exp 2` is strict for positive variance. -/
theorem one_add_lt_exp_entropy {p : ℤ → ℝ} (hp : IsLogConcavePMF p) (hV : 0 < variance p) :
    1 + Real.exp 2 * variance p < Real.exp (2 * entropy p) := by
  sorry

/-- **The best constant.** The greatest `c` with `1 + c * variance p ≤ exp (2 * entropy p)` for all
log-concave laws `p` on `ℤ` is `exp 2`. -/
theorem isGreatest_constant :
    IsGreatest {c : ℝ | ∀ p, IsLogConcavePMF p → 1 + c * variance p ≤ Real.exp (2 * entropy p)}
      (Real.exp 2) := by
  sorry

end DiscreteEntropy
