module

public import DiscreteEntropy.Compact
public import Mathlib.Order.Bounds.Basic

@[expose] public section

/-! The main theorems. -/

namespace DiscreteEntropy
open Real Set

variable {p : ℤ → ℝ}

/-- The geometric laws and their images under translation and reflection attain the bound. -/
lemma IsGeometric.values (h : IsGeometric p) : ∃ m : ℝ, 0 < m ∧ IsLogConcavePMF p ∧
    variance p = m * (m + 1) ∧ entropy p = meanEntropy m := by
  obtain ⟨r, r0, r1, a, h⟩ := h
  have l := isLogConcavePMF_geometricLaw r0 r1
  obtain ⟨v, e⟩ := geometricLaw_values r0 r1
  refine ⟨r / (1 - r), div_pos r0 (by linarith), ?_⟩
  rcases h with h | h
  · have : p = shift (-a) (geometricLaw r) := funext fun j => by rw [h, shift]; rfl
    rw [this, variance_shift l, entropy_shift]
    exact ⟨l.shift _, v, e⟩
  · have : p = refl (shift a (geometricLaw r)) := funext fun j => by
      rw [h, refl, shift, neg_add_eq_sub]
    rw [this, variance_refl, entropy_refl, variance_shift l, entropy_shift]
    exact ⟨(l.shift _).refl, v, e⟩

/-- **Equality.** For positive variance, equality holds exactly for the geometric laws and their images
under translation and reflection. -/
theorem entropy_eq_iff {p : ℤ → ℝ} (hp : IsLogConcavePMF p) (hV : 0 < variance p) :
    entropy p = minEntropy (variance p) ↔ IsGeometric p := by
  constructor
  · intro h
    have aff : IsAffine p := fun k h1 h2 => affine_of_minimizer hp hV
      (fun q hq _ => by have := minEntropy_le_entropy hq; linarith) h1 h2
    exact (strict_or_geometric hp aff hV).resolve_left fun h' => by linarith
  · intro h
    obtain ⟨m, hm, _, v, e⟩ := h.values
    rw [v, e, minEntropy_mul hm.le]

/-- The entropy power inequality with the constant `exp 2` is strict for positive variance. -/
theorem one_add_lt_exp_entropy {p : ℤ → ℝ} (hp : IsLogConcavePMF p) (hV : 0 < variance p) :
    1 + Real.exp 2 * variance p < Real.exp (2 * entropy p) :=
  (one_add_lt_exp_minEntropy hV).trans_le
    (exp_le_exp.2 (by linarith [minEntropy_le_entropy hp]))

/-- **The best constant.** The greatest `c` with `1 + c * variance p ≤ exp (2 * entropy p)` for all
log-concave laws `p` on `ℤ` is `exp 2`. -/
theorem isGreatest_constant :
    IsGreatest {c : ℝ | ∀ p, IsLogConcavePMF p → 1 + c * variance p ≤ Real.exp (2 * entropy p)}
      (Real.exp 2) := by
  constructor
  · intro p hp
    rcases hp.variance_nonneg.eq_or_lt with h | h
    · rw [← h, mul_zero, add_zero]
      exact one_le_exp (by linarith [hp.entropy_nonneg])
    · exact (one_add_lt_exp_entropy hp h).le
  · intro c hc
    by_contra hlt
    push Not at hlt
    have e2 := exp_pos 2
    set m := exp 2 / (c - exp 2) + 1 with hm
    have hd : 0 < c - exp 2 := by linarith
    have hm0 : 0 < m := by positivity
    have r1 : m / (m + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have r0 : 0 < m / (m + 1) := by positivity
    have := hc _ (isLogConcavePMF_geometricLaw r0 r1)
    obtain ⟨v, e⟩ := geometricLaw_values r0 r1
    have em : m / (m + 1) / (1 - m / (m + 1)) = m := by field_simp; ring
    rw [em] at v e
    rw [v, e, ← minEntropy_mul hm0.le] at this
    have h2 := this.trans (exp_minEntropy_le hm0)
    have h3 : c * m < exp 2 * (m + 1) := by
      have : (c * m) * (m + 1) < (exp 2 * (m + 1)) * (m + 1) := by nlinarith
      exact lt_of_mul_lt_mul_right this (by positivity)
    have h4 : (c - exp 2) * m = exp 2 + (c - exp 2) := by rw [hm]; field_simp
    linarith

end DiscreteEntropy
