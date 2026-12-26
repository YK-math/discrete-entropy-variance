module

public import DiscreteEntropy.Calc
public import DiscreteEntropy.LogConcave
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

/-! The geometric law and its truncations. -/

namespace DiscreteEntropy
open Real Set Filter Topology Finset

lemma hasSum_of_nat {f : ℤ → ℝ} {A : ℝ} (h : ∀ j < 0, f j = 0)
    (hs : HasSum (fun n : ℕ => f n) A) : HasSum f A := by
  refine (Function.Injective.hasSum_iff (g := ((↑) : ℕ → ℤ)) Nat.cast_injective ?_).1 hs
  intro j hj
  refine h j (not_le.1 fun h0 => hj ⟨j.toNat, by simp [h0]⟩)

lemma geom_sums {r : ℝ} (hr : r ≠ 1) (n : ℕ) :
    ∑ i ∈ range n, r ^ i = (1 - r ^ n) / (1 - r) ∧
    ∑ i ∈ range n, (i : ℝ) * r ^ i = (1 - r ^ n) * r / (1 - r) ^ 2 - n * r ^ n / (1 - r) ∧
    ∑ i ∈ range n, (i : ℝ) ^ 2 * r ^ i = (1 - r ^ n) * r * (1 + r) / (1 - r) ^ 3
      - r ^ n * (n ^ 2 / (1 - r) + 2 * n * r / (1 - r) ^ 2) := by
  have h : 1 - r ≠ 0 := sub_ne_zero.2 hr.symm
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b, c⟩ := ih
    rw [sum_range_succ, sum_range_succ, sum_range_succ, a, b, c]
    push_cast
    refine ⟨?_, ?_, ?_⟩ <;> · field_simp; ring

lemma unif_sums (n : ℕ) :
    ∑ i ∈ range n, (i : ℝ) = n * (n - 1) / 2 ∧
    ∑ i ∈ range n, (i : ℝ) ^ 2 = n * (n - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih.1, ih.2]
    push_cast
    constructor <;> ring

/-- A law supported on `{0, …, n - 1}` with constant ratio `r ≤ 1`, `n ≥ 2`, has entropy strictly above
`minEntropy` of its variance. -/
theorem lt_entropy_of_truncated {p : ℤ → ℝ} (hp : IsLogConcavePMF p) {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (h0 : 0 < r) (h1 : r ≤ 1) (hlt : ∀ j < 0, p j = 0) (hge : ∀ j : ℕ, n ≤ j → p j = 0)
    (hr : ∀ j : ℕ, j < n → p j = p 0 * r ^ j) : minEntropy (variance p) < entropy p := by
  have key : ∀ g : ℤ → ℝ, HasSum (fun j => g j * p j) (∑ i ∈ range n, g i * (p 0 * r ^ i)) := by
    intro g
    refine hasSum_of_nat (fun j hj => by rw [hlt j hj, mul_zero]) ?_
    have : HasSum (fun i : ℕ => g i * p i) (∑ i ∈ range n, g i * p i) :=
      hasSum_sum_of_ne_finset_zero fun i hi => by rw [hge i (by simpa using hi), mul_zero]
    rwa [sum_congr rfl fun i hi => by rw [hr i (by simpa using hi)]] at this
  have s0 := key fun _ => 1
  simp only [one_mul] at s0
  have e0 := s0.unique hp.hasSum_one
  rw [← mul_sum] at e0
  have hc : 0 < p 0 := (hp.nonneg 0).lt_of_ne fun h => by rw [← h, zero_mul] at e0; norm_num at e0
  have s1 := key fun j => (j : ℝ) - 0
  have s2 := key fun j => ((j : ℝ) - 0) ^ 2
  have hv := variance_of_hasSum 0 hp.hasSum_one s1 s2
  have hH : entropy p = -log (p 0) - (∑ i ∈ range n, (i : ℝ) * (p 0 * r ^ i)) * log r := by
    have := key fun j => -log (p j)
    have h2 : entropy p = ∑ i ∈ range n, -log (p i) * (p 0 * r ^ i) := by
      refine HasSum.tsum_eq (this.congr_fun fun j => ?_)
      rw [negMulLog]; ring
    rw [h2, sum_mul]
    have : ∀ i ∈ range n, -log (p i) * (p 0 * r ^ i)
        = -log (p 0) * (p 0 * r ^ i) - (i : ℝ) * (p 0 * r ^ i) * log r := by
      intro i hi
      rw [hr i (by simpa using hi), log_mul hc.ne' (by positivity), log_pow]; ring
    rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, ← mul_sum, e0, mul_one]
  have m1 : ∑ i ∈ range n, (i : ℝ) * (p 0 * r ^ i) = p 0 * ∑ i ∈ range n, (i : ℝ) * r ^ i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have m2 : ∑ i ∈ range n, (i : ℝ) ^ 2 * (p 0 * r ^ i) = p 0 * ∑ i ∈ range n, (i : ℝ) ^ 2 * r ^ i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  simp only [sub_zero, Int.cast_natCast] at hv
  rw [m1, m2] at hv
  rw [m1] at hH
  have hv0 := hp.variance_nonneg
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rcases h1.eq_or_lt with rfl | h1
  · obtain ⟨u1, u2⟩ := unif_sums n
    simp only [one_pow, mul_one, sum_const, card_range, nsmul_eq_mul, log_one, mul_zero,
      sub_zero] at e0 hH hv
    rw [u1, u2] at hv
    have e : p 0 = 1 / n := by field_simp; linarith
    have : variance p = ((n : ℝ) ^ 2 - 1) / 12 := by rw [hv, e]; field_simp; ring
    rw [this, hH, e, one_div, log_inv, neg_neg]
    exact uniform_ineq hn
  · obtain ⟨u0, u1, u2⟩ := geom_sums h1.ne n
    have hR : r ^ n < 1 := pow_lt_one₀ h0.le h1 (by omega)
    have hR' : 1 - r ^ n ≠ 0 := by linarith
    have hr' : 1 - r ≠ 0 := by linarith
    have hR0 : 0 < r ^ n := by positivity
    rw [u0] at e0
    have e : p 0 = (1 - r) / (1 - r ^ n) := by
      rw [eq_div_iff hR']; field_simp at e0; linarith
    have ev : variance p = r / (1 - r) * (r / (1 - r) + 1) -
        n ^ 2 * (r ^ n / (1 - r ^ n) * (r ^ n / (1 - r ^ n) + 1)) := by
      rw [hv, u1, u2, e]
      generalize r ^ n = R at *
      field_simp; ring
    have eH : entropy p = meanEntropy (r / (1 - r)) - meanEntropy (r ^ n / (1 - r ^ n)) := by
      rw [hH, u1, e]
      unfold meanEntropy
      rw [show r / (1 - r) + 1 = 1 / (1 - r) by field_simp; ring,
        show r ^ n / (1 - r ^ n) + 1 = 1 / (1 - r ^ n) by field_simp; ring,
        log_div hr' hR', log_div one_ne_zero hr', log_div one_ne_zero hR',
        log_div h0.ne' hr', log_div hR0.ne' hR', log_one, log_pow]
      generalize r ^ n = R at *
      field_simp; ring
    rw [ev] at hv0 ⊢
    rw [eH]
    exact truncated_ineq h0 h1 hn hv0

lemma geometricLaw_nat (r : ℝ) (n : ℕ) : geometricLaw r n = (1 - r) * r ^ n := by
  simp [geometricLaw]

lemma geometricLaw_neg (r : ℝ) {j : ℤ} (h : j < 0) : geometricLaw r j = 0 := by
  simp [geometricLaw, h]

lemma isLogConcavePMF_geometricLaw {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    IsLogConcavePMF (geometricLaw r) := by
  have hr : 0 < 1 - r := by linarith
  have pos : ∀ j : ℤ, 0 ≤ j → 0 < geometricLaw r j := fun j hj => by
    rw [geometricLaw, ite_eq_left hj]; positivity
  refine ⟨fun j => ?_, ?_, fun j => ?_, fun i j k hij _ hi _ => ?_⟩
  · rcases lt_or_ge j 0 with h | h
    · rw [geometricLaw_neg r h]
    · exact (pos j h).le
  · refine hasSum_of_nat (fun j hj => geometricLaw_neg r hj) ?_
    simp only [geometricLaw_nat]
    have := (hasSum_geometric_of_lt_one h0.le h1).mul_left (1 - r)
    rwa [mul_inv_cancel₀ hr.ne'] at this
  · rcases lt_or_ge (j - 1) 0 with h | h
    · rw [geometricLaw_neg r h, zero_mul]; positivity
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
      rw [show j + 1 = ((n + 2 : ℕ) : ℤ) by push_cast; omega, hn,
        show j = ((n + 1 : ℕ) : ℤ) by push_cast; omega]
      rw [geometricLaw_nat, geometricLaw_nat, geometricLaw_nat]
      exact le_of_eq (by ring)
  · refine pos j (le_trans ?_ hij)
    by_contra h
    rw [geometricLaw_neg r (not_le.1 h)] at hi; exact hi.false

lemma geometricLaw_values {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    variance (geometricLaw r) = r / (1 - r) * (r / (1 - r) + 1) ∧
      entropy (geometricLaw r) = meanEntropy (r / (1 - r)) := by
  have hr : 0 < 1 - r := by linarith
  have hl := isLogConcavePMF_geometricLaw h0 h1
  have hn : ‖r‖ < 1 := by rwa [norm_of_nonneg h0.le]
  have g0 := hasSum_geometric_of_lt_one h0.le h1
  have g1 := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have g2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * r ^ n) (r * (1 + r) / (1 - r) ^ 3) := by
    have := ((hasSum_choose_mul_geometric_of_norm_lt_one 2 hn).mul_left 2).sub
      ((g1.mul_left 3).add (g0.mul_left 2))
    refine hasSum_val (this.congr_fun fun n => ?_) ?_
    · rw [Nat.cast_choose_two]; push_cast; ring
    · field_simp; ring
  have s1 : HasSum (fun j : ℤ => ((j : ℝ) - 0) * geometricLaw r j) ((1 - r) * (r / (1 - r) ^ 2)) :=
    hasSum_of_nat (fun j hj => by rw [geometricLaw_neg r hj, mul_zero])
      ((g1.mul_left (1 - r)).congr_fun fun n => by
        rw [geometricLaw_nat]; push_cast; ring)
  have s2 : HasSum (fun j : ℤ => ((j : ℝ) - 0) ^ 2 * geometricLaw r j)
      ((1 - r) * (r * (1 + r) / (1 - r) ^ 3)) :=
    hasSum_of_nat (fun j hj => by rw [geometricLaw_neg r hj, mul_zero])
      ((g2.mul_left (1 - r)).congr_fun fun n => by
        rw [geometricLaw_nat]; push_cast; ring)
  constructor
  · rw [variance_of_hasSum 0 hl.hasSum_one s1 s2]; field_simp; ring
  · have : HasSum (fun j : ℤ => negMulLog (geometricLaw r j))
        (-log (1 - r) * ((1 - r) * (1 - r)⁻¹) - (1 - r) * log r * (r / (1 - r) ^ 2)) := by
      refine hasSum_of_nat (fun j hj => by rw [geometricLaw_neg r hj, negMulLog_zero]) ?_
      refine (((g0.mul_left (1 - r)).mul_left (-log (1 - r))).sub
        (g1.mul_left ((1 - r) * log r))).congr_fun fun n => ?_
      rw [geometricLaw_nat, negMulLog, log_mul hr.ne' (by positivity), log_pow]; ring
    rw [entropy, this.tsum_eq]
    unfold meanEntropy
    rw [show r / (1 - r) + 1 = 1 / (1 - r) by field_simp; ring, log_div one_ne_zero hr.ne',
      log_div h0.ne' hr.ne', log_one]
    field_simp; ring

end DiscreteEntropy
