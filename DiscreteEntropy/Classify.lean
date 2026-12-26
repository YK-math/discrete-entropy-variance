module

public import DiscreteEntropy.Geometric

@[expose] public section

/-! Classification of log-concave laws whose log-probabilities are affine on the support. -/

namespace DiscreteEntropy
open Real Set Filter Topology

variable {p : ℤ → ℝ}

/-- The log-probabilities are affine on the support. -/
def IsAffine (p : ℤ → ℝ) : Prop :=
  ∀ k, 0 < p (k - 1) → 0 < p (k + 1) → p (k - 1) * p (k + 1) = p k ^ 2

lemma IsAffine.shift (h : IsAffine p) (a : ℤ) : IsAffine (shift a p) := fun k h1 h2 => by
  simp only [DiscreteEntropy.shift] at *
  rw [show k - 1 + a = k + a - 1 by ring] at *
  rw [show k + 1 + a = k + a + 1 by ring] at *
  exact h _ h1 h2

lemma IsAffine.refl (h : IsAffine p) : IsAffine (refl p) := fun k h1 h2 => by
  simp only [DiscreteEntropy.refl] at *
  rw [show -(k - 1) = -k + 1 by ring] at *
  rw [show -(k + 1) = -k - 1 by ring] at *
  rw [mul_comm]; exact h _ h2 h1

lemma IsAffine.ratio (h : IsAffine p) {N : ℕ} (hpos : ∀ n : ℕ, n ≤ N → 0 < p n) :
    ∀ n : ℕ, n ≤ N → p n = p 0 * (p 1 / p 0) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have h0 : 0 < p 0 := by simpa using hpos 0 (by omega)
    match n with
    | 0 => simp
    | 1 => simp; field_simp
    | n + 2 =>
      have h1 : 0 < p 1 := by simpa using hpos 1 (by omega)
      have a := ih n (by omega) (by omega)
      have b := ih (n + 1) (by omega) (by omega)
      have c := h ((n + 1 : ℕ) : ℤ) (by
        rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℕ) by push_cast; ring]; exact hpos n (by omega)) (by
        rw [show ((n + 1 : ℕ) : ℤ) + 1 = (n + 2 : ℕ) by push_cast; ring]; exact hpos _ hn)
      rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℕ) by push_cast; ring,
        show ((n + 1 : ℕ) : ℤ) + 1 = (n + 2 : ℕ) by push_cast; ring, a, b] at c
      have hr : 0 < p 1 / p 0 := by positivity
      have : p 0 * (p 1 / p 0) ^ n ≠ 0 := by positivity
      apply mul_left_cancel₀ this
      rw [c]; ring

/-- If the support contains all of `ℕ`, the law is geometric there. -/
lemma IsAffine.infinite (h : IsAffine p) (hp : IsLogConcavePMF p) (hpos : ∀ n : ℕ, 0 < p n) :
    0 < p 1 / p 0 ∧ p 1 / p 0 < 1 ∧ ∀ n : ℕ, p n = p 0 * (p 1 / p 0) ^ n := by
  have h0 : 0 < p 0 := by simpa using hpos 0
  have h1 : 0 < p 1 := by simpa using hpos 1
  have hr : 0 < p 1 / p 0 := by positivity
  have f : ∀ n : ℕ, p n = p 0 * (p 1 / p 0) ^ n := fun n => h.ratio (N := n) (fun m _ => hpos m) n le_rfl
  refine ⟨hr, ?_, f⟩
  have s : Summable fun n : ℕ => p 0 * (p 1 / p 0) ^ n :=
    (hp.hasSum_one.summable.comp_injective Nat.cast_injective).congr fun n => f n
  have := summable_geometric_iff_norm_lt_one.1 ((summable_mul_left_iff h0.ne').1 s)
  rwa [norm_of_nonneg hr.le] at this

/-- Finite support starting at `0`, nonincreasing. -/
lemma strict_of_finite_aux (hp : IsLogConcavePMF p) (ha : IsAffine p) {N : ℕ} (hN : 1 ≤ N)
    (h0 : 0 < p 0) (hlt : ∀ j < 0, p j = 0) (hNp : 0 < p N) (hgt : ∀ j : ℤ, N < j → p j = 0)
    (hle : p 1 ≤ p 0) : minEntropy (variance p) < entropy p := by
  have pos : ∀ n : ℕ, n ≤ N → 0 < p n := fun n hn =>
    hp.interval 0 n N (by omega) (by omega) h0 hNp
  have h1 : 0 < p 1 := by simpa using pos 1 hN
  exact lt_entropy_of_truncated hp (n := N + 1) (by omega) (r := p 1 / p 0) (by positivity)
    ((div_le_one h0).2 hle) hlt (fun j hj => hgt j (by omega))
    (fun j hj => ha.ratio pos j (by omega))

/-- An affine law with finite support and more than one atom has entropy above the bound. -/
theorem strict_of_finite (hp : IsLogConcavePMF p) (ha : IsAffine p) {a b : ℤ} (hab : a < b)
    (h1 : 0 < p a) (h2 : 0 < p b) (hlt : ∀ j < a, p j = 0) (hgt : ∀ j, b < j → p j = 0) :
    minEntropy (variance p) < entropy p := by
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - a by omega)
  have hb : b = N + a := by omega
  have q1 : 0 < shift a p 0 := by simpa [shift] using h1
  have q2 : 0 < shift a p N := by simpa [shift, ← hb] using h2
  rcases le_total (p (a + 1)) (p a) with hle | hle
  · have := strict_of_finite_aux (hp.shift a) (ha.shift a) (N := N) (by omega) q1
      (fun j hj => hlt _ (by omega)) q2 (fun j hj => hgt _ (by omega))
      (by simpa [shift, add_comm] using hle)
    rwa [variance_shift hp, entropy_shift] at this
  · -- reflect
    have hq := hp.refl.shift (-b)
    have f := (ha.shift a).ratio (N := N) fun n hn => (hp.shift a).interval 0 n N (by omega)
      (by omega) q1 q2
    have hr : 1 ≤ shift a p 1 / shift a p 0 := by
      rw [one_le_div q1]; simpa [shift, add_comm] using hle
    have := strict_of_finite_aux hq (ha.refl.shift (-b)) (N := N) (by omega)
      (by simpa [shift, refl] using h2) (fun j hj => hgt _ (by omega))
      (by simp only [shift, refl]; rwa [show -((N : ℤ) + -b) = a by omega])
      (fun j hj => hlt _ (by omega)) (by
        simp only [shift, refl]
        have e1 := f N le_rfl
        have e2 := f (N - 1) (by omega)
        simp only [shift] at e1 e2 q1 hr
        rw [show -(1 + -b) = ((N - 1 : ℕ) : ℤ) + a by omega, show -(0 + -b) = (N : ℤ) + a by omega,
          e1, e2]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) q1.le)
    rwa [variance_shift hp.refl, entropy_shift, variance_refl, entropy_refl] at this

lemma geometric_of_half_line (hp : IsLogConcavePMF p) (ha : IsAffine p) {a : ℤ}
    (hlt : ∀ j < a, p j = 0) (hpos : ∀ j, a ≤ j → 0 < p j) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ j, p j = geometricLaw r (j - a) := by
  obtain ⟨r0, r1, f⟩ := (ha.shift a).infinite (hp.shift a) fun n => hpos _ (by omega)
  set r := shift a p 1 / shift a p 0
  have s := hasSum_of_nat (f := shift a p) (fun j hj => hlt _ (by omega))
    (((hasSum_geometric_of_lt_one r0.le r1).mul_left (shift a p 0)).congr_fun fun n => f n)
  have e := s.unique (hp.shift a).hasSum_one
  have hr : 1 - r ≠ 0 := by linarith
  have e : shift a p 0 = 1 - r := by field_simp at e; linarith
  refine ⟨r, r0, r1, fun j => ?_⟩
  rcases lt_or_ge j a with h | h
  · rw [hlt j h, geometricLaw_neg r (by omega)]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - a by omega)
    have := f n
    rw [e] at this
    rw [hn, geometricLaw_nat, ← this, shift, ← hn, sub_add_cancel]

/-- An affine law with positive variance is geometric or satisfies the strict inequality. -/
theorem strict_or_geometric (hp : IsLogConcavePMF p) (ha : IsAffine p) (hV : 0 < variance p) :
    minEntropy (variance p) < entropy p ∨ IsGeometric p := by
  obtain ⟨c, hc⟩ := hp.exists_pos
  have z : ∀ j, ¬ 0 < p j → p j = 0 := fun j h => le_antisymm (not_lt.1 h) (hp.nonneg j)
  by_cases lo : ∃ b, ∀ j, 0 < p j → b ≤ j
  · obtain ⟨a, ha1, ha2⟩ := Int.exists_least_of_bdd lo ⟨c, hc⟩
    by_cases hi : ∃ b, ∀ j, 0 < p j → j ≤ b
    · obtain ⟨b, hb1, hb2⟩ := Int.exists_greatest_of_bdd hi ⟨c, hc⟩
      left
      rcases (ha2 b hb1).eq_or_lt with h | h
      · -- a single atom
        exfalso
        have hz : ∀ j, j ≠ a → p j = 0 := fun j hj => z j fun q => hj (by
          have := ha2 j q; have := hb2 j q; omega)
        have m : mean p = a := by
          rw [mean, tsum_eq_single a fun j hj => by rw [hz j hj, mul_zero]]
          have := hp.hasSum_one.unique (hasSum_single a hz)
          rw [← this, mul_one]
        have : variance p = 0 := by
          rw [variance, tsum_eq_single a fun j hj => by rw [hz j hj, mul_zero], m]; simp
        linarith
      · exact strict_of_finite hp ha h ha1 hb1
          (fun j hj => z j fun q => by have := ha2 j q; omega)
          (fun j hj => z j fun q => by have := hb2 j q; omega)
    · right
      push Not at hi
      obtain ⟨r, r0, r1, f⟩ := geometric_of_half_line hp ha (a := a)
        (fun j hj => z j fun q => by have := ha2 j q; omega) fun j hj => by
          obtain ⟨l, l1, l2⟩ := hi j
          exact hp.interval a j l hj l2.le ha1 l1
      exact ⟨r, r0, r1, a, Or.inl f⟩
  · push Not at lo
    by_cases hi : ∃ b, ∀ j, 0 < p j → j ≤ b
    · obtain ⟨b, hb1, hb2⟩ := Int.exists_greatest_of_bdd hi ⟨c, hc⟩
      right
      obtain ⟨r, r0, r1, f⟩ := geometric_of_half_line hp.refl ha.refl (a := -b)
        (fun j hj => z _ fun q => by have := hb2 _ q; omega) fun j hj => by
          obtain ⟨l, l1, l2⟩ := lo (-j)
          exact hp.interval l (-j) b l2.le (by omega) l1 hb1
      refine ⟨r, r0, r1, b, Or.inr fun j => ?_⟩
      have := f (-j)
      rwa [refl, neg_neg, show -j - -b = b - j by ring] at this
    · exfalso
      push Not at hi
      have pos : ∀ j, 0 < p j := fun j => by
        obtain ⟨l, l1, l2⟩ := lo j
        obtain ⟨m, m1, m2⟩ := hi j
        exact hp.interval l j m l2.le m2.le l1 m1
      have a1 := (ha.infinite hp fun n => pos _).2.1
      have a2 := (ha.refl.infinite hp.refl fun n => pos _).2.1
      have e := ha 0 (pos _) (pos _)
      simp only [refl, neg_zero] at a2
      rw [div_lt_one (pos _)] at a1 a2
      norm_num at e
      nlinarith [pos 0, pos 1, pos (-1)]

end DiscreteEntropy
