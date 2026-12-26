module

public import DiscreteEntropy.Defs
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

/-! Log-concave laws on `ℤ`: the four-point inequality, exponential decay, finiteness of all moments and
of the entropy, and invariance under translation and reflection. -/

namespace DiscreteEntropy
open Real Set Filter Topology

variable {p : ℤ → ℝ}

lemma hasSum_val {f : ℕ → ℝ} {a b : ℝ} (h : HasSum f a) (e : a = b) : HasSum f b := e ▸ h

lemma tendsto_val {f : ℝ → ℝ} {l : Filter ℝ} {a b : ℝ} (h : Tendsto f l (𝓝 a)) (e : a = b) :
    Tendsto f l (𝓝 b) := e ▸ h

/-- The four-point form of log-concavity with interval support. -/
lemma IsLogConcavePMF.four_point (hp : IsLogConcavePMF p) {i j : ℤ} (hij : i ≤ j) :
    p (i - 1) * p (j + 1) ≤ p i * p j := by
  induction j, hij using Int.leInduction with
  | base => simpa [sq] using hp.log_concave i
  | succ j hij ih =>
    have n := hp.nonneg
    rcases (n (i - 1)).eq_or_lt with h | h
    · rw [← h, zero_mul]; exact mul_nonneg (n _) (n _)
    rcases (n (j + 1 + 1)).eq_or_lt with h' | h'
    · rw [← h', mul_zero]; exact mul_nonneg (n _) (n _)
    have a := hp.interval (i - 1) j (j + 1 + 1) (by omega) (by omega) h h'
    have b := hp.interval (i - 1) (j + 1) (j + 1 + 1) (by omega) (by omega) h h'
    have l := hp.log_concave (j + 1)
    rw [show j + 1 - 1 = j by ring] at l
    refine le_of_mul_le_mul_right ?_ (mul_pos a b)
    calc p (i - 1) * p (j + 1 + 1) * (p j * p (j + 1))
        = (p (i - 1) * p (j + 1)) * (p j * p (j + 1 + 1)) := by ring
      _ ≤ (p i * p j) * p (j + 1) ^ 2 :=
          mul_le_mul ih l (mul_nonneg (n _) (n _)) (mul_nonneg (n _) (n _))
      _ = _ := by ring

lemma isLogConcavePMF_of_four_point (n : ∀ j, 0 ≤ p j) (hs : HasSum p 1)
    (h : ∀ i j, i ≤ j → p (i - 1) * p (j + 1) ≤ p i * p j) : IsLogConcavePMF p := by
  refine ⟨n, hs, fun j => by simpa [sq] using h j j le_rfl, ?_⟩
  have key : ∀ d : ℕ, ∀ i k : ℤ, k = i + d → 0 < p i → 0 < p k → ∀ j, i ≤ j → j ≤ k → 0 < p j := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i k hk hi hk' j hij hjk
      rcases hij.eq_or_lt with rfl | hij
      · exact hi
      rcases hjk.eq_or_lt with rfl | hjk
      · exact hk'
      have := h (i + 1) (k - 1) (by omega)
      rw [show i + 1 - 1 = i by ring, show k - 1 + 1 = k by ring] at this
      have q := (mul_pos hi hk').trans_le this
      have a : 0 < p (i + 1) := (n _).lt_of_ne fun e => by rw [← e, zero_mul] at q; exact q.false
      have b : 0 < p (k - 1) := (n _).lt_of_ne fun e => by rw [← e, mul_zero] at q; exact q.false
      exact ih (d - 2) (by omega) (i + 1) (k - 1) (by omega) a b j (by omega) (by omega)
  intro i j k hij hjk
  exact fun a b => key (k - i).toNat i k (by omega) a b j hij hjk

lemma IsLogConcavePMF.le_one (hp : IsLogConcavePMF p) (j : ℤ) : p j ≤ 1 :=
  le_hasSum hp.hasSum_one j fun i _ => hp.nonneg i

lemma IsLogConcavePMF.exists_pos (hp : IsLogConcavePMF p) : ∃ j, 0 < p j := by
  by_contra h
  push Not at h
  have : p = 0 := funext fun j => le_antisymm (h j) (hp.nonneg j)
  have h1 := hp.hasSum_one
  rw [this] at h1
  exact zero_ne_one (hasSum_zero.unique h1)

/-- The law of `X - a`. -/
def shift (a : ℤ) (p : ℤ → ℝ) (j : ℤ) : ℝ := p (j + a)

/-- The law of `-X`. -/
def refl (p : ℤ → ℝ) (j : ℤ) : ℝ := p (-j)

lemma IsLogConcavePMF.shift (hp : IsLogConcavePMF p) (a : ℤ) : IsLogConcavePMF (shift a p) where
  nonneg j := hp.nonneg _
  hasSum_one := (Equiv.addRight a).hasSum_iff.2 hp.hasSum_one
  log_concave j := by
    have := hp.log_concave (j + a)
    simp only [DiscreteEntropy.shift]
    rwa [show j - 1 + a = j + a - 1 by ring, show j + 1 + a = j + a + 1 by ring]
  interval i j k h1 h2 := hp.interval _ _ _ (by omega) (by omega)

lemma IsLogConcavePMF.refl (hp : IsLogConcavePMF p) : IsLogConcavePMF (refl p) where
  nonneg j := hp.nonneg _
  hasSum_one := (Equiv.neg ℤ).hasSum_iff.2 hp.hasSum_one
  log_concave j := by
    have := hp.log_concave (-j)
    simp only [DiscreteEntropy.refl]
    rw [show -(j - 1) = -j + 1 by ring, show -(j + 1) = -j - 1 by ring, mul_comm]
    exact this
  interval i j k h1 h2 a b := hp.interval _ _ _ (by omega) (by omega) b a

/-- Geometric decay on the right. -/
lemma IsLogConcavePMF.decay (hp : IsLogConcavePMF p) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r < 1 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → p n ≤ C * r ^ n := by
  by_cases h : ∃ n : ℕ, p (n + 1) < p n
  · obtain ⟨N, hN⟩ := h
    have hpos : 0 < p N := (hp.nonneg _).trans_lt hN
    set r₀ := p (N + 1) / p N
    have hr0 : 0 ≤ r₀ := div_nonneg (hp.nonneg _) hpos.le
    have hr1 : r₀ < 1 := (div_lt_one hpos).2 hN
    set r := (r₀ + 1) / 2 with hr
    have hrp : 0 < r := by linarith
    have step : ∀ n : ℕ, N ≤ n → p ((n + 1 : ℕ) : ℤ) ≤ r * p n := by
      intro n hn
      have h4 : p N * p (n + 1) ≤ p (N + 1) * p n := by
        rcases hn.eq_or_lt with rfl | hn
        · rw [mul_comm]
        · have := hp.four_point (i := (N : ℤ) + 1) (j := n) (by omega)
          rwa [add_sub_cancel_right] at this
      have h5 : p (n + 1) ≤ r₀ * p n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; linarith
      push_cast
      exact h5.trans (mul_le_mul_of_nonneg_right (by linarith) (hp.nonneg _))
    refine ⟨p N / r ^ N, r, by positivity, hrp, by linarith, N, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => rw [div_mul_cancel₀]; positivity
    | succ n hn ih =>
      refine (step n hn).trans ((mul_le_mul_of_nonneg_left ih hrp.le).trans (le_of_eq ?_))
      ring
  · push Not at h
    refine ⟨0, 1 / 2, le_rfl, by norm_num, by norm_num, 0, fun n _ => ?_⟩
    have mono : Monotone fun n : ℕ => p n := monotone_nat_of_le_succ fun n => by
      push_cast; exact h n
    have lim : Tendsto (fun n : ℕ => p n) atTop (𝓝 0) :=
      (hp.hasSum_one.summable.comp_injective Nat.cast_injective).tendsto_atTop_zero
    simpa using mono.ge_of_tendsto lim n

lemma IsLogConcavePMF.summable_nat (hp : IsLogConcavePMF p) (k : ℕ) :
    Summable fun n : ℕ => (1 + |((n : ℤ) : ℝ)|) ^ k * sqrt (p n) := by
  obtain ⟨C, r, hC, hr0, hr1, N, h⟩ := hp.decay
  have hs1 : sqrt r < 1 := by rw [sqrt_lt' one_pos]; simpa using hr1
  have hs0 : 0 < sqrt r := sqrt_pos.2 hr0
  have h1 : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ k * sqrt r ^ (n + 1) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ k * sqrt r ^ n) 1).2
      (summable_pow_mul_geometric_of_norm_lt_one k (by rwa [norm_of_nonneg hs0.le]))
  refine Summable.of_norm_bounded_eventually_nat (h1.mul_left (sqrt C / sqrt r)) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [norm_of_nonneg (by positivity)]
  have : sqrt (p n) ≤ sqrt C * sqrt r ^ n := by
    have e : sqrt r ^ n = sqrt (r ^ n) := by
      rw [show r ^ n = (sqrt r ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, sq_sqrt hr0.le],
        sqrt_sq (by positivity)]
    rw [e, ← sqrt_mul hC]; exact sqrt_le_sqrt (h n hn)
  calc (1 + |((n : ℤ) : ℝ)|) ^ k * sqrt (p n) ≤ (1 + |((n : ℤ) : ℝ)|) ^ k * (sqrt C * sqrt r ^ n) := by
        gcongr
    _ = _ := by
      rw [abs_of_nonneg (by positivity)]; push_cast; field_simp; ring

/-- `f` grows at most polynomially. -/
def PolyBdd (f : ℤ → ℝ) : Prop := ∃ (C : ℝ) (k : ℕ), ∀ j, |f j| ≤ C * (1 + |(j : ℝ)|) ^ k

namespace PolyBdd
variable {f g : ℤ → ℝ}

lemma const (c : ℝ) : PolyBdd fun _ => c := ⟨|c|, 0, fun _ => by simp⟩

lemma id : PolyBdd fun j => (j : ℝ) := ⟨1, 1, fun j => by simp⟩

lemma nonneg_bound (hf : PolyBdd f) : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ j, |f j| ≤ C * (1 + |(j : ℝ)|) ^ k := by
  obtain ⟨C, k, h⟩ := hf
  exact ⟨C, k, by simpa using (abs_nonneg _).trans (h 0), h⟩

lemma mul (hf : PolyBdd f) (hg : PolyBdd g) : PolyBdd fun j => f j * g j := by
  obtain ⟨C, k, hC, h⟩ := hf.nonneg_bound
  obtain ⟨D, l, hD, h'⟩ := hg.nonneg_bound
  refine ⟨C * D, k + l, fun j => ?_⟩
  rw [abs_mul]
  exact (mul_le_mul (h j) (h' j) (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))

lemma add (hf : PolyBdd f) (hg : PolyBdd g) : PolyBdd fun j => f j + g j := by
  obtain ⟨C, k, hC, h⟩ := hf.nonneg_bound
  obtain ⟨D, l, hD, h'⟩ := hg.nonneg_bound
  refine ⟨C + D, k + l, fun j => (abs_add_le _ _).trans ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + |(j : ℝ)| := by linarith [abs_nonneg (j : ℝ)]
  rw [add_mul]
  refine add_le_add ((h j).trans ?_) ((h' j).trans ?_)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hC
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hD

lemma mono (hf : PolyBdd f) (h : ∀ j, |g j| ≤ |f j|) : PolyBdd g := by
  obtain ⟨C, k, h'⟩ := hf
  exact ⟨C, k, fun j => (h j).trans (h' j)⟩

lemma abs (hf : PolyBdd f) : PolyBdd fun j => |f j| := hf.mono fun j => by simp

lemma sub_const (hf : PolyBdd f) (c : ℝ) : PolyBdd fun j => f j - c := by
  simpa [sub_eq_add_neg] using hf.add (const (-c))

lemma pow (hf : PolyBdd f) (n : ℕ) : PolyBdd fun j => f j ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa [pow_succ] using ih.mul hf

end PolyBdd

lemma IsLogConcavePMF.summable_sqrt (hp : IsLogConcavePMF p) (k : ℕ) :
    Summable fun j : ℤ => (1 + |(j : ℝ)|) ^ k * sqrt (p j) := by
  refine Summable.of_nat_of_neg (hp.summable_nat k) ?_
  refine (hp.refl.summable_nat k).congr fun n => ?_
  simp [DiscreteEntropy.refl]

lemma IsLogConcavePMF.summable_of_le (hp : IsLogConcavePMF p) {f g : ℤ → ℝ} (hf : PolyBdd f) {c : ℝ}
    (h : ∀ j, |g j| ≤ c * (|f j| * sqrt (p j))) : Summable g := by
  obtain ⟨C, k, hC, hf⟩ := hf.nonneg_bound
  refine Summable.of_norm_bounded ((hp.summable_sqrt k).mul_left (|c| * C)) fun j => ?_
  refine (h j).trans ?_
  calc c * (|f j| * sqrt (p j)) ≤ |c| * ((C * (1 + |(j : ℝ)|) ^ k) * sqrt (p j)) := by
        refine mul_le_mul (le_abs_self c) ?_ (by positivity) (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right (hf j) (sqrt_nonneg _)
    _ = _ := by ring

lemma le_sqrt_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ sqrt x := by
  rw [le_sqrt h0 h0]; nlinarith

lemma abs_mul_log_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |x * log x| ≤ 2 * sqrt x := by
  rcases h0.eq_or_lt with rfl | h
  · simp
  have hs := sqrt_pos.2 h
  have := abs_log_mul_self_lt (sqrt x) hs (sqrt_le_one.2 h1)
  have e : x * log x = 2 * sqrt x * (log (sqrt x) * sqrt x) := by
    rw [log_sqrt h0]
    nth_rewrite 1 [← mul_self_sqrt h0]
    ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < 2 * sqrt x)]
  nlinarith

/-- Polynomially bounded functions are summable against `p`. -/
lemma IsLogConcavePMF.summable (hp : IsLogConcavePMF p) {f : ℤ → ℝ} (hf : PolyBdd f) :
    Summable fun j => p j * f j :=
  hp.summable_of_le hf (c := 1) fun j => by
    rw [abs_mul, abs_of_nonneg (hp.nonneg j), one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_sqrt_self (hp.nonneg j) (hp.le_one j)) (abs_nonneg _)

lemma IsLogConcavePMF.summable_log (hp : IsLogConcavePMF p) {f : ℤ → ℝ} (hf : PolyBdd f) :
    Summable fun j => p j * (f j * log (p j)) :=
  hp.summable_of_le hf (c := 2) fun j => by
    rw [show p j * (f j * log (p j)) = f j * (p j * log (p j)) by ring, abs_mul]
    have := mul_le_mul_of_nonneg_left (abs_mul_log_le (hp.nonneg j) (hp.le_one j)) (abs_nonneg (f j))
    linarith

/-- The sums defining the mean, the variance and the entropy of a log-concave law converge. -/
theorem IsLogConcavePMF.finite_moments {p : ℤ → ℝ} (hp : IsLogConcavePMF p) :
    Summable (fun j : ℤ => (j : ℝ) * p j) ∧ Summable (fun j : ℤ => ((j : ℝ) - mean p) ^ 2 * p j) ∧
      Summable (fun j : ℤ => Real.negMulLog (p j)) := by
  refine ⟨(hp.summable PolyBdd.id).congr fun j => mul_comm _ _,
    (hp.summable ((PolyBdd.id.sub_const (mean p)).pow 2)).congr fun j => mul_comm _ _,
    (hp.summable_log (PolyBdd.const (-1))).congr fun j => ?_⟩
  rw [negMulLog]; ring

lemma IsLogConcavePMF.variance_nonneg (hp : IsLogConcavePMF p) : 0 ≤ variance p :=
  tsum_nonneg fun j => mul_nonneg (sq_nonneg _) (hp.nonneg j)

lemma IsLogConcavePMF.entropy_nonneg (hp : IsLogConcavePMF p) : 0 ≤ entropy p :=
  tsum_nonneg fun j => negMulLog_nonneg (hp.nonneg j) (hp.le_one j)

/-- Computation of the variance from sums centred at any point `c`. -/
lemma variance_of_hasSum {A B : ℝ} (c : ℝ) (h0 : HasSum p 1)
    (h1 : HasSum (fun j : ℤ => ((j : ℝ) - c) * p j) A)
    (h2 : HasSum (fun j : ℤ => ((j : ℝ) - c) ^ 2 * p j) B) : variance p = B - A ^ 2 := by
  have e : mean p = A + c := by
    refine HasSum.tsum_eq ?_
    have := h1.add (h0.mul_left c)
    rw [mul_one] at this
    exact this.congr_fun fun j => by ring
  rw [variance, e]
  refine HasSum.tsum_eq ?_
  have := (h2.sub (h1.mul_left (2 * A))).add (h0.mul_left (A ^ 2))
  rw [show B - A ^ 2 = B - 2 * A * A + A ^ 2 * 1 by ring]
  exact this.congr_fun fun j => by ring

lemma entropy_shift (a : ℤ) : entropy (shift a p) = entropy p :=
  (Equiv.addRight a).tsum_eq fun j => negMulLog (p j)

lemma entropy_refl : entropy (refl p) = entropy p :=
  (Equiv.neg ℤ).tsum_eq fun j => negMulLog (p j)

lemma mean_shift (hp : IsLogConcavePMF p) (a : ℤ) : mean (shift a p) = mean p - a := by
  have h1 := hp.finite_moments.1.hasSum
  have := h1.sub (hp.hasSum_one.mul_left (a : ℝ))
  have := (Equiv.addRight a).hasSum_iff.2 this
  rw [mul_one] at this
  refine HasSum.tsum_eq (this.congr_fun fun j => ?_)
  simp [shift]; ring

lemma variance_shift (hp : IsLogConcavePMF p) (a : ℤ) : variance (shift a p) = variance p := by
  refine Eq.trans (tsum_congr fun j => ?_)
    ((Equiv.addRight a).tsum_eq fun j : ℤ => ((j : ℝ) - mean p) ^ 2 * p j)
  rw [mean_shift hp]
  simp only [shift, Equiv.coe_addRight]; push_cast; ring

lemma mean_refl : mean (refl p) = -mean p := by
  rw [mean, ← (Equiv.neg ℤ).tsum_eq, mean, ← tsum_neg]
  exact tsum_congr fun j => by simp [refl]

lemma variance_refl : variance (refl p) = variance p := by
  refine Eq.trans (tsum_congr fun j => ?_)
    ((Equiv.neg ℤ).tsum_eq fun j : ℤ => ((j : ℝ) - mean p) ^ 2 * p j)
  rw [mean_refl]
  simp only [refl, Equiv.neg_apply]; push_cast; ring

end DiscreteEntropy
