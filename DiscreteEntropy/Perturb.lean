module

public import DiscreteEntropy.Calc
public import DiscreteEntropy.LogConcave
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section

/-! If a log-concave law with positive variance minimizes `entropy - minEntropy (variance)` among
log-concave laws with smaller support, then its log-probabilities are affine on its support. -/

namespace DiscreteEntropy
open Real Set Filter Topology

variable {p : ℤ → ℝ}

/-- The perturbation direction: affine on each side of `k`. -/
noncomputable def dir (a b c : ℝ) (k j : ℤ) : ℝ := a + b * j + c * max ((j : ℝ) - k) 0

/-- The perturbation factor. -/
noncomputable def factor (h : ℤ → ℝ) (s : ℝ) (j : ℤ) : ℝ := max (1 + s * h j) 0

lemma polyBdd_dir (a b c : ℝ) (k : ℤ) : PolyBdd (dir a b c k) := by
  refine ((PolyBdd.const a).add ((PolyBdd.const b).mul PolyBdd.id)).add
    ((PolyBdd.const c).mul ((PolyBdd.id.sub_const k).mono fun j => ?_))
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

lemma factor_nonneg (h : ℤ → ℝ) (s : ℝ) (j : ℤ) : 0 ≤ factor h s j := le_max_right _ _

lemma factor_remainder (t : ℝ) : |max (1 + t) 0 - 1 - t| ≤ |t| ^ 3 := by
  rcases le_total 0 (1 + t) with h | h
  · rw [max_eq_left h]; simp
  · rw [max_eq_right h, abs_of_nonneg (by linarith), abs_of_neg (by linarith)]
    nlinarith [sq_nonneg (t + 1), sq_nonneg t]

lemma factor_log (t : ℝ) :
    t + t ^ 2 / 2 - |t| ^ 3 ≤ max (1 + t) 0 * log (max (1 + t) 0) := by
  rcases le_or_gt (1 + t) 0 with h | h
  · rw [max_eq_right h, zero_mul, abs_of_neg (by linarith)]
    nlinarith [sq_nonneg (t + 1), sq_nonneg t]
  rw [max_eq_left h.le]
  rcases le_or_gt 0 t with h0 | h0
  · have := le_log_one_add_of_nonneg h0
    rw [abs_of_nonneg h0]
    have h2 := mul_le_mul_of_nonneg_left this h.le
    refine le_trans ?_ h2
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [pow_nonneg h0 3, pow_nonneg h0 4]
  · have := log_lt_half (one_lt_inv₀ h |>.2 (by linarith))
    rw [inv_inv, log_inv] at this
    have h2 := mul_lt_mul_of_pos_left this h
    have e : (1 + t) * (((1 + t)⁻¹ - (1 + t)) / 2) = (1 - (1 + t) ^ 2) / 2 := by field_simp
    rw [e] at h2
    have := pow_nonneg (abs_nonneg t) 3
    nlinarith

/-- First-order expansion of the perturbed sums with a cubic error. -/
lemma expand {h g : ℤ → ℝ} (hp : ∀ j, 0 ≤ p j) (s0 : Summable fun j => p j * g j)
    (s1 : Summable fun j => p j * (h j * g j)) (s3 : Summable fun j => p j * (|h j| ^ 3 * |g j|)) :
    ∃ K : ℝ, ∀ s, Summable (fun j => p j * (factor h s j * g j)) ∧
      |(∑' j, p j * (factor h s j * g j)) - (∑' j, p j * g j) - s * ∑' j, p j * (h j * g j)|
        ≤ K * |s| ^ 3 := by
  refine ⟨∑' j, p j * (|h j| ^ 3 * |g j|), fun s => ?_⟩
  have bd : ∀ j, ‖p j * ((factor h s j - 1 - s * h j) * g j)‖ ≤
      |s| ^ 3 * (p j * (|h j| ^ 3 * |g j|)) := fun j => by
    rw [norm_mul, norm_mul, norm_of_nonneg (hp j), norm_eq_abs, norm_eq_abs]
    have := factor_remainder (s * h j)
    rw [abs_mul, mul_pow] at this
    calc p j * (|factor h s j - 1 - s * h j| * |g j|)
        ≤ p j * (|s| ^ 3 * |h j| ^ 3 * |g j|) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (abs_nonneg _)) (hp j)
      _ = _ := by ring
  have sr := Summable.of_norm_bounded (s3.mul_left (|s| ^ 3)) bd
  have tot := (s0.hasSum.add (s1.hasSum.mul_left s)).add sr.hasSum
  have tot' : HasSum (fun j => p j * (factor h s j * g j)) _ := tot.congr_fun fun j => by ring
  refine ⟨tot'.summable, ?_⟩
  rw [tot'.tsum_eq]
  have := tsum_of_norm_bounded (s3.hasSum.mul_left (|s| ^ 3)) bd
  rw [norm_eq_abs] at this
  rw [show ∀ a b c : ℝ, a + b + c - a - b = c by intros; ring]
  linarith

lemma tendsto_of_cubic {f : ℝ → ℝ} {K : ℝ} (h : ∀ s, |f s| ≤ K * |s| ^ 3) :
    Tendsto (fun s => f s / s ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have l : Tendsto (fun s : ℝ => K * |s|) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => K * |s| := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ l
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : 0 < |s| := abs_pos.2 hs
  rw [norm_div, norm_eq_abs, norm_eq_abs, abs_pow, div_le_iff₀ (by positivity)]
  exact (h s).trans (le_of_eq (by ring))

lemma pos_between {A B m u v : ℝ} (hA : 0 < A) (hB : 0 < B) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : 0 < u + v) (h : (u + v) * m = u * A + v * B) : 0 < m := by
  have : 0 < u * A + v * B := by
    rcases hu.eq_or_lt with rfl | hu
    · have : 0 < v := by linarith
      positivity
    · positivity
  rw [← h] at this
  exact (mul_pos_iff_of_pos_left huv).1 this

/-- For small `s` the perturbed law is log-concave. -/
lemma eventually_logConcave (hp : IsLogConcavePMF p) {k : ℤ} (hk : 0 < p k)
    (hlt : p (k - 1) * p (k + 1) < p k ^ 2) (a b c : ℝ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), Summable (fun j => p j * factor (dir a b c k) s j) →
      0 < ∑' j, p j * factor (dir a b c k) s j ∧
      IsLogConcavePMF fun j => p j * factor (dir a b c k) s j /
        ∑' j, p j * factor (dir a b c k) s j := by
  set h := dir a b c k with hh
  have cf : ∀ j, Continuous fun s => factor h s j := fun j => by unfold factor; fun_prop
  have f0 : ∀ j, factor h 0 j = 1 := fun j => by simp [factor]
  have e1 : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < 1 + s * h k := by
    have : Continuous fun s : ℝ => 1 + s * h k := by fun_prop
    exact (this.tendsto 0).eventually (lt_mem_nhds (by simp))
  have e2 : ∀ᶠ s in 𝓝 (0 : ℝ), p (k - 1) * factor h s (k - 1) * (p (k + 1) * factor h s (k + 1)) <
      (p k * factor h s k) ^ 2 := by
    have c1 := cf (k - 1)
    have c2 := cf (k + 1)
    have c3 := cf k
    refine Tendsto.eventually_lt (((continuous_const.mul c1).mul (continuous_const.mul c2)).tendsto 0)
      (((continuous_const.mul c3).pow 2).tendsto 0) ?_
    simpa [f0] using hlt
  filter_upwards [e1, e2] with s h1 h2 hs
  have hn : ∀ j, 0 ≤ p j * factor h s j := fun j => mul_nonneg (hp.nonneg j) (factor_nonneg _ _ _)
  have hkpos : 0 < p k * factor h s k := mul_pos hk (lt_max_of_lt_left h1)
  have hZ : 0 < ∑' j, p j * factor h s j := hs.tsum_pos hn k hkpos
  have fpos : ∀ j, 0 < factor h s j ↔ 0 < 1 + s * h j := fun j => by simp [factor]
  have posiff : ∀ j, 0 < p j * factor h s j ↔ 0 < p j ∧ 0 < factor h s j := fun j => by
    constructor
    · intro q
      have := q.ne'
      rw [mul_ne_zero_iff] at this
      exact ⟨(hp.nonneg j).lt_of_ne' this.1, (factor_nonneg _ _ _).lt_of_ne' this.2⟩
    · exact fun q => mul_pos q.1 q.2
  refine ⟨hZ, fun j => div_nonneg (hn j) hZ.le, ?_, fun j => ?_, fun i j l hij hjl hi hl => ?_⟩
  · simpa [div_self hZ.ne'] using hs.hasSum.div_const (∑' j, p j * factor h s j)
  · rw [div_mul_div_comm, div_pow, ← sq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    by_cases hj : j = k
    · subst hj; exact h2.le
    have aff : h (j - 1) + h (j + 1) = 2 * h j := by
      simp only [hh, dir]; push_cast
      rcases lt_or_gt_of_ne hj with hj | hj
      · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
        rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring
      · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hj
        rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    have ff : factor h s (j - 1) * factor h s (j + 1) ≤ factor h s j ^ 2 := by
      by_cases q1 : 0 < factor h s (j - 1)
      · by_cases q2 : 0 < factor h s (j + 1)
        · rw [fpos] at q1 q2
          have this : 1 + s * h j = ((1 + s * h (j - 1)) + (1 + s * h (j + 1))) / 2 := by
            linear_combination -s / 2 * aff
          have q3 : 0 < 1 + s * h j := by linarith
          unfold factor
          rw [max_eq_left q1.le, max_eq_left q2.le, max_eq_left q3.le]
          rw [this]; nlinarith [sq_nonneg ((1 + s * h (j - 1)) - (1 + s * h (j + 1)))]
        · rw [le_antisymm (not_lt.1 q2) (factor_nonneg _ _ _), mul_zero]; positivity
      · rw [le_antisymm (not_lt.1 q1) (factor_nonneg _ _ _), zero_mul]; positivity
    calc p (j - 1) * factor h s (j - 1) * (p (j + 1) * factor h s (j + 1))
        = (p (j - 1) * p (j + 1)) * (factor h s (j - 1) * factor h s (j + 1)) := by ring
      _ ≤ p j ^ 2 * factor h s j ^ 2 := mul_le_mul (hp.log_concave j) ff
          (mul_nonneg (factor_nonneg _ _ _) (factor_nonneg _ _ _)) (sq_nonneg _)
      _ = _ := by ring
  · rw [div_pos_iff_of_pos_right hZ, posiff, fpos] at hi hl ⊢
    refine ⟨hp.interval i j l hij hjl hi.1 hl.1, ?_⟩
    rcases le_total j k with hjk | hjk
    · rcases hjk.eq_or_lt with rfl | hjk'
      · exact h1
      have a1 : (i : ℝ) ≤ j := by exact_mod_cast hij
      have a2 : (j : ℝ) < k := by exact_mod_cast hjk'
      refine pos_between hi.2 h1 (u := (k : ℝ) - j) (v := (j : ℝ) - i) (by linarith) (by linarith)
        (by linarith) ?_
      simp only [hh, dir]
      rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self, max_self]; ring
    · rcases hjk.eq_or_lt with rfl | hjk'
      · exact h1
      have a1 : (j : ℝ) ≤ l := by exact_mod_cast hjl
      have a2 : (k : ℝ) < j := by exact_mod_cast hjk'
      refine pos_between h1 hl.2 (u := (l : ℝ) - j) (v := (j : ℝ) - k) (by linarith) (by linarith)
        (by linarith) ?_
      simp only [hh, dir]
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ (j : ℝ) - k),
        max_eq_left (by linarith : (0 : ℝ) ≤ (l : ℝ) - k), sub_self, max_self]; ring

/-- There is a nonzero direction orthogonal to two given functionals, the first of which is
normalized on constants. -/
lemma exists_direction (m e v w x : ℝ) : ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
    a + b * m + c * e = 0 ∧ a * v + b * w + c * x = 0 := by
  by_cases h : w - m * v = 0 ∧ x - e * v = 0
  · exact ⟨-m, 1, 0, by simp, by ring, by linear_combination h.1⟩
  · refine ⟨-m * (x - e * v) + e * (w - m * v), x - e * v, -(w - m * v), ?_, by ring, by ring⟩
    by_contra hc
    push Not at hc
    exact h ⟨by linarith [hc.2.2], hc.2.1⟩

/-- A minimizer has no strict kink inside its support. -/
theorem affine_of_minimizer (hp : IsLogConcavePMF p) (hV : 0 < variance p)
    (hmin : ∀ q, IsLogConcavePMF q → (∀ j, p j = 0 → q j = 0) →
      entropy p - minEntropy (variance p) ≤ entropy q - minEntropy (variance q))
    {k : ℤ} (h1 : 0 < p (k - 1)) (h2 : 0 < p (k + 1)) : p (k - 1) * p (k + 1) = p k ^ 2 := by
  by_contra hne
  have hlt := (hp.log_concave k).lt_of_ne hne
  have hk : 0 < p k := hp.interval _ _ _ (by omega) (by omega) h1 h2
  set μ := mean p with hμ
  set V := variance p with hVd
  set H := entropy p with hH
  have px : PolyBdd fun j : ℤ => (j : ℝ) - μ := PolyBdd.id.sub_const μ
  have px2 : PolyBdd fun j : ℤ => ((j : ℝ) - μ) ^ 2 := px.pow 2
  have pone : PolyBdd fun _ : ℤ => (1 : ℝ) := PolyBdd.const 1
  have pmax : PolyBdd fun j : ℤ => max ((j : ℝ) - k) 0 := by
    refine (polyBdd_dir 0 0 1 k).mono fun j => by simp [dir]
  -- the direction
  obtain ⟨a, b, c, habc, o1, o2⟩ := exists_direction (∑' j, p j * (j : ℝ))
    (∑' j, p j * max ((j : ℝ) - k) 0) V (∑' j, p j * ((j : ℝ) * ((j : ℝ) - μ) ^ 2))
    (∑' j, p j * (max ((j : ℝ) - k) 0 * ((j : ℝ) - μ) ^ 2))
  set h := dir a b c k with hh
  have ph : PolyBdd h := polyBdd_dir a b c k
  have hVs : HasSum (fun j => p j * ((j : ℝ) - μ) ^ 2) V := by
    have := (hp.summable px2).hasSum
    rwa [show (∑' j, p j * ((j : ℝ) - μ) ^ 2) = V from tsum_congr fun j => mul_comm _ _] at this
  have Eh : ∑' j, p j * (h j * 1) = 0 := by
    have := ((hp.hasSum_one.mul_left a).add ((hp.summable PolyBdd.id).hasSum.mul_left b)).add
      ((hp.summable pmax).hasSum.mul_left c)
    rw [mul_one, o1] at this
    exact (this.congr_fun fun j => by simp only [hh, dir]; ring).tsum_eq
  have Eh2 : ∑' j, p j * (h j * ((j : ℝ) - μ) ^ 2) = 0 := by
    have := ((hVs.mul_left a).add ((hp.summable (PolyBdd.id.mul px2)).hasSum.mul_left b)).add
      ((hp.summable (pmax.mul px2)).hasSum.mul_left c)
    rw [o2] at this
    exact (this.congr_fun fun j => by simp only [hh, dir]; ring).tsum_eq
  have Ex : ∑' j, p j * ((j : ℝ) - μ) = 0 := by
    have := (hp.summable PolyBdd.id).hasSum.sub (hp.hasSum_one.mul_left μ)
    rw [mul_one, show (∑' j, p j * (j : ℝ)) = μ from tsum_congr fun j => mul_comm _ _,
      sub_self] at this
    exact (this.congr_fun fun j => by ring).tsum_eq
  set σ := ∑' j, p j * h j ^ 2 with hσ
  set κ := ∑' j, p j * (h j * ((j : ℝ) - μ)) with hκ
  have sσ := (hp.summable (ph.pow 2)).hasSum
  have sκ := (hp.summable (ph.mul px)).hasSum
  have σpos : 0 < σ := by
    have hn : ∀ j, 0 ≤ p j * h j ^ 2 := fun j => mul_nonneg (hp.nonneg j) (sq_nonneg _)
    by_contra hc
    have hz : ∀ j, 0 < p j → h j = 0 := fun j hj => by
      by_contra hne
      exact hc (sσ.summable.tsum_pos hn j (by positivity))
    have z1 := hz _ h1
    have z2 := hz _ hk
    have z3 := hz _ h2
    simp only [hh, dir] at z1 z2 z3
    push_cast at z1 z2 z3
    rw [max_eq_right (by linarith)] at z1
    rw [sub_self, max_self] at z2
    rw [max_eq_left (by linarith)] at z3
    have hb : b = 0 := by linarith
    have ha : a = 0 := by rw [hb] at z2; linarith
    have hc : c = 0 := by rw [hb] at z2 z3; linarith
    simp [ha, hb, hc] at habc
  have cs : κ ^ 2 ≤ V * σ := by
    have := (sσ.sub (sκ.mul_left (2 * (κ / V)))).add (hVs.mul_left ((κ / V) ^ 2))
    have := this.nonneg fun j => by
      have : 0 ≤ p j * (h j - κ / V * ((j : ℝ) - μ)) ^ 2 := mul_nonneg (hp.nonneg j) (sq_nonneg _)
      linarith [show p j * (h j - κ / V * ((j : ℝ) - μ)) ^ 2 = p j * h j ^ 2 - 2 * (κ / V) *
        (p j * (h j * ((j : ℝ) - μ))) + (κ / V) ^ 2 * (p j * ((j : ℝ) - μ) ^ 2) by ring]
    have e : σ - 2 * (κ / V) * κ + (κ / V) ^ 2 * V = σ - κ ^ 2 / V := by field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ hV] at this
    linarith
  -- expansions
  have p3 : ∀ {g : ℤ → ℝ}, PolyBdd g → PolyBdd fun j => |h j| ^ 3 * |g j| :=
    fun hg => (ph.abs.pow 3).mul hg.abs
  obtain ⟨K0, x0⟩ := expand (h := h) hp.nonneg (hp.summable pone) (hp.summable (ph.mul pone))
    (hp.summable (p3 pone))
  obtain ⟨K1, x1⟩ := expand (h := h) hp.nonneg (hp.summable px) (hp.summable (ph.mul px))
    (hp.summable (p3 px))
  obtain ⟨K2, x2⟩ := expand (h := h) hp.nonneg (hp.summable px2) (hp.summable (ph.mul px2))
    (hp.summable (p3 px2))
  have slog : Summable fun j => p j * (|h j| ^ 3 * |log (p j)|) := by
    refine (hp.summable_log ((ph.abs.pow 3).mul (PolyBdd.const (-1)))).congr fun j => ?_
    rw [abs_of_nonpos (log_nonpos (hp.nonneg j) (hp.le_one j))]; ring
  obtain ⟨K3, x3⟩ := expand (h := h) (g := fun j => log (p j)) hp.nonneg
    ((hp.summable_log pone).congr fun j => by rw [one_mul]) (hp.summable_log ph) slog
  set ℓ := ∑' j, p j * (h j * log (p j)) with hℓ
  have eH : ∑' j, p j * log (p j) = -H := by
    rw [hH, entropy, ← tsum_neg]; exact tsum_congr fun j => by rw [negMulLog]; ring
  have e1 : ∑' j, p j * (1 : ℝ) = 1 := by simpa using hp.hasSum_one.tsum_eq
  rw [Eh, e1] at x0
  rw [Ex] at x1
  rw [Eh2, hVs.tsum_eq] at x2
  rw [eH] at x3
  set Z : ℝ → ℝ := fun s => ∑' j, p j * (factor h s j * 1) with hZ
  set B : ℝ → ℝ := fun s => ∑' j, p j * (factor h s j * ((j : ℝ) - μ)) with hB
  set C : ℝ → ℝ := fun s => ∑' j, p j * (factor h s j * ((j : ℝ) - μ) ^ 2) with hC
  set L : ℝ → ℝ := fun s => ∑' j, p j * (factor h s j * log (p j)) with hL
  set K4 := ∑' j, p j * |h j| ^ 3 with hK4
  have t0 := tendsto_of_cubic (fun s => (x0 s).2)
  have t1 := tendsto_of_cubic (fun s => (x1 s).2)
  have t2 := tendsto_of_cubic (fun s => (x2 s).2)
  have t3 := tendsto_of_cubic (fun s => (x3 s).2)
  set z : ℝ → ℝ := fun s => (Z s - 1 - s * 0) / s ^ 2 with hz
  set β : ℝ → ℝ := fun s => (B s - 0 - s * κ) / s ^ 2 with hβ
  set γ : ℝ → ℝ := fun s => (C s - V - s * 0) / s ^ 2 with hγ
  set lam : ℝ → ℝ := fun s => (L s - -H - s * ℓ) / s ^ 2 with hlam
  let ν : ℝ → ℝ := fun s => (γ s - V * z s) / Z s - ((κ + s * β s) / Z s) ^ 2
  let η : ℝ → ℝ := fun s => z s - H * z s / Z s + s * ℓ * z s / Z s
    - (lam s + σ / 2 - K4 * |s|) / Z s
  let Φ : ℝ → ℝ := fun s => η s - dslope minEntropy V (V + s ^ 2 * ν s) * ν s
  have ts : Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have tZ : Tendsto Z (𝓝[≠] 0) (𝓝 1) := by
    have : Tendsto (fun s => 1 + s ^ 2 * z s) (𝓝[≠] 0) (𝓝 (1 + 0 ^ 2 * 0)) :=
      ((ts.pow 2).mul t0).const_add 1
    norm_num at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : s ≠ 0 := hs
    simp only [hz]; field_simp; ring
  have tν : Tendsto ν (𝓝[≠] 0) (𝓝 (-κ ^ 2)) := by
    have := ((t2.sub (t0.const_mul V)).div tZ one_ne_zero).sub
      ((((ts.mul t1).const_add κ).div tZ one_ne_zero).pow 2)
    refine tendsto_val this ?_
    ring
  have tη : Tendsto η (𝓝[≠] 0) (𝓝 (-(σ / 2))) := by
    have ta : Tendsto (fun s : ℝ => |s|) (𝓝[≠] 0) (𝓝 0) := by simpa using ts.abs
    have := ((t0.sub ((t0.const_mul H).div tZ one_ne_zero)).add
      (((ts.mul_const ℓ).mul t0).div tZ one_ne_zero)).sub
      (((t3.add_const (σ / 2)).sub (ta.const_mul K4)).div tZ one_ne_zero)
    refine tendsto_val this ?_
    ring
  have hder := hasDerivAt_minEntropy hV
  have tΦ : Tendsto Φ (𝓝[≠] 0) (𝓝 (-(σ / 2) - slope V * -κ ^ 2)) := by
    have c1 : ContinuousAt (dslope minEntropy V) V := continuousAt_dslope_same.2 hder.differentiableAt
    have c2 : Tendsto (fun s => V + s ^ 2 * ν s) (𝓝[≠] 0) (𝓝 V) := by
      have := ((ts.pow 2).mul tν).const_add V
      refine tendsto_val this ?_; ring
    have c3 := c1.tendsto.comp c2
    rw [dslope_same, hder.deriv] at c3
    exact tη.sub (c3.mul tν)
  -- the inequality for small `s`
  have ev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 ≤ -(s * ℓ) + s ^ 2 * Φ s := by
    filter_upwards [(eventually_logConcave hp hk hlt a b c).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s hs hs0
    have hs0 : s ≠ 0 := hs0
    have eZ : ∑' j, p j * factor h s j = Z s := tsum_congr fun j => by rw [mul_one]
    have sZ : HasSum (fun j => p j * factor h s j) (Z s) := by
      rw [← eZ]; exact ((x0 s).1.congr fun j => by rw [mul_one]).hasSum
    obtain ⟨hZpos, hq⟩ := hs sZ.summable
    rw [eZ] at hZpos hq
    have hZne := hZpos.ne'
    have m := hmin _ hq fun j hj => by rw [hj, zero_mul, zero_div]
    -- the variance
    have sB := (x1 s).1.hasSum
    have sC := (x2 s).1.hasSum
    have ev : variance (fun j => p j * factor h s j / Z s) = V + s ^ 2 * ν s := by
      rw [variance_of_hasSum μ hq.hasSum_one
        ((sB.div_const (Z s)).congr_fun fun j => by ring)
        ((sC.div_const (Z s)).congr_fun fun j => by ring)]
      change C s / Z s - (B s / Z s) ^ 2 = _
      have eZ : Z s = 1 + s ^ 2 * z s := by simp only [hz]; field_simp; ring
      have eB : B s = s * κ + s ^ 2 * β s := by simp only [hβ]; field_simp; ring
      have eC : C s = V + s ^ 2 * γ s := by simp only [hγ]; field_simp; ring
      simp only [ν]
      rw [eB, eC]
      field_simp
      rw [eZ]; ring
    -- the entropy
    have sL := (x3 s).1.hasSum
    have pf : PolyBdd (factor h s) := by
      refine (((ph.mul (PolyBdd.const s)).abs).add pone).mono fun j => ?_
      rw [abs_of_nonneg (factor_nonneg _ _ _), abs_of_nonneg (by positivity)]
      refine max_le ?_ (by positivity)
      rw [mul_comm]; linarith [le_abs_self (h j * s)]
    have pfl : PolyBdd fun j => factor h s j * log (factor h s j) := by
      refine ((pf.pow 2).add pone).mono fun j => ?_
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ factor h s j ^ 2 + 1)]
      have h0 := factor_nonneg h s j
      rcases le_total (factor h s j) 1 with h1 | h1
      · rcases h0.eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · have := abs_log_mul_self_lt _ h0 h1
          rw [mul_comm]; nlinarith
      · have h3 := log_nonneg h1
        have h4 := log_le_sub_one_of_pos (show 0 < factor h s j by linarith)
        rw [abs_of_nonneg (mul_nonneg h0 h3)]; nlinarith
    have sE := (hp.summable pfl).hasSum
    set E := ∑' j, p j * (factor h s j * log (factor h s j)) with hE
    have hEge : s ^ 2 * (σ / 2) - s ^ 2 * (K4 * |s|) ≤ E := by
      have s1 := (hp.summable (ph.mul pone)).hasSum
      rw [Eh] at s1
      have := ((s1.mul_left s).add (sσ.mul_left (s ^ 2 / 2))).sub
        ((hp.summable (ph.abs.pow 3)).hasSum.mul_left (|s| ^ 3))
      have := hasSum_le (fun j => ?_) this sE
      · refine le_trans (le_of_eq ?_) this
        rw [show |s| ^ 3 = s ^ 2 * |s| by rw [← sq_abs]; ring]
        change _ = s * 0 + s ^ 2 / 2 * σ - s ^ 2 * |s| * K4
        ring
      · have := mul_le_mul_of_nonneg_left (factor_log (s * h j)) (hp.nonneg j)
        refine le_trans (le_of_eq ?_) this
        rw [abs_mul]; ring
    have eEnt : entropy (fun j => p j * factor h s j / Z s) = log (Z s) - (L s + E) / Z s := by
      have := (sZ.mul_left (log (Z s) / Z s)).sub ((sL.add sE).div_const (Z s))
      rw [div_mul_cancel₀ _ hZne] at this
      refine HasSum.tsum_eq (this.congr_fun fun j => ?_)
      rcases (hp.nonneg j).eq_or_lt with h0 | h0
      · simp only [← h0]; norm_num
      rcases (factor_nonneg h s j).eq_or_lt with h0' | h0'
      · simp only [← h0']; norm_num
      rw [negMulLog, log_div (by positivity) hZne, log_mul h0.ne' h0'.ne']; ring
    have hEnt : entropy (fun j => p j * factor h s j / Z s) ≤ H - s * ℓ + s ^ 2 * η s := by
      rw [eEnt]
      have l1 := log_le_sub_one_of_pos hZpos
      have l2 : (L s + (s ^ 2 * (σ / 2) - s ^ 2 * (K4 * |s|))) / Z s ≤ (L s + E) / Z s :=
        div_le_div_of_nonneg_right (by linarith) hZpos.le
      refine (sub_le_sub l1 l2).trans (le_of_eq ?_)
      have eZ : Z s = 1 + s ^ 2 * z s := by simp only [hz]; field_simp; ring
      have eL : L s = -H + s * ℓ + s ^ 2 * lam s := by simp only [hlam]; field_simp; ring
      simp only [η]
      rw [eL]
      field_simp
      rw [eZ]; ring
    have ds : minEntropy (V + s ^ 2 * ν s) - minEntropy V
        = s ^ 2 * ν s * dslope minEntropy V (V + s ^ 2 * ν s) := by
      have := sub_smul_dslope minEntropy V (V + s ^ 2 * ν s)
      rw [smul_eq_mul, add_sub_cancel_left] at this
      exact this.symm
    rw [ev] at m
    simp only [Φ]
    linarith
  have tneg : Tendsto (fun s : ℝ => -s) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using ts.neg, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa using hs
  have fin : 0 ≤ (-(σ / 2) - slope V * -κ ^ 2) + (-(σ / 2) - slope V * -κ ^ 2) := by
    refine ge_of_tendsto (tΦ.add (tΦ.comp tneg)) ?_
    filter_upwards [ev, tneg.eventually ev, self_mem_nhdsWithin] with s a1 a2 hs
    have hs : 0 < s ^ 2 := by have : s ≠ 0 := hs; positivity
    have : 0 ≤ s ^ 2 * (Φ s + Φ (-s)) := by rw [neg_sq] at a2; linarith
    exact nonneg_of_mul_nonneg_right this hs
  have sl := two_mul_slope_lt hV
  have sp := slope_pos hV
  have q1 : slope V * κ ^ 2 ≤ slope V * (V * σ) := mul_le_mul_of_nonneg_left cs sp.le
  have q2 : 2 * V * slope V * σ < 1 * σ := mul_lt_mul_of_pos_right sl σpos
  linarith

end DiscreteEntropy
