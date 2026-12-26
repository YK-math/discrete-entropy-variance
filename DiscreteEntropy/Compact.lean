module

public import DiscreteEntropy.Perturb
public import DiscreteEntropy.Classify
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! The inequality `minEntropy (variance p) ≤ entropy p`: first for finite supports by compactness, then
in general by truncation. -/

namespace DiscreteEntropy
open Real Set Filter Topology

variable {p : ℤ → ℝ}

lemma isClosed_forall {X : Type*} [TopologicalSpace X] {ι : Sort*} {P : ι → X → Prop}
    (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  rw [Set.ofPred_forall]; exact isClosed_iInter h

/-- The window `{-N, …, N}`. -/
def window (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) N

/-- Log-concave laws supported in the window. -/
def lawsOn (N : ℕ) : Set (ℤ → ℝ) := {p | IsLogConcavePMF p ∧ ∀ j ∉ window N, p j = 0}

lemma hasSum_window {N : ℕ} {f : ℤ → ℝ} (h : ∀ j ∉ window N, f j = 0) :
    HasSum f (∑ j ∈ window N, f j) := hasSum_sum_of_ne_finset_zero h

lemma lawsOn_eq (N : ℕ) : lawsOn N = {p | (∀ j, 0 ≤ p j) ∧ (∀ j ∉ window N, p j = 0) ∧
    ∑ j ∈ window N, p j = 1 ∧ ∀ i j, i ≤ j → p (i - 1) * p (j + 1) ≤ p i * p j} := by
  ext p
  constructor
  · rintro ⟨h, hz⟩
    exact ⟨h.nonneg, hz, (hasSum_window hz).unique h.hasSum_one, fun i j => h.four_point⟩
  · rintro ⟨h0, hz, hs, h4⟩
    exact ⟨isLogConcavePMF_of_four_point h0 (hs ▸ hasSum_window hz) h4, hz⟩

lemma isCompact_lawsOn (N : ℕ) : IsCompact (lawsOn N) := by
  have hc : IsCompact (Set.pi univ fun _ : ℤ => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hc.of_isClosed_subset ?_ fun p hp j _ => ⟨hp.1.nonneg j, hp.1.le_one j⟩
  rw [lawsOn_eq]
  have c : ∀ j : ℤ, Continuous fun p : ℤ → ℝ => p j := fun j => continuous_apply j
  refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ ?_))
  · exact isClosed_forall fun j => isClosed_le continuous_const (c j)
  · exact isClosed_forall fun j => isClosed_forall fun _ => isClosed_eq (c j) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_forall fun i => isClosed_forall fun j => isClosed_forall fun _ =>
      isClosed_le ((c _).mul (c _)) ((c _).mul (c _))

lemma continuousOn_gap (N : ℕ) :
    ContinuousOn (fun p => entropy p - minEntropy (variance p)) (lawsOn N) := by
  have c : ∀ j : ℤ, Continuous fun p : ℤ → ℝ => p j := fun j => continuous_apply j
  have : Continuous fun p : ℤ → ℝ => (∑ j ∈ window N, negMulLog (p j)) -
      minEntropy (∑ j ∈ window N, ((j : ℝ) - ∑ i ∈ window N, (i : ℝ) * p i) ^ 2 * p j) := by
    have := continuous_minEntropy
    have := continuous_negMulLog
    fun_prop
  refine this.continuousOn.congr fun p hp => ?_
  have m : mean p = ∑ i ∈ window N, (i : ℝ) * p i :=
    (hasSum_window fun j hj => by rw [hp.2 j hj, mul_zero]).tsum_eq
  have v : variance p = ∑ j ∈ window N, ((j : ℝ) - mean p) ^ 2 * p j :=
    (hasSum_window fun j hj => by rw [hp.2 j hj, mul_zero]).tsum_eq
  have e : entropy p = ∑ j ∈ window N, negMulLog (p j) :=
    (hasSum_window fun j hj => by rw [hp.2 j hj, negMulLog_zero]).tsum_eq
  simp only
  rw [e, v, m]

lemma le_entropy_of_window {N : ℕ} (hp : p ∈ lawsOn N) : minEntropy (variance p) ≤ entropy p := by
  obtain ⟨q, hq, hmin⟩ := (isCompact_lawsOn N).exists_isMinOn ⟨p, hp⟩ (continuousOn_gap N)
  have hqp : entropy q - minEntropy (variance q) ≤ entropy p - minEntropy (variance p) := hmin hp
  suffices minEntropy (variance q) ≤ entropy q by linarith
  rcases hq.1.variance_nonneg.eq_or_lt with h | h
  · rw [← h, minEntropy_zero]; exact hq.1.entropy_nonneg
  have aff : IsAffine q := fun k h1 h2 => affine_of_minimizer hq.1 h
    (fun q' hq' hz => hmin ⟨hq', fun j hj => hz j (hq.2 j hj)⟩) h1 h2
  rcases strict_or_geometric hq.1 aff h with h | ⟨r, r0, r1, a, h | h⟩
  · exact h.le
  · exfalso
    have := h (a + (|a| + N + 1))
    rw [hq.2 _ (by simp [window]; intro _; have := neg_abs_le a; omega),
      show a + (|a| + N + 1) - a = ((|a| + N + 1).toNat : ℤ) by
        have := abs_nonneg a; omega, geometricLaw_nat] at this
    have : 0 < (1 - r) * r ^ (|a| + (N : ℤ) + 1).toNat := by
      have : 0 < 1 - r := by linarith
      positivity
    linarith
  · exfalso
    have := h (a - (|a| + N + 1))
    rw [hq.2 _ (by simp [window]; intro h; have := le_abs_self a; omega),
      show a - (a - (|a| + N + 1)) = ((|a| + N + 1).toNat : ℤ) by
        have := abs_nonneg a; omega, geometricLaw_nat] at this
    have : 0 < (1 - r) * r ^ (|a| + (N : ℤ) + 1).toNat := by
      have : 0 < 1 - r := by linarith
      positivity
    linarith

lemma tendsto_window {f : ℤ → ℝ} {A : ℝ} (h : HasSum f A) :
    Tendsto (fun N : ℕ => ∑ j ∈ window N, f j) atTop (𝓝 A) := by
  refine h.comp (tendsto_atTop_finset_of_monotone (fun a b hab => ?_) fun j => ⟨j.natAbs, ?_⟩)
  · exact Finset.Icc_subset_Icc (by omega) (by omega)
  · simp only [window, Finset.mem_Icc]; omega

/-- **Minimal entropy.** Among log-concave laws on `ℤ` with a given variance, the entropy is at least that
of the geometric law. -/
theorem minEntropy_le_entropy {p : ℤ → ℝ} (hp : IsLogConcavePMF p) :
    minEntropy (variance p) ≤ entropy p := by
  set μ := mean p with hμ
  have sV : HasSum (fun j : ℤ => ((j : ℝ) - μ) ^ 2 * p j) (variance p) := hp.finite_moments.2.1.hasSum
  have sB : HasSum (fun j : ℤ => ((j : ℝ) - μ) * p j) 0 := by
    have := hp.finite_moments.1.hasSum.sub (hp.hasSum_one.mul_left μ)
    rw [mul_one, show (∑' j : ℤ, (j : ℝ) * p j) = μ from rfl, sub_self] at this
    exact this.congr_fun fun j => by ring
  have sL : HasSum (fun j : ℤ => p j * log (p j)) (-entropy p) :=
    hp.finite_moments.2.2.hasSum.neg.congr_fun fun j => by rw [negMulLog]; ring
  set Z : ℕ → ℝ := fun N => ∑ j ∈ window N, p j
  set B : ℕ → ℝ := fun N => ∑ j ∈ window N, ((j : ℝ) - μ) * p j
  set C : ℕ → ℝ := fun N => ∑ j ∈ window N, ((j : ℝ) - μ) ^ 2 * p j
  set L : ℕ → ℝ := fun N => ∑ j ∈ window N, p j * log (p j)
  have tZ : Tendsto Z atTop (𝓝 1) := tendsto_window hp.hasSum_one
  have tB : Tendsto B atTop (𝓝 0) := tendsto_window sB
  have tC : Tendsto C atTop (𝓝 (variance p)) := tendsto_window sV
  have tL : Tendsto L atTop (𝓝 (-entropy p)) := tendsto_window sL
  have t1 : Tendsto (fun N => minEntropy (C N / Z N - (B N / Z N) ^ 2)) atTop
      (𝓝 (minEntropy (variance p))) := by
    refine (continuous_minEntropy.tendsto _).comp ?_
    simpa using (tC.div tZ one_ne_zero).sub ((tB.div tZ one_ne_zero).pow 2)
  have t2 : Tendsto (fun N => log (Z N) - L N / Z N) atTop (𝓝 (entropy p)) := by
    simpa using (tZ.log one_ne_zero).sub (tL.div tZ one_ne_zero)
  refine le_of_tendsto_of_tendsto t1 t2 ?_
  filter_upwards [tZ.eventually (lt_mem_nhds one_pos)] with N hZ
  let q : ℤ → ℝ := fun j => (if j ∈ window N then p j else 0) / Z N
  have qin : ∀ j ∈ window N, q j = p j / Z N := fun j hj => by simp [q, hj]
  have qout : ∀ j ∉ window N, q j = 0 := fun j hj => by simp [q, hj]
  have qs : ∀ g : ℤ → ℝ, HasSum (fun j => g j * q j) ((∑ j ∈ window N, g j * p j) / Z N) := by
    intro g
    have := hasSum_window (N := N) (f := fun j => g j * q j) fun j hj => by rw [qout j hj, mul_zero]
    rwa [Finset.sum_congr rfl fun j hj => by rw [qin j hj, ← mul_div_assoc], ← Finset.sum_div] at this
  have q1 : HasSum q 1 := by
    have := qs fun _ => 1
    simp only [one_mul] at this
    rwa [show (∑ j ∈ window N, p j) / Z N = 1 from div_self hZ.ne'] at this
  have qpos : ∀ j, 0 < q j ↔ j ∈ window N ∧ 0 < p j := fun j => by
    by_cases hj : j ∈ window N
    · rw [qin j hj, div_pos_iff_of_pos_right hZ]; simp [hj]
    · simp [qout j hj, hj]
  have qn : ∀ j, 0 ≤ q j := fun j => by
    by_cases hj : j ∈ window N
    · rw [qin j hj]; exact div_nonneg (hp.nonneg j) hZ.le
    · rw [qout j hj]
  have ql : IsLogConcavePMF q := by
    refine ⟨qn, q1, fun j => ?_, fun i j k hij hjk hi hk => ?_⟩
    · by_cases h1 : j - 1 ∈ window N
      · by_cases h2 : j + 1 ∈ window N
        · have hj : j ∈ window N := by
            simp only [window, Finset.mem_Icc] at *; omega
          rw [qin _ h1, qin _ h2, qin _ hj, div_mul_div_comm, div_pow, ← sq]
          exact div_le_div_of_nonneg_right (hp.log_concave j) (by positivity)
        · rw [qout _ h2, mul_zero]; positivity
      · rw [qout _ h1, zero_mul]; positivity
    · rw [qpos] at *
      refine ⟨?_, hp.interval i j k hij hjk hi.2 hk.2⟩
      have a := hi.1
      have b := hk.1
      simp only [window, Finset.mem_Icc] at *; omega
  have m := le_entropy_of_window (N := N) ⟨ql, qout⟩
  rw [variance_of_hasSum μ q1 (qs _) (qs _)] at m
  refine m.trans (le_of_eq ?_)
  have := (q1.mul_left (log (Z N))).sub (qs fun j => log (p j))
  rw [mul_one] at this
  rw [show log (Z N) - L N / Z N = log (Z N) - (∑ j ∈ window N, log (p j) * p j) / Z N by
    simp only [L]; congr 2; exact Finset.sum_congr rfl fun j _ => mul_comm _ _]
  refine HasSum.tsum_eq (this.congr_fun fun j => ?_)
  rcases (qn j).eq_or_lt with h | h
  · rw [← h]; simp
  · have hj := (qpos j).1 h
    rw [negMulLog, qin j hj.1, log_div hj.2.ne' hZ.ne']; ring

end DiscreteEntropy
