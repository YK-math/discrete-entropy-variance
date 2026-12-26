module

public import DiscreteEntropy.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! One-variable calculus: the function `minEntropy`, its derivative, and the inequalities used for
truncated geometric laws and for the constant `e ^ 2`. -/

namespace DiscreteEntropy
open Real Set Filter Topology

/-- The entropy of the geometric law with mean `m`. -/
noncomputable def meanEntropy (m : ℝ) : ℝ := (m + 1) * log (m + 1) - m * log m

/-- The nonnegative solution `m` of `m * (m + 1) = v`. -/
noncomputable def root (v : ℝ) : ℝ := (sqrt (1 + 4 * v) - 1) / 2

/-- The derivative of `minEntropy`. -/
noncomputable def slope (v : ℝ) : ℝ := log ((root v + 1) / root v) / (2 * root v + 1)

lemma minEntropy_eq (v : ℝ) : minEntropy v = meanEntropy (root v) := rfl

lemma root_mul {v : ℝ} (hv : 0 ≤ v) : root v * (root v + 1) = v := by
  have := sq_sqrt (show 0 ≤ 1 + 4 * v by linarith)
  unfold root; nlinarith

lemma root_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ root v := by
  have : 1 ≤ sqrt (1 + 4 * v) := by rw [one_le_sqrt]; linarith
  unfold root; linarith

lemma root_pos {v : ℝ} (hv : 0 < v) : 0 < root v := by
  have : 1 < sqrt (1 + 4 * v) := by rw [lt_sqrt (by norm_num)]; linarith
  unfold root; linarith

lemma root_of_mul {m : ℝ} (hm : 0 ≤ m) : root (m * (m + 1)) = m := by
  unfold root
  rw [show 1 + 4 * (m * (m + 1)) = (2 * m + 1) ^ 2 by ring, sqrt_sq (by linarith)]; ring

lemma root_mono : Monotone root := fun a b h => by
  unfold root; have := sqrt_le_sqrt (show 1 + 4 * a ≤ 1 + 4 * b by linarith); linarith

lemma minEntropy_mul {m : ℝ} (hm : 0 ≤ m) : minEntropy (m * (m + 1)) = meanEntropy m := by
  rw [minEntropy_eq, root_of_mul hm]

lemma continuous_minEntropy : Continuous minEntropy := by
  have h : Continuous meanEntropy := by
    unfold meanEntropy
    exact (Real.continuous_mul_log.comp (continuous_id.add continuous_const)).sub
      Real.continuous_mul_log
  have h2 : Continuous root := by unfold root; fun_prop
  exact h.comp h2

@[simp] lemma minEntropy_zero : minEntropy 0 = 0 := by simp [minEntropy]

lemma hasDerivAt_minEntropy {v : ℝ} (hv : 0 < v) : HasDerivAt minEntropy (slope v) v := by
  have hm := root_pos hv
  have h1 : HasDerivAt root (1 / (2 * root v + 1)) v := by
    have a : HasDerivAt (fun v : ℝ => 1 + 4 * v) 4 v := by
      simpa using ((hasDerivAt_id v).const_mul 4).const_add 1
    have b := ((a.sqrt (by positivity)).sub_const 1).div_const 2
    refine b.congr_deriv ?_
    have : 2 * root v + 1 = sqrt (1 + 4 * v) := by unfold root; ring
    rw [this]; field_simp; norm_num
  have h2 : HasDerivAt meanEntropy (log (root v + 1) - log (root v)) (root v) := by
    have a := (Real.hasDerivAt_mul_log hm.ne')
    have b := (Real.hasDerivAt_mul_log (show root v + 1 ≠ 0 by positivity)).comp_add_const (root v) 1
    exact (b.sub a).congr_deriv (by ring)
  refine (h2.comp v h1).congr_deriv ?_
  rw [slope, log_div (by positivity) hm.ne']; ring

/-- Elementary: `log ρ < (ρ - 1/ρ)/2` for `ρ > 1`. -/
lemma log_lt_half {x : ℝ} (hx : 1 < x) : log x < (x - x⁻¹) / 2 := by
  have h : StrictMonoOn (fun x : ℝ => (x - x⁻¹) / 2 - log x) (Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
    · refine ContinuousOn.sub (ContinuousOn.div_const (continuousOn_id.sub ?_) _) ?_
      · exact continuousOn_id.inv₀ fun x hx => by simp at hx ⊢; linarith
      · exact continuousOn_log.mono fun x hx => by simp at hx ⊢; linarith
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      have h0 : x ≠ 0 := by linarith
      have : HasDerivAt (fun x : ℝ => (x - x⁻¹) / 2 - log x) ((1 - -(x ^ 2)⁻¹) / 2 - x⁻¹) x :=
        (((hasDerivAt_id x).sub (hasDerivAt_inv h0)).div_const 2).sub (hasDerivAt_log h0)
      rw [this.deriv, show (1 - -(x ^ 2)⁻¹) / 2 - x⁻¹ = (1 - x⁻¹) ^ 2 / 2 by field_simp; ring]
      have : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
      have : 0 < 1 - x⁻¹ := by linarith
      positivity
  have := h (mem_Ici.2 le_rfl) (mem_Ici.2 hx.le) hx
  simp at this; linarith

lemma two_mul_slope_lt {v : ℝ} (hv : 0 < v) : 2 * v * slope v < 1 := by
  have hm := root_pos hv
  have hv' := root_mul hv.le
  have := log_lt_half (show 1 < (root v + 1) / root v by rw [lt_div_iff₀ hm]; linarith)
  unfold slope
  set m := root v
  rw [← hv', ← mul_div_assoc, div_lt_one (by positivity)]
  calc 2 * (m * (m + 1)) * log ((m + 1) / m)
      < 2 * (m * (m + 1)) * (((m + 1) / m - ((m + 1) / m)⁻¹) / 2) :=
        mul_lt_mul_of_pos_left this (by positivity)
    _ = 2 * m + 1 := by field_simp; ring

lemma slope_pos {v : ℝ} (hv : 0 < v) : 0 < slope v := by
  have hm := root_pos hv
  refine div_pos (log_pos ?_) (by positivity)
  rw [lt_div_iff₀ hm]; linarith

lemma slope_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : slope b ≤ slope a := by
  have hm := root_pos ha
  have hmb := root_mono hab
  have hb : 0 < root b := hm.trans_le hmb
  unfold slope
  refine div_le_div₀ (log_nonneg ?_) (log_le_log (by positivity) ?_) (by positivity) (by linarith)
  · rw [le_div_iff₀ hm]; linarith
  · rw [div_le_div_iff₀ hb hm]; nlinarith

lemma slope_ge {v : ℝ} (hv : 0 < v) : 1 / (2 * (v + 1 / 4)) ≤ slope v := by
  have hm := root_pos hv
  have hv' := root_mul hv.le
  have := Real.le_log_one_add_of_nonneg (show 0 ≤ 1 / root v by positivity)
  unfold slope
  set m := root v
  rw [show (m + 1) / m = 1 + 1 / m by field_simp, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) this
  rw [← hv']; field_simp; ring

/-- Comparison of increments from a comparison of derivatives. -/
lemma increment_le {f g f' g' : ℝ → ℝ} {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (df : ∀ x, 0 < x → x < b → HasDerivAt f (f' x) x)
    (dg : ∀ x, 0 < x → x < b → HasDerivAt g (g' x) x)
    (h : ∀ x, 0 < x → x < b → f' x ≤ g' x) : f b - f a ≤ g b - g a := by
  have : MonotoneOn (fun x => g x - f x) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (hg.sub hf) ?_ ?_
    all_goals
      intro x hx; rw [interior_Icc] at hx
      have h1 := h0.trans_lt hx.1
      have := (dg x h1 hx.2).sub (df x h1 hx.2)
    · exact this.differentiableAt.differentiableWithinAt
    · have e := this.deriv
      have := h x h1 hx.2
      change 0 ≤ deriv (g - f) x
      rw [e]; linarith
  have := this (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  simp only at this; linarith

lemma minEntropy_sub_ge_slope {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    slope b * (b - a) ≤ minEntropy b - minEntropy a := by
  have := increment_le (f := fun x => slope b * x) (g := minEntropy) (f' := fun _ => slope b)
    (g' := slope) ha hab (by fun_prop) continuous_minEntropy.continuousOn
    (fun x _ _ => by simpa using (hasDerivAt_id x).const_mul (slope b))
    (fun x hx _ => hasDerivAt_minEntropy hx) (fun x hx h => slope_anti hx h.le)
  linarith

lemma minEntropy_sub_ge_log {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (log (b + 1 / 4) - log (a + 1 / 4)) / 2 ≤ minEntropy b - minEntropy a := by
  have := increment_le (f := fun x => log (x + 1 / 4) / 2) (g := minEntropy)
    (f' := fun x => 1 / (2 * (x + 1 / 4)))
    (g' := slope) ha hab ?_ continuous_minEntropy.continuousOn
    (fun x hx _ => ?_)
    (fun x hx _ => hasDerivAt_minEntropy hx) (fun x hx h => slope_ge hx)
  · linarith
  · refine ContinuousOn.div_const (ContinuousOn.log (by fun_prop) fun x hx => ?_) _
    have := hx.1; intro h; linarith
  · have h : HasDerivAt (fun x : ℝ => x + 1 / 4) 1 x := (hasDerivAt_id x).add_const _
    refine ((h.log (by positivity)).div_const 2).congr_deriv ?_
    field_simp

/-- `artanh`, written with logarithms. -/
noncomputable def ath (z : ℝ) : ℝ := (log (1 + z) - log (1 - z)) / 2

lemma hasDerivAt_log_one_add {z : ℝ} (h : -1 < z) :
    HasDerivAt (fun z : ℝ => log (1 + z)) (1 / (1 + z)) z :=
  ((hasDerivAt_id z).const_add 1).log (by simp; intro h; linarith)

lemma hasDerivAt_log_one_sub {z : ℝ} (h : z < 1) :
    HasDerivAt (fun z : ℝ => log (1 - z)) (-1 / (1 - z)) z :=
  ((hasDerivAt_id z).const_sub 1).log (by simp; intro h; linarith)

lemma hasDerivAt_ath {z : ℝ} (h : -1 < z) (h' : z < 1) :
    HasDerivAt ath (1 / (1 - z ^ 2)) z := by
  refine (((hasDerivAt_log_one_add h).sub (hasDerivAt_log_one_sub h')).div_const 2).congr_deriv ?_
  have h1 : 1 + z ≠ 0 := by intro h; linarith
  have h2 : 1 - z ≠ 0 := by intro h; linarith
  rw [show 1 - z ^ 2 = (1 + z) * (1 - z) by ring]
  field_simp; ring

@[simp] lemma ath_zero : ath 0 = 0 := by simp [ath]

lemma continuousOn_ath : ContinuousOn ath (Ico 0 1) := fun z hz =>
  (hasDerivAt_ath (by linarith [hz.1]) hz.2).continuousAt.continuousWithinAt

/-- Comparison with `ath` from a comparison of derivatives. -/
lemma mono_from_zero {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf : ContinuousOn f (Icc 0 b))
    (df : ∀ x, 0 < x → x < b → HasDerivAt f (f' x) x) (h : ∀ x, 0 < x → x < b → 0 ≤ f' x) :
    f 0 ≤ f b := by
  have := increment_le (f := fun _ => 0) (g := f) (f' := fun _ => 0) (g' := f') le_rfl hb
    continuousOn_const hf (fun x _ _ => hasDerivAt_const x 0) df h
  linarith

lemma le_ath {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) : z ≤ ath z := by
  have := mono_from_zero (f := fun x => ath x - x) (f' := fun x => 1 / (1 - x ^ 2) - 1) h0
    ((continuousOn_ath.mono fun x (hx : x ∈ Icc 0 z) => ⟨hx.1, hx.2.trans_lt h1⟩).sub
      continuousOn_id)
    (fun x hx hz => (hasDerivAt_ath (by linarith) (by linarith)).sub (hasDerivAt_id x))
    (fun x hx hz => by
      have : 0 < 1 - x ^ 2 := by nlinarith
      rw [sub_nonneg, le_div_iff₀ this]; nlinarith)
  simp at this; linarith

lemma ath_lt_div {z : ℝ} (h0 : 0 < z) (h1 : z < 1) : ath z < z / (1 - z ^ 2) := by
  have h : StrictMonoOn (fun x : ℝ => x / (1 - x ^ 2) - ath x) (Ico 0 1) := by
    have d : ∀ x, 0 ≤ x → x < 1 → HasDerivAt (fun x : ℝ => x / (1 - x ^ 2) - ath x)
        ((1 * (1 - x ^ 2) - x * (-(2 * x))) / (1 - x ^ 2) ^ 2 - 1 / (1 - x ^ 2)) x := by
      intro x h0 h1
      have hd : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_sub 1
      exact ((hasDerivAt_id x).div hd (by nlinarith)).sub (hasDerivAt_ath (by linarith) h1)
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1)
      (fun x hx => (d x hx.1 hx.2).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ico] at hx
    rw [(d x hx.1.le hx.2).deriv]
    have : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rw [show (1 * (1 - x ^ 2) - x * (-(2 * x))) / (1 - x ^ 2) ^ 2 - 1 / (1 - x ^ 2)
      = 2 * x ^ 2 / (1 - x ^ 2) ^ 2 by field_simp; ring]
    have := hx.1
    positivity
  have := h (left_mem_Ico.2 one_pos) ⟨h0.le, h1⟩ h0
  simp at this; linarith

/-- `ath z / z` is increasing. -/
lemma ath_div_mono {z t : ℝ} (h0 : 0 < z) (hzt : z ≤ t) (h1 : t < 1) :
    ath z / z ≤ ath t / t := by
  have h : MonotoneOn (fun x : ℝ => ath x / x) (Ioo 0 1) := by
    have d : ∀ x, 0 < x → x < 1 → HasDerivAt (fun x : ℝ => ath x / x)
        ((1 / (1 - x ^ 2) * x - ath x * 1) / x ^ 2) x := fun x h0 h1 =>
      (hasDerivAt_ath (by linarith) h1).div (hasDerivAt_id x) h0.ne'
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
      (fun x hx => (d x hx.1 hx.2).continuousAt.continuousWithinAt)
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Ioo] at hx
      exact (d x hx.1 hx.2).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at hx
      rw [(d x hx.1 hx.2).deriv]
      have := ath_lt_div hx.1 hx.2
      refine div_nonneg ?_ (by positivity)
      rw [one_div_mul_eq_div]; linarith
  exact h ⟨h0, hzt.trans_lt h1⟩ ⟨h0.trans_le hzt, h1⟩ hzt

lemma ath_le_rational {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 4 / 5) : ath t ≤ 2 * t / (2 - t ^ 2) := by
  have hd : ∀ x : ℝ, 0 ≤ x → x ≤ 4 / 5 → 0 < 2 - x ^ 2 := fun x a b => by nlinarith
  have := mono_from_zero (f := fun x => 2 * x / (2 - x ^ 2) - ath x)
    (f' := fun x => (2 * (2 - x ^ 2) - 2 * x * (-(2 * x))) / (2 - x ^ 2) ^ 2 - 1 / (1 - x ^ 2)) h0
    (ContinuousOn.sub (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x hx => (hd x hx.1 (hx.2.trans h1)).ne')
      (continuousOn_ath.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩))
    (fun x hx hz => by
      have a : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
      have b : HasDerivAt (fun x : ℝ => 2 - x ^ 2) (-(2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_sub 2
      exact (a.div b (hd x hx.le (by linarith)).ne').sub
        (hasDerivAt_ath (by linarith) (by linarith)))
    (fun x hx hz => by
      have h2 := hd x hx.le (by linarith)
      have h3 : 0 < 1 - x ^ 2 := by nlinarith
      rw [sub_nonneg, div_le_div_iff₀ h3 (by positivity)]
      have : 0 ≤ x ^ 2 * (2 - 3 * x ^ 2) := mul_nonneg (by positivity) (by nlinarith)
      nlinarith)
  simp at this; linarith

/-- The entropy of the geometric law with ratio `((1 - t) / (1 + t)) ^ 2`. -/
noncomputable def tail (t : ℝ) : ℝ := 2 * log (1 + t) - log (4 * t) + ath t * (1 - t) ^ 2 / t

lemma tail_lt_of_le {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 4 / 5) :
    2 * tail t < -log (t ^ 2 * (2 - t ^ 2)) := by
  let g : ℝ → ℝ := fun t => 4 * log (1 + t) + log (2 - t ^ 2) + 2 * (ath t * (1 - t) ^ 2 / t)
  have hd : ∀ x : ℝ, 0 < x → x ≤ 4 / 5 → 0 < 2 - x ^ 2 := fun x a b => by nlinarith
  have dg : ∀ x : ℝ, 0 < x → x ≤ 4 / 5 → HasDerivAt g
      (4 * (1 / (1 + x)) + -(2 * x) / (2 - x ^ 2) +
        2 * (((1 / (1 - x ^ 2) * (1 - x) ^ 2 + ath x * (-(2 * (1 - x)))) * x
          - ath x * (1 - x) ^ 2 * 1) / x ^ 2)) x := by
    intro x hx hx1
    have b : HasDerivAt (fun x : ℝ => 2 - x ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub 2
    have c : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (-(2 * (1 - x))) x := by
      simpa using ((hasDerivAt_id x).const_sub 1).fun_pow 2
    exact (((hasDerivAt_log_one_add (by linarith)).const_mul 4).add
      (b.log (hd x hx hx1).ne')).add
      ((((hasDerivAt_ath (by linarith) (by linarith)).mul c).div (hasDerivAt_id x) hx.ne').const_mul 2)
  have mono : MonotoneOn g (Ioc 0 (4 / 5)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
      (fun x hx => (dg x hx.1 hx.2).continuousAt.continuousWithinAt) (fun x hx => ?_)
      (fun x hx => ?_)
    · rw [interior_Ioc] at hx
      exact (dg x hx.1 hx.2.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc] at hx
      obtain ⟨hx0, hx1⟩ := hx
      rw [(dg x hx0 hx1.le).deriv]
      have a := ath_le_rational hx0.le hx1.le
      have h2 := hd x hx0 hx1.le
      have h3 : 0 < 1 - x := by linarith
      have h4 : 0 < 1 - x ^ 2 := by nlinarith
      have key : 4 * (1 / (1 + x)) + -(2 * x) / (2 - x ^ 2) +
        2 * (((1 / (1 - x ^ 2) * (1 - x) ^ 2 + ath x * (-(2 * (1 - x)))) * x
          - ath x * (1 - x) ^ 2 * 1) / x ^ 2)
          = 2 * (1 - x ^ 2) / x ^ 2 * (2 * x / (2 - x ^ 2) - ath x) := by
        rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
        have : 1 + x ≠ 0 := by positivity
        have h2' := h2.ne'
        field_simp
        ring
      rw [key]
      exact mul_nonneg (by positivity) (by linarith)
  have last : g (4 / 5) < log 16 := by
    have e : g (4 / 5) = (80 * log (9 / 5) + 20 * log (34 / 25) + log 9) / 20 := by
      have : log 9 = log (9 / 5) - log (1 / 5) := by rw [← log_div] <;> norm_num
      simp only [g, ath]
      norm_num at this ⊢
      rw [this]; ring
    have l : 80 * log (9 / 5) + 20 * log (34 / 25) + log 9 < 20 * log 16 := by
      have h1 : (80 : ℝ) * log (9 / 5) = log ((9 / 5) ^ 80) := by rw [log_pow]; norm_num
      have h2 : (20 : ℝ) * log (34 / 25) = log ((34 / 25) ^ 20) := by rw [log_pow]; norm_num
      have h3 : (20 : ℝ) * log 16 = log (16 ^ 20) := by rw [log_pow]; norm_num
      rw [h1, h2, h3, ← log_mul (by positivity) (by positivity),
        ← log_mul (by positivity) (by positivity)]
      exact log_lt_log (by positivity) (by norm_num)
    rw [e]; linarith
  have := (mono ⟨h0, h1⟩ ⟨by norm_num, le_rfl⟩ h1).trans_lt last
  have h2 := hd t h0 h1
  have e16 : log 16 = 2 * log 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, log_pow]; norm_num
  rw [log_mul (by positivity) h2.ne', log_pow, tail, log_mul (by norm_num) h0.ne']
  simp only [g] at this
  push_cast
  linarith

lemma tail_lt_of_ge {t : ℝ} (h0 : 4 / 5 ≤ t) (h1 : t < 1) :
    tail t < ath t * (1 - t ^ 2) ^ 2 / (2 * t) := by
  have ht : 0 < t := by linarith
  have l1 : 2 * log (1 + t) - log (4 * t) ≤ (1 - t) ^ 2 / (4 * t) := by
    have : 2 * log (1 + t) - log (4 * t) = log ((1 + t) ^ 2 / (4 * t)) := by
      rw [log_div (by positivity) (by positivity), log_pow]; norm_num
    rw [this]
    refine (log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  have a := le_ath ht.le h1
  have hpos : 0 < (1 - t) ^ 2 := pow_pos (by linarith) 2
  have : ath t * (1 - t ^ 2) ^ 2 / (2 * t) - (1 - t) ^ 2 / (4 * t) - ath t * (1 - t) ^ 2 / t
      = (1 - t) ^ 2 / (4 * t) * (2 * ath t * ((1 + t) ^ 2 - 2) - 1) := by
    field_simp; ring
  have p : 0 < (1 - t) ^ 2 / (4 * t) * (2 * ath t * ((1 + t) ^ 2 - 2) - 1) := by
    refine mul_pos (by positivity) ?_
    have : 1.24 ≤ (1 + t) ^ 2 - 2 := by nlinarith
    nlinarith
  unfold tail
  linarith

/-- The upper bound used for uniform laws. -/
lemma minEntropy_le_log {v : ℝ} (hv : 0 < v) : minEntropy v ≤ 1 + log (v + 1 / 4) / 2 := by
  have hm := root_pos hv
  have hv' := root_mul hv.le
  rw [minEntropy_eq]
  set m := root v
  have key : ∀ z : ℝ, 0 ≤ z → z < 1 →
      (1 + z) * log (1 + z) - (1 - z) * log (1 - z) ≤ 2 * z := by
    intro z h0 h1
    have d : ∀ x, 0 ≤ x → x < 1 → HasDerivAt
        (fun z : ℝ => 2 * z - ((1 + z) * log (1 + z) - (1 - z) * log (1 - z)))
        (2 * 1 - ((1 * log (1 + x) + (1 + x) * (1 / (1 + x))) -
          (-1 * log (1 - x) + (1 - x) * (-1 / (1 - x))))) x := fun x a b =>
      ((hasDerivAt_id x).const_mul 2).sub
        ((((hasDerivAt_id x).const_add 1).mul (hasDerivAt_log_one_add (by linarith))).sub
          (((hasDerivAt_id x).const_sub 1).mul (hasDerivAt_log_one_sub b)))
    have := mono_from_zero h0
      (fun x hx => (d x hx.1 (hx.2.trans_lt h1)).continuousAt.continuousWithinAt)
      (fun x a b => d x a.le (b.trans h1)) (fun x a b => by
        have h1 : 0 < 1 + x := by linarith
        have h2 : 0 < 1 - x := by linarith
        have : log (1 + x) + log (1 - x) ≤ 0 := by
          rw [← log_mul h1.ne' h2.ne']; exact log_nonpos (by positivity) (by nlinarith)
        have e : (1 + x) * (1 / (1 + x)) = 1 := by field_simp
        have e' : (1 - x) * (-1 / (1 - x)) = -1 := by field_simp
        rw [e, e']; linarith)
    simp at this; linarith
  have h := key (1 / (2 * m + 1)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
  have hM : 0 < m + 1 / 2 := by positivity
  rw [show 1 + 1 / (2 * m + 1) = (m + 1) / (m + 1 / 2) by field_simp; ring,
    show 1 - 1 / (2 * m + 1) = m / (m + 1 / 2) by field_simp; ring,
    log_div (by positivity) hM.ne', log_div hm.ne' hM.ne'] at h
  have e : log (v + 1 / 4) = 2 * log (m + 1 / 2) := by
    rw [← hv', show m * (m + 1) + 1 / 4 = (m + 1 / 2) ^ 2 by ring, log_pow]; norm_num
  rw [e]; unfold meanEntropy
  have h2 := mul_le_mul_of_nonneg_left h hM.le
  have e2 : (m + 1 / 2) * ((m + 1) / (m + 1 / 2) * (log (m + 1) - log (m + 1 / 2)) -
      m / (m + 1 / 2) * (log m - log (m + 1 / 2)))
      = (m + 1) * log (m + 1) - m * log m - log (m + 1 / 2) := by field_simp; ring
  have e3 : (m + 1 / 2) * (2 * (1 / (2 * m + 1))) = 1 := by field_simp
  rw [e2, e3] at h2; linarith

/-- Lazarević's inequality in the form used here. -/
lemma ath_le_rpow {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) :
    ath z ≤ z * (1 - z ^ 2) ^ (-(1 / 3) : ℝ) := by
  have d : ∀ x : ℝ, 0 ≤ x → x < 1 → HasDerivAt
      (fun x : ℝ => x * (1 - x ^ 2) ^ (-(1 / 3) : ℝ) - ath x)
      (1 * (1 - x ^ 2) ^ (-(1 / 3) : ℝ) +
        x * (-(2 * x) * (-(1 / 3)) * (1 - x ^ 2) ^ (-(1 / 3) - 1 : ℝ)) - 1 / (1 - x ^ 2)) x := by
    intro x a b
    have hd : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub 1
    exact ((hasDerivAt_id x).mul (hd.rpow_const (Or.inl (by nlinarith)))).sub
      (hasDerivAt_ath (by linarith) b)
  have := mono_from_zero h0
    (fun x hx => (d x hx.1 (hx.2.trans_lt h1)).continuousAt.continuousWithinAt)
    (fun x a b => d x a.le (b.trans h1)) (fun x a b => by
      have hu : 0 < 1 - x ^ 2 := by nlinarith
      set u := (1 - x ^ 2) ^ (-(1 / 3) : ℝ) with hud
      have hupos : 0 < u := rpow_pos_of_pos hu _
      have u3 : u ^ 3 * (1 - x ^ 2) = 1 := by
        rw [hud, ← rpow_natCast, ← rpow_mul hu.le]
        norm_num
        rw [rpow_neg_one]; exact inv_mul_cancel₀ hu.ne'
      rw [rpow_sub_one hu.ne']
      have : 1 ≤ u * (1 - x ^ 2 / 3) := by
        by_contra hc
        have h3 : 0 ≤ 1 - x ^ 2 / 3 := by nlinarith
        have : (u * (1 - x ^ 2 / 3)) ^ 3 < 1 :=
          pow_lt_one₀ (by positivity) (not_le.1 hc) (by norm_num)
        have h4 : 1 - x ^ 2 ≤ (1 - x ^ 2 / 3) ^ 3 := by nlinarith [sq_nonneg (x ^ 2), sq_nonneg x, mul_nonneg (sq_nonneg (x^2)) (show 0 ≤ 9 - x ^ 2 by nlinarith)]
        have := mul_le_mul_of_nonneg_left h4 (pow_pos hupos 3).le
        rw [mul_pow] at *
        linarith
      rw [show 1 * u + x * (-(2 * x) * -(1 / 3) * (u / (1 - x ^ 2))) - 1 / (1 - x ^ 2)
        = (u * (1 - x ^ 2 / 3) - 1) / (1 - x ^ 2) by field_simp; ring]
      exact div_nonneg (by linarith) hu.le)
  simp at this; linarith

/-- `log (ath z / z) + 2 ath z / z + log (1 - z ^ 2) - 2 > 0` for `0 < z < 1`. -/
lemma psi_pos {z : ℝ} (h0 : 0 < z) (h1 : z < 1) :
    0 < log (ath z / z) + 2 * (ath z / z) + log (1 - z ^ 2) - 2 := by
  let ψ : ℝ → ℝ := fun z => log (ath z / z) + 2 * (ath z / z) + log (1 - z ^ 2) - 2
  have hα : ∀ x, 0 < x → x < 1 → 1 ≤ ath x / x := fun x a b => by
    rw [le_div_iff₀ a, one_mul]; exact le_ath a.le b
  have d : ∀ x, 0 < x → x < 1 → HasDerivAt ψ
      (((1 / (1 - x ^ 2) * x - ath x * 1) / x ^ 2) / (ath x / x)
        + 2 * ((1 / (1 - x ^ 2) * x - ath x * 1) / x ^ 2) + -(2 * x) / (1 - x ^ 2)) x := by
    intro x a b
    have hd : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub 1
    have e := (hasDerivAt_ath (by linarith) b).div (hasDerivAt_id x) a.ne'
    exact (((e.log (by have := hα x a b; simp only [Pi.div_apply, id]; linarith)).add
      (e.const_mul 2)).add (hd.log (by nlinarith))).sub_const 2
  have mono : StrictMonoOn ψ (Ioo 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (fun x hx => (d x hx.1 hx.2).continuousAt.continuousWithinAt) (fun x hx => ?_)
    rw [interior_Ioo] at hx
    obtain ⟨a, b⟩ := hx
    rw [(d x a b).deriv]
    have hu : 0 < 1 - x ^ 2 := by nlinarith
    have hα1 := hα x a b
    set α := ath x / x with hαd
    have hath : ath x = α * x := by rw [hαd]; field_simp
    set β := (1 - x ^ 2) ^ (-(1 / 3) : ℝ) with hβ
    have hαβ : α ≤ β := by
      rw [hαd, div_le_iff₀ a, mul_comm]; exact ath_le_rpow a.le b
    have β3 : β ^ 3 * (1 - x ^ 2) = 1 := by
      rw [hβ, ← rpow_natCast, ← rpow_mul hu.le]
      norm_num
      rw [rpow_neg_one]; exact inv_mul_cancel₀ hu.ne'
    have hβ1 : 1 < β := by
      by_contra hc
      have : β ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (not_lt.1 hc)
      nlinarith [sq_pos_of_pos a]
    have hq : (2 * α ^ 2 - α) * (1 - x ^ 2) < 1 := by
      have h1 : 2 * α ^ 2 - α ≤ 2 * β ^ 2 - β := by nlinarith
      have h2 : 2 * β ^ 2 - β < β ^ 3 := by
        have : 0 < β * (β - 1) ^ 2 := by
          have : 0 < β - 1 := by linarith
          positivity
        nlinarith
      exact (mul_lt_mul_of_pos_right (by linarith) hu).trans_eq β3
    have hαp : 0 < α := by linarith
    rw [hath, show (1 / (1 - x ^ 2) * x - α * x * 1) / x ^ 2 / α
        + 2 * ((1 / (1 - x ^ 2) * x - α * x * 1) / x ^ 2) + -(2 * x) / (1 - x ^ 2)
        = (1 - (2 * α ^ 2 - α) * (1 - x ^ 2)) / (x * α * (1 - x ^ 2)) by field_simp; ring]
    exact div_pos (by linarith) (by positivity)
  have lim : Tendsto ψ (𝓝[>] 0) (𝓝 0) := by
    have l1 : Tendsto (fun x => ath x / x) (𝓝[>] 0) (𝓝 1) := by
      have := (hasDerivAt_ath (show (-1 : ℝ) < 0 by norm_num) one_pos).tendsto_slope_zero_right
      simp only [zero_add, ath_zero, sub_zero, smul_eq_mul] at this
      norm_num at this
      exact this.congr fun x => by ring
    have l2 : Tendsto (fun x : ℝ => 1 - x ^ 2) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous fun x : ℝ => 1 - x ^ 2 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have := ((((l1.log one_ne_zero).add (l1.const_mul 2)).add (l2.log one_ne_zero)).sub_const 2)
    simpa using this
  have half : 0 ≤ ψ (z / 2) := by
    refine le_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < z / 2 by positivity)] with x hx
    exact (mono ⟨hx.1, by linarith [hx.2]⟩ ⟨by positivity, by linarith⟩ hx.2).le
  exact half.trans_lt (mono ⟨by positivity, by linarith⟩ ⟨h0, h1⟩ (by linarith))

lemma exp_two_lt_deriv {v : ℝ} (hv : 0 < v) :
    exp 2 < exp (2 * minEntropy v) * (2 * slope v) := by
  have hm := root_pos hv
  have hv' := root_mul hv.le
  have hs := slope_pos hv
  rw [minEntropy_eq]
  have hz := psi_pos (z := 1 / (2 * root v + 1)) (by positivity)
    (by rw [div_lt_one (by positivity)]; linarith)
  unfold slope at *
  set m := root v
  have hl : 0 < log ((m + 1) / m) := by
    apply log_pos; rw [lt_div_iff₀ hm]; linarith
  have e1 : ath (1 / (2 * m + 1)) / (1 / (2 * m + 1)) = (2 * m + 1) * log ((m + 1) / m) / 2 := by
    unfold ath
    rw [← log_div (by positivity) (by
      rw [show 1 - 1 / (2 * m + 1) = 2 * m / (2 * m + 1) by field_simp; ring]; positivity),
      show (1 + 1 / (2 * m + 1)) / (1 - 1 / (2 * m + 1)) = (m + 1) / m by
        rw [show 1 - 1 / (2 * m + 1) = 2 * m / (2 * m + 1) by field_simp; ring]; field_simp; ring]
    field_simp
  have e2 : 1 - (1 / (2 * m + 1)) ^ 2 = 4 * m * (m + 1) / (2 * m + 1) ^ 2 := by field_simp; ring
  rw [e1, e2] at hz
  rw [← lt_log_iff_exp_lt (by positivity), log_mul (exp_pos _).ne' (by positivity), log_exp]
  have e3 : log (2 * (log ((m + 1) / m) / (2 * m + 1)))
      = log 2 + log (log ((m + 1) / m)) - log (2 * m + 1) := by
    rw [log_mul (by norm_num) (by positivity), log_div hl.ne' (by positivity)]; ring
  have e4 : log ((2 * m + 1) * log ((m + 1) / m) / 2)
      = log (2 * m + 1) + log (log ((m + 1) / m)) - log 2 := by
    rw [log_div (by positivity) (by norm_num), log_mul (by positivity) hl.ne']
  have e5 : log (4 * m * (m + 1) / (2 * m + 1) ^ 2)
      = 2 * log 2 + log m + log (m + 1) - 2 * log (2 * m + 1) := by
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by norm_num) hm.ne', log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  rw [e4, e5, log_div (by positivity) hm.ne'] at hz
  rw [e3, log_div (by positivity) hm.ne']
  unfold meanEntropy
  linarith

/-- The strict lower bound for the function `exp (2 * minEntropy v)`. -/
theorem one_add_lt_exp_minEntropy {v : ℝ} (hv : 0 < v) :
    1 + exp 2 * v < exp (2 * minEntropy v) := by
  have h : StrictMonoOn (fun v => exp (2 * minEntropy v) - exp 2 * v) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · have := continuous_minEntropy
      exact Continuous.continuousOn (by fun_prop)
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      have : HasDerivAt (fun v => exp (2 * minEntropy v) - exp 2 * v)
          (exp (2 * minEntropy x) * (2 * slope x) - exp 2 * 1) x :=
        (((hasDerivAt_minEntropy hx).const_mul 2).exp).sub ((hasDerivAt_id x).const_mul _)
      rw [this.deriv]; linarith [exp_two_lt_deriv hx]
  have := h (mem_Ici.2 le_rfl) (mem_Ici.2 hv.le) hv
  simp at this; linarith

/-- An upper bound for `exp (2 * minEntropy v)` which shows that `exp 2` is the best constant. -/
lemma exp_minEntropy_le {m : ℝ} (hm : 0 < m) :
    exp (2 * minEntropy (m * (m + 1))) ≤ exp 2 * (m + 1) ^ 2 := by
  have : meanEntropy m ≤ 1 + log (m + 1) := by
    have := log_le_sub_one_of_pos (show 0 < (m + 1) / m by positivity)
    rw [log_div (by positivity) hm.ne'] at this
    have h2 := mul_le_mul_of_nonneg_left this hm.le
    rw [show m * ((m + 1) / m - 1) = 1 by field_simp; ring] at h2
    unfold meanEntropy; linarith
  rw [minEntropy_mul hm.le]
  calc exp (2 * meanEntropy m) ≤ exp (2 + 2 * log (m + 1)) := exp_le_exp.2 (by linarith)
    _ = exp 2 * (m + 1) ^ 2 := by
      rw [exp_add, show 2 * log (m + 1) = log ((m + 1) ^ 2) by rw [log_pow]; norm_num,
        exp_log (by positivity)]

/-- The inequality for truncated geometric laws with `n ≥ 2` atoms and ratio `r < 1`. -/
theorem truncated_ineq {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {n : ℕ} (hn : 2 ≤ n)
    (ha : 0 ≤ r / (1 - r) * (r / (1 - r) + 1) -
      n ^ 2 * (r ^ n / (1 - r ^ n) * (r ^ n / (1 - r ^ n) + 1))) :
    minEntropy (r / (1 - r) * (r / (1 - r) + 1) -
      n ^ 2 * (r ^ n / (1 - r ^ n) * (r ^ n / (1 - r ^ n) + 1)))
      < meanEntropy (r / (1 - r)) - meanEntropy (r ^ n / (1 - r ^ n)) := by
  have hr' : 0 < 1 - r := by linarith
  -- the parameters `z = tanh (x / 2)` and `t = tanh (n x / 4)` with `r = exp (-x)`
  set z := (1 - r) / (1 + r) with hz
  set q := sqrt (r ^ n) with hq
  have hR0 : 0 < r ^ n := by positivity
  have hq0 : 0 < q := sqrt_pos.2 hR0
  have hq2 : q ^ 2 = r ^ n := sq_sqrt hR0.le
  have hRr : r ^ n ≤ r ^ 2 := pow_le_pow_of_le_one h0.le h1.le hn
  have hqr : q ≤ r := by rw [hq, sqrt_le_left h0.le]; exact hRr
  have hq1 : q < 1 := by linarith
  set t := (1 - q) / (1 + q) with ht
  have hz0 : 0 < z := by positivity
  have ht0 : 0 < t := div_pos (by linarith) (by positivity)
  have ht1 : t < 1 := by rw [ht, div_lt_one (by positivity)]; linarith
  have hzt : z ≤ t := by rw [hz, ht, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have az : ath z = -log r / 2 := by
    rw [ath, ← log_div (by positivity) (by
      rw [hz, show 1 - (1 - r) / (1 + r) = 2 * r / (1 + r) by field_simp; ring]; positivity),
      show (1 + z) / (1 - z) = r⁻¹ by
        rw [hz, show 1 - (1 - r) / (1 + r) = 2 * r / (1 + r) by field_simp; ring]; field_simp; ring,
      log_inv]
  have at' : ath t = -(n * log r) / 4 := by
    have : log q = n * log r / 2 := by rw [hq, log_sqrt hR0.le, log_pow]
    rw [ath, ← log_div (by positivity) (by
      rw [ht, show 1 - (1 - q) / (1 + q) = 2 * q / (1 + q) by field_simp; ring]; positivity),
      show (1 + t) / (1 - t) = q⁻¹ by
        rw [ht, show 1 - (1 - q) / (1 + q) = 2 * q / (1 + q) by field_simp; ring]; field_simp; ring,
      log_inv, this]
    ring
  have hlog : 0 < -log r := by linarith [log_neg h0 h1]
  have hnz : 2 * t ≤ n * z := by
    have := ath_div_mono hz0 hzt ht1
    rw [az, at', div_le_div_iff₀ hz0 ht0] at this
    have : -log r * (2 * t) ≤ -log r * (n * z) := by linarith
    exact le_of_mul_le_mul_left this hlog
  -- rewrite the statement in these parameters
  have eW : r / (1 - r) * (r / (1 - r) + 1) + 1 / 4 = 1 / (4 * z ^ 2) := by
    rw [hz]; field_simp; ring
  have hRne : 1 - q ^ 2 ≠ 0 := by nlinarith
  have hRpos : 0 < 1 - q ^ 2 := by nlinarith
  have eb : r ^ n / (1 - r ^ n) * (r ^ n / (1 - r ^ n) + 1) = (1 - t ^ 2) ^ 2 / (16 * t ^ 2) := by
    have h1q : 1 - q ≠ 0 := by linarith
    rw [← hq2, ht, show 1 - q ^ 2 = (1 - q) * (1 + q) by ring]; field_simp; ring
  have eB : meanEntropy (r ^ n / (1 - r ^ n)) = tail t := by
    have h1q : 1 - q ≠ 0 := by linarith
    have hp : 0 < 1 - q := by linarith
    rw [← hq2]
    unfold meanEntropy tail
    rw [show q ^ 2 / (1 - q ^ 2) + 1 = 1 / (1 - q ^ 2) by field_simp; ring,
      log_div one_ne_zero hRne, log_div (by positivity) hRne, log_one, log_pow,
      show 2 * log (1 + t) - log (4 * t) = -log (1 - q ^ 2) by
        rw [show 2 * log (1 + t) = log ((1 + t) ^ 2) by rw [log_pow]; norm_num,
          ← log_div (by positivity) (by positivity), ← log_inv]
        congr 1; rw [ht, show 1 - q ^ 2 = (1 - q) * (1 + q) by ring]; field_simp; ring,
      show ath t = -log q / 2 by rw [at', hq, log_sqrt hR0.le, log_pow]; ring]
    rw [ht, show 1 - q ^ 2 = (1 - q) * (1 + q) by ring]
    push_cast
    field_simp; ring
  rw [← minEntropy_mul (show 0 ≤ r / (1 - r) by positivity), eB]
  rw [eb] at ha ⊢
  set W := r / (1 - r) * (r / (1 - r) + 1) with hW
  have hWpos : 0 < W := by positivity
  set b := (1 - t ^ 2) ^ 2 / (16 * t ^ 2) with hb
  have ht2 : 0 < 1 - t ^ 2 := by nlinarith
  have hbpos : 0 < b := by positivity
  have hle : W - n ^ 2 * b ≤ W := by nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) hbpos.le]
  rcases le_total t (4 / 5) with h45 | h45
  · have h := minEntropy_sub_ge_log ha hle
    have g := tail_lt_of_le ht0 h45
    have hb2 : (W + 1 / 4) * (1 - t ^ 2) ^ 2 ≤ n ^ 2 * b := by
      have : (2 * t) ^ 2 ≤ (n * z) ^ 2 := pow_le_pow_left₀ (by positivity) hnz 2
      rw [eW, hb, one_div_mul_eq_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ 4 * (1 - t ^ 2) ^ 2 by positivity)]
    have h3 : W - n ^ 2 * b + 1 / 4 ≤ (W + 1 / 4) * (t ^ 2 * (2 - t ^ 2)) := by nlinarith
    have hpos : 0 < t ^ 2 * (2 - t ^ 2) := by
      have : 0 < 2 - t ^ 2 := by linarith
      positivity
    have h4 := log_le_log (by linarith) h3
    rw [log_mul (by positivity) hpos.ne'] at h4
    linarith
  · have h := minEntropy_sub_ge_slope ha hle
    have g := tail_lt_of_ge h45 ht1
    have es : slope W = 2 * ath z * z := by
      have hm : 0 ≤ r / (1 - r) := by positivity
      rw [slope, hW, root_of_mul hm, az,
        show (r / (1 - r) + 1) / (r / (1 - r)) = r⁻¹ by field_simp; ring, log_inv, hz]
      field_simp; ring
    rw [es] at h
    have h5 : ath t * (1 - t ^ 2) ^ 2 / (2 * t) ≤ 2 * ath z * z * (W - (W - n ^ 2 * b)) := by
      have e : (n : ℝ) * ath z = 2 * ath t := by rw [az, at']; ring
      have hat : 0 < ath t := ht0.trans_le (le_ath ht0.le ht1)
      calc ath t * (1 - t ^ 2) ^ 2 / (2 * t) = 4 * ath t * (2 * t) * b := by
            rw [hb]; field_simp; ring
        _ ≤ 4 * ath t * (n * z) * b := by gcongr
        _ = 2 * (n * ath z) * z * n * b := by rw [e]; ring
        _ = _ := by ring
    linarith

/-- The inequality for uniform laws on `n ≥ 2` points. -/
theorem uniform_ineq {n : ℕ} (hn : 2 ≤ n) : minEntropy ((n ^ 2 - 1) / 12) < log n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (4 : ℝ) ≤ n ^ 2 := by nlinarith
  refine (minEntropy_le_log (by linarith)).trans_lt ?_
  have e : (1 : ℝ) = log (exp 1) := (log_exp 1).symm
  have he := Real.exp_one_lt_d9
  have he0 := exp_pos 1
  have h : log (exp 1 ^ 2 * ((n ^ 2 - 1) / 12 + 1 / 4)) < log ((n : ℝ) ^ 2) := by
    refine log_lt_log (mul_pos (by positivity) (by linarith)) ?_
    have : exp 1 ^ 2 < 7.39 := by nlinarith
    nlinarith
  rw [log_mul (by positivity) (by linarith), log_pow, log_pow, log_exp] at h
  push_cast at h; linarith

end DiscreteEntropy
