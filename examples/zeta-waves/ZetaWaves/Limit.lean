/-
SPDX-License-Identifier: Apache-2.0
Contributed by Derek Betances. For credit and sources see README.md in examples/zeta-waves.
-/
import ZetaWaves.Landau
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # From the Riemann hypothesis to the wave

When the zeros lie on the critical line, the wave is the averaged sum of `ZetaWaves.Landau`, so its
limit can be read off. The theorems that need `RiemannHypothesis` take it as an explicit hypothesis,
and Mathlib is the only library used. -/

open Complex MeasureTheory Filter Topology
open scoped Interval

namespace ZetaWaves

/-- Under the Riemann hypothesis the zeros in the critical strip have real part `1/2`. -/
theorem re_eq_half (hRH : RiemannHypothesis) {T : ℝ} {ρ : ℂ} (h : ρ ∈ zeros T) : ρ.re = 1/2 := by
  obtain ⟨h1, h2, h3, -, -⟩ := mem_zeros.mp h
  refine hRH ρ h1 ?_ ?_
  · rintro ⟨n, rfl⟩
    have : (-2 * ((n:ℂ) + 1)).re = -2 * ((n:ℝ) + 1) := by simp
    rw [this] at h2
    linarith
  · rintro rfl
    simp at h3

/-- Under the Riemann hypothesis, the wave at `x e^(c/T)` is an averaged sum over the zeros. -/
theorem wave_eq (hRH : RiemannHypothesis) {x T : ℝ} (hx : 0 < x) (hT : 0 < T) (c : ℝ) :
    wave T (x * Real.exp (c/T)) =
      -(4 * Real.pi / √x) * ((∑ ρ ∈ zeros T, (mult ρ : ℂ) * term (Real.log x) c T ρ) / T).re := by
  have hT' : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hs : √x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have key : ∀ ρ ∈ zeros T, ((mult ρ : ℂ) * term (Real.log x) c T ρ).re =
      √x * ((mult ρ : ℝ) * ((1 - ρ.im/T) * Real.cos (ρ.im * (Real.log x + c/T)))) := fun ρ hρ => by
    have e0 : ρ = 1/2 + ρ.im * I := by
      conv_lhs => rw [← re_add_im ρ, re_eq_half hRH hρ]
      push_cast; ring
    have e1 : term (Real.log x) c T ρ = (√x * (1 - ρ.im/T) : ℝ) *
        exp ((ρ.im * (Real.log x + c/T) : ℝ) * I) := by
      have h1 : exp (Real.log x * ρ) * exp (c * ((ρ - 1/2)/T)) =
          (√x : ℝ) * exp ((ρ.im * (Real.log x + c/T) : ℝ) * I) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, ofReal_exp, ← exp_add, ← exp_add]
        congr 1
        conv_lhs => rw [e0]
        push_cast
        field_simp
        ring
      have h2 : 1 + I * ((ρ - 1/2)/T) = ((1 - ρ.im/T : ℝ) : ℂ) := by
        conv_lhs => rw [e0]
        push_cast
        linear_combination (ρ.im/T : ℂ) * I_sq
      rw [term, weight, h2, mul_left_comm, h1]
      push_cast
      ring
    rw [e1, ← ofReal_natCast, re_ofReal_mul, re_ofReal_mul, exp_ofReal_mul_I_re]
    ring
  rw [wave, Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp, div_ofReal_re, re_sum,
    Finset.sum_congr rfl key, ← Finset.mul_sum]
  generalize ∑ ρ ∈ zeros T, (mult ρ : ℝ) * ((1 - ρ.im/T) * Real.cos (ρ.im * _)) = A
  field_simp

/-- The area under the weight gives the shape of a peak: `2 ∫₀¹ (1 - u) cos(cu) du = sinc²(c/2)`. -/
theorem shape (c : ℝ) : 2 * (∫ u in (0:ℝ)..1, weight c (u * I)).re = Real.sinc (c/2) ^ 2 := by
  have h0 : ∀ u : ℝ, weight c (u * I) = (1 - u : ℝ) * exp ((c * u : ℝ) * I) := fun u => by
    rw [weight]
    congr 1
    · push_cast; linear_combination (u : ℂ) * I_sq
    · congr 1; push_cast; ring
  have h1 : (∫ u in (0:ℝ)..1, weight c (u * I)).re =
      ∫ u in (0:ℝ)..1, (1 - u) * Real.cos (c * u) := by
    have := (reCLM.intervalIntegral_comp_comm (μ := volume) (a := 0) (b := 1)
      (f := fun u : ℝ => weight c (u * I)) (Continuous.intervalIntegrable
        ((weight_diff c).continuous.comp (by fun_prop)) _ _)).symm
    rw [reCLM_apply] at this
    rw [this]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [reCLM_apply]
    rw [h0, re_ofReal_mul, exp_ofReal_mul_I_re]
  rw [h1]
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_mul, Real.cos_zero, mul_one, zero_div, Real.sinc_zero]
    rw [intervalIntegral.integral_sub (by simp) (by simp), integral_id]
    norm_num
  · have hd : ∀ u ∈ [[(0:ℝ), 1]], HasDerivAt
        (fun u : ℝ => (1 - u) * Real.sin (c * u) / c - Real.cos (c * u) / c^2)
        ((1 - u) * Real.cos (c * u)) u := fun u _ => by
      have k1 : HasDerivAt (fun u : ℝ => c * u) c u := by simpa using (hasDerivAt_id u).const_mul c
      have k2 : HasDerivAt (fun u : ℝ => (1 - u) * Real.sin (c * u) / c - Real.cos (c * u) / c^2)
          ((-1 * Real.sin (c * u) + (1 - u) * (Real.cos (c * u) * c)) / c
            - -Real.sin (c * u) * c / c^2) u :=
        ((((hasDerivAt_id u).const_sub 1).mul k1.sin).div_const c).sub (k1.cos.div_const (c^2))
      refine k2.congr_deriv ?_
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _), Real.sinc_of_ne_zero (by positivity)]
    have := Real.cos_sq_add_sin_sq (c/2)
    have h2 : Real.cos c = 1 - 2 * Real.sin (c/2)^2 := by
      have := Real.cos_two_mul' (c/2)
      rw [mul_div_cancel₀ _ two_ne_zero] at this
      linarith
    simp [h2]
    field_simp
    ring

/-- The limit of the wave near `x`, in terms of `left (log x)`, the average along `re s = 2`. -/
theorem wave_tendsto (hRH : RiemannHypothesis) {x v : ℝ} (hx : 1 < x)
    (hv : left (Real.log x) = v) (c : ℝ) :
    Tendsto (fun T => wave T (x * Real.exp (c/T))) atTop
      (𝓝 (-(x^2 / √x) * v * Real.sinc (c/2) ^ 2)) := by
  have hx0 : 0 < x := by linarith
  have h := (continuous_re.tendsto _).comp (averaged (Real.log_pos hx) c)
  have e : exp (2 * Real.log x) = (x^2 : ℝ) := by
    rw [← Real.exp_log hx0, ← Real.exp_nat_mul, Real.log_exp]; push_cast; rfl
  have h2 := h.const_mul (-(4 * Real.pi / √x))
  have e2 : -(4 * Real.pi / √x) * (exp (2 * Real.log x) * left (Real.log x) *
      (∫ u in (0:ℝ)..1, weight c (u * I)) / (2 * Real.pi)).re =
      -(x^2 / √x) * v * Real.sinc (c/2) ^ 2 := by
    rw [hv, e, ← shape, ← ofReal_mul, ← ofReal_ofNat, ← ofReal_mul, div_ofReal_re, re_ofReal_mul]
    generalize (∫ u in (0:ℝ)..1, weight c (u * I)).re = A
    field_simp
    ring
  rw [e2] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [wave_eq hRH hx0 hT]
  rfl

/-- **At a prime power.** Near `q = p^k`, at `q e^(c/T)`, the wave tends to
`(log p / √q) sinc²(c/2)`. At `c = 0` this is the height of the peak. -/
theorem wave_tendsto_prime_power (hRH : RiemannHypothesis) {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0)
    (c : ℝ) : Tendsto (fun T => wave T ((p^k : ℕ) * Real.exp (c/T))) atTop
      (𝓝 (Real.log p / √(p^k : ℕ) * Real.sinc (c/2) ^ 2)) := by
  have hn : 1 < p^k := Nat.one_lt_pow hk hp.one_lt
  have hv : left (Real.log (p^k : ℕ)) = (-(Real.log p) / ((p^k : ℕ):ℝ)^2 : ℝ) := by
    rw [left_nat hn, ArithmeticFunction.vonMangoldt_apply_pow hk,
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    push_cast; rfl
  convert wave_tendsto hRH (by exact_mod_cast hn) hv c using 2
  field_simp

/-- **Elsewhere.** Near any other `x > 1` the wave tends to `0`. -/
theorem wave_tendsto_zero (hRH : RiemannHypothesis) {x : ℝ} (hx : 1 < x)
    (hq : ∀ q : ℕ, IsPrimePow q → (q:ℝ) ≠ x) (c : ℝ) :
    Tendsto (fun T => wave T (x * Real.exp (c/T))) atTop (𝓝 0) := by
  have hv : left (Real.log x) = (0:ℝ) := by
    by_cases h : ∃ n : ℕ, (n:ℝ) = x
    · obtain ⟨n, rfl⟩ := h
      rw [left_nat (by exact_mod_cast hx), ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
        fun h => hq n h rfl]
      simp
    · rw [left_other (by linarith) (not_exists.mp h)]; simp
  simpa using wave_tendsto hRH hx hv c

/-! ### The ripples -/

/-- The shape in elementary terms. -/
theorem sinc_sq {c : ℝ} (hc : c ≠ 0) : Real.sinc (c/2) ^ 2 = 2 * (1 - Real.cos c) / c^2 := by
  have h := Real.cos_sq' (c/2)
  rw [Real.cos_sq, mul_div_cancel₀ c two_ne_zero] at h
  rw [Real.sinc_of_ne_zero (by positivity), div_pow, show Real.sin (c/2) ^ 2 = (1 - Real.cos c)/2 by
    linarith]
  field_simp

/-- At `c = ±3π` the shape is `4/(9π²)`, about `1/22` of the peak. -/
theorem sinc_sq_ripple {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Real.sinc (s * (3 * Real.pi) / 2) ^ 2 = 4 / (9 * Real.pi^2) := by
  have hcos : Real.cos (3 * Real.pi) = -1 := by
    rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
  rcases hs with rfl | rfl
  · rw [sinc_sq (by positivity), one_mul, hcos]; field_simp; norm_num
  · rw [sinc_sq (by simp), neg_one_mul, Real.cos_neg, hcos]; field_simp; norm_num

/-- For large `T`, the points `q e^(±3π/T)` are more than `2π/T` from every whole number, on the
log scale. -/
theorem ripple_apart {q : ℕ} (hq : 0 < q) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∀ᶠ T in atTop, ∀ n : ℕ, 1 ≤ n → 2 * Real.pi / T <
      |Real.log (q * Real.exp (s * (3 * Real.pi) / T)) - Real.log n| := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  -- other whole numbers are at least `1/(q+1)` from `q`
  have hgap : ∀ n : ℕ, 1 ≤ n → n ≠ q → 1/((q:ℝ) + 1) ≤ |Real.log q - Real.log n| := by
    intro n hn hnq
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    rcases lt_or_gt_of_ne hnq with h | h
    · have h1 : (n:ℝ) + 1 ≤ q := by exact_mod_cast h
      have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hq0 hn0)
      rw [Real.log_div hq0.ne' hn0.ne', inv_div] at h2
      refine le_trans ?_ (h2.trans (le_abs_self _))
      rw [one_sub_div hq0.ne', div_le_div_iff₀ (by positivity) hq0]
      nlinarith
    · have h1 : (q:ℝ) + 1 ≤ n := by exact_mod_cast h
      have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hn0 hq0)
      rw [Real.log_div hn0.ne' hq0.ne', inv_div] at h2
      rw [abs_sub_comm]
      refine le_trans ?_ (h2.trans (le_abs_self _))
      rw [one_sub_div hn0.ne', div_le_div_iff₀ (by positivity) hn0]
      nlinarith
  have hsmall : ∀ᶠ T : ℝ in atTop, 5 * Real.pi / T < 1/((q:ℝ) + 1) :=
    ((tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds (by positivity)))
  filter_upwards [hsmall, eventually_gt_atTop 0] with T h1 hT n hn
  rw [Real.log_mul hq0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h3 : |s * (3 * Real.pi) / T| = 3 * Real.pi / T := by
    have : 0 < 3 * Real.pi / T := by positivity
    rcases hs with rfl | rfl
    · rw [one_mul, abs_of_pos this]
    · rw [neg_one_mul, neg_div, abs_neg, abs_of_pos this]
  have h5 : 5 * Real.pi / T = 2 * Real.pi / T + 3 * Real.pi / T := by ring
  rcases eq_or_ne n q with rfl | hnq
  · rw [add_sub_cancel_left, h3]
    gcongr
    norm_num
  · have h4 := hgap n hn hnq
    have h6 := abs_sub_abs_le_abs_sub (Real.log q - Real.log n) (-(s * (3 * Real.pi) / T))
    rw [abs_neg, h3, sub_neg_eq_add, sub_add_eq_add_sub] at h6
    linarith

end ZetaWaves
