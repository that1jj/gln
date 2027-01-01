/-
SPDX-License-Identifier: Apache-2.0
Contributed by Derek Betances. For credit and sources see README.md in examples/zeta-waves.
-/
import ZetaWaves.Means
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The completed zeta function

`E s = s (1 - s) Λ(s)` is entire, has exactly the zeros of zeta in the critical strip, is symmetric,
and doesn't grow too fast. Along the line `re s = 2`, the average of `E'/E · e^(iLt)` sees only the
prime power that sits at `e^L`. -/

open Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexConjugate

namespace ZetaWaves

/-- `s (1 - s)` times the completed zeta function, without its poles. -/
noncomputable def E (s : ℂ) : ℂ := s * (1 - s) * completedRiemannZeta₀ s - 1

/-- The part of `E` that isn't zeta. -/
noncomputable def phi (s : ℂ) : ℂ := s * (1 - s) * Gammaℝ s

theorem E_diff : Differentiable ℂ E := by
  have := differentiable_completedZeta₀
  unfold E; fun_prop

theorem E_one_sub (s : ℂ) : E (1 - s) = E s := by
  unfold E; rw [completedRiemannZeta₀_one_sub]; ring

theorem E_zero : E 0 = -1 := by simp [E]
theorem E_one : E 1 = -1 := by simp [E]

theorem E_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) : E s = s * (1 - s) * completedRiemannZeta s := by
  have h1' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [completedRiemannZeta_eq, E]; field_simp; ring

theorem E_eq_phi {s : ℂ} (h0 : 0 < s.re) (h1 : s ≠ 1) : E s = phi s * riemannZeta s := by
  have hs : s ≠ 0 := by rintro rfl; simp at h0
  have := Gammaℝ_ne_zero_of_re_pos h0
  rw [E_eq hs h1, riemannZeta_def_of_ne_zero hs, phi]; field_simp

/-- `E` is real on the real line: shown factor by factor for `re s > 0`, then by `s ↦ 1 - s`. -/
theorem E_conj (s : ℂ) : E (conj s) = conj (E s) := by
  have key : ∀ s : ℂ, 0 < s.re → E (conj s) = conj (E s) := fun s hs => by
    by_cases h1 : s = 1
    · subst h1; simp [E_one]
    have h1' : conj s ≠ 1 := fun h => h1 (by simpa using congrArg conj h)
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hG : Gammaℝ (conj s) = conj (Gammaℝ s) := by
      simp only [Gammaℝ_def, cpow_def_of_ne_zero hpi, ← ofReal_log Real.pi_pos.le, map_mul,
        ← exp_conj, ← Gamma_conj, map_div₀, map_neg, conj_ofReal, map_ofNat]
    rw [E_eq_phi (by simpa using hs) h1', E_eq_phi hs h1, phi, phi, hG, riemannZeta_conj]
    simp
  rcases lt_or_ge 0 s.re with h | h
  · exact key s h
  · have := key (1 - s) (by simp; linarith)
    rwa [map_sub, map_one, E_one_sub, E_one_sub] at this

theorem phi_ne {s : ℂ} (h0 : 0 < s.re) (h1 : s ≠ 1) : phi s ≠ 0 := by
  have hs : s ≠ 0 := by rintro rfl; simp at h0
  exact mul_ne_zero (mul_ne_zero hs (sub_ne_zero.mpr (Ne.symm h1))) (Gammaℝ_ne_zero_of_re_pos h0)

/-- `E` has no zero with `re s ≥ 1`, because `ζ` has none. -/
theorem E_ne_of_one_le {s : ℂ} (h : 1 ≤ s.re) : E s ≠ 0 := by
  by_cases h1 : s = 1
  · subst h1; simp [E_one]
  · rw [E_eq_phi (by linarith) h1]
    exact mul_ne_zero (phi_ne (by linarith) h1) (riemannZeta_ne_zero_of_one_le_re h)

/-- Every zero of `E` lies in the critical strip. -/
theorem E_strip {s : ℂ} (h : E s = 0) : 0 < s.re ∧ s.re < 1 := by
  constructor
  · by_contra h0
    refine E_ne_of_one_le (s := 1 - s) ?_ (by rw [E_one_sub, h])
    simp; linarith
  · by_contra h1
    exact E_ne_of_one_le (not_lt.mp h1) h

/-- In the strip, `E` and `ζ` have the same zeros. -/
theorem E_zero_iff {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : E s = 0 ↔ riemannZeta s = 0 := by
  have h : s ≠ 1 := by rintro rfl; simp at h1
  rw [E_eq_phi h0 h, mul_eq_zero, or_iff_right (phi_ne h0 h)]

theorem Gammaℝ_diffAt {s : ℂ} (h0 : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have h := (differentiable_Gammaℝ_inv s).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos h0))
  have e : (fun s => (Gammaℝ s)⁻¹)⁻¹ = Gammaℝ := by ext; simp
  rwa [e] at h

theorem phi_diffAt {s : ℂ} (h0 : 0 < s.re) : DifferentiableAt ℂ phi s := by
  have := Gammaℝ_diffAt h0
  unfold phi; fun_prop

theorem open_right (a : ℝ) : IsOpen {s : ℂ | a < s.re} := isOpen_lt continuous_const continuous_re

theorem phi_analytic {s : ℂ} (h0 : 0 < s.re) : AnalyticAt ℂ phi s :=
  DifferentiableOn.analyticAt (s := {s : ℂ | 0 < s.re})
    (fun _ hw => (phi_diffAt hw).differentiableWithinAt) ((open_right 0).mem_nhds h0)

/-- In the strip, `E` and `ζ` have zeros of the same order. -/
theorem ord_E {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : ord E ρ = ord riemannZeta ρ := by
  have hne : ρ ≠ 1 := by rintro rfl; simp at h1
  have hz : AnalyticAt ℂ riemannZeta ρ :=
    DifferentiableOn.analyticAt (s := {1}ᶜ)
      (fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt)
      (isOpen_compl_singleton.mem_nhds hne)
  have hev : E =ᶠ[𝓝 ρ] phi * riemannZeta := by
    filter_upwards [(open_right 0).mem_nhds h0, isOpen_ne.mem_nhds hne] with w h2 h3
    exact E_eq_phi h2 h3
  unfold ord
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul (phi_analytic h0) hz,
    (phi_analytic h0).analyticOrderAt_eq_zero.mpr (phi_ne h0 hne), zero_add]

/-! ### Growth -/

/-- `completedRiemannZeta₀` is bounded on vertical strips: it is a Mellin transform. -/
theorem lam0_bound (A : ℝ) : ∃ C > 0, ∀ s : ℂ, |s.re| ≤ A → ‖completedRiemannZeta₀ s‖ ≤ C := by
  set P := HurwitzZeta.hurwitzEvenFEPair 0
  have hM : ∀ s : ℂ, MellinConvergent P.f_modif s := fun s =>
    (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  have h1 := (hM (A:ℂ)).norm
  have h2 := (hM (-A:ℂ)).norm
  have h12 := h1.add h2
  refine ⟨(∫ t in Ioi (0:ℝ), (‖((t:ℂ)^((A:ℂ) - 1)) • P.f_modif t‖ +
    ‖((t:ℂ)^((-A:ℂ) - 1)) • P.f_modif t‖)) + 1, ?_, fun s hs => ?_⟩
  · have : 0 ≤ ∫ t in Ioi (0:ℝ), (‖((t:ℂ)^((A:ℂ) - 1)) • P.f_modif t‖ +
      ‖((t:ℂ)^((-A:ℂ) - 1)) • P.f_modif t‖) := integral_nonneg fun t => by positivity
    linarith
  · have e : completedRiemannZeta₀ s = mellin P.f_modif (s/2) / 2 := rfl
    have hb : ‖mellin P.f_modif (s/2)‖ ≤ ∫ t in Ioi (0:ℝ), (‖((t:ℂ)^((A:ℂ) - 1)) • P.f_modif t‖ +
        ‖((t:ℂ)^((-A:ℂ) - 1)) • P.f_modif t‖) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on (hM (s/2)).norm h12 measurableSet_Ioi fun t ht => ?_
      have ht0 : (0:ℝ) < t := ht
      simp only [norm_smul]
      rw [← add_mul, norm_cpow_eq_rpow_re_of_pos ht0, norm_cpow_eq_rpow_re_of_pos ht0,
        norm_cpow_eq_rpow_re_of_pos ht0]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hs' := abs_le.mp hs
      have hr : (s/2 - 1 : ℂ).re = s.re/2 - 1 := by simp
      have hr1 : ((A:ℂ) - 1).re = A - 1 := by simp
      have hr2 : ((-A:ℂ) - 1).re = -A - 1 := by simp
      rw [hr, hr1, hr2]
      rcases le_total 1 t with h | h
      · have := Real.rpow_le_rpow_of_exponent_le h (show s.re/2 - 1 ≤ A - 1 by linarith)
        have h3 := Real.rpow_nonneg ht0.le (-A - 1)
        linarith
      · have := Real.rpow_le_rpow_of_exponent_ge ht0 h (show -A - 1 ≤ s.re/2 - 1 by linarith)
        have h3 := Real.rpow_nonneg ht0.le (A - 1)
        linarith
    rw [e, norm_div, Complex.norm_two]
    have := norm_nonneg (mellin P.f_modif (s/2))
    linarith

/-- The gamma function is largest on the real line. -/
theorem Gamma_le_re {w : ℂ} (hw : 0 < w.re) : ‖Gamma w‖ ≤ Real.Gamma w.re := by
  rw [Gamma_eq_integral hw, GammaIntegral, Real.Gamma_eq_integral hw]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0:ℝ) < t := ht
  simp only [norm_mul]
  rw [norm_cpow_eq_rpow_re_of_pos ht0]
  congr 1
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The gamma function is bounded on vertical strips, away from the real line. -/
theorem Gamma_upper (K : ℝ) (hK : 1 ≤ K) :
    ∃ C > 0, ∀ z : ℂ, |z.re| ≤ K → 1 ≤ |z.im| → ‖Gamma z‖ ≤ C := by
  have hc : ContinuousOn Real.Gamma (Icc 1 (2*K + 2)) := fun x hx =>
    (Real.differentiableAt_Gamma fun m h => by
      linarith [hx.1, (Nat.cast_nonneg m : (0:ℝ) ≤ m)]).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max C 1, by positivity, fun z hz hz1 => ?_⟩
  have step : ∀ n : ℕ, ‖Gamma z‖ ≤ ‖Gamma (z + n)‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_
      have : 1 ≤ ‖z + n‖ := by
        refine le_trans ?_ (abs_im_le_norm _)
        simpa using hz1
      have h : ‖Gamma (z + n)‖ ≤ ‖Gamma (z + n + 1)‖ := by
        rw [Gamma_add_one _ (norm_pos_iff.mp (by linarith)), norm_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) this
      rwa [show (z + n + 1 : ℂ) = z + ((n+1 : ℕ) : ℂ) by push_cast; ring] at h
  have hz' := abs_le.mp hz
  set n := ⌈K⌉₊ + 1 with hn
  have h1 : K ≤ ⌈K⌉₊ := Nat.le_ceil K
  have h2 : (⌈K⌉₊ : ℝ) < K + 1 := Nat.ceil_lt_add_one (by linarith)
  have hre : (z + n).re = z.re + ⌈K⌉₊ + 1 := by simp [hn]; ring
  have hmem : (z + n).re ∈ Icc 1 (2*K + 2) := by rw [hre]; constructor <;> linarith
  refine (step n).trans ((Gamma_le_re (by linarith [hmem.1])).trans ?_)
  have := hC _ hmem
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))

/-- On the line `re s = 1` it is not too small, by the reflection formula. -/
theorem Gamma_lower {y : ℝ} (hy : 1 ≤ y) : Real.exp (-(2*y)) ≤ ‖Gamma (1 + y * I)‖ := by
  have hy0 : (0:ℝ) < y := by linarith
  have hyI : (y * I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hy0.ne') I_ne_zero
  have h1 : Gamma (1 + y * I) = y * I * Gamma (y * I) := by rw [add_comm, Gamma_add_one _ hyI]
  have h2 : Gamma (1 - y * I) = conj (Gamma (1 + y * I)) := by
    rw [← Gamma_conj]; congr 1; simp [sub_eq_add_neg]
  have h3 := Gamma_mul_Gamma_one_sub (y * I)
  have h4 : ‖Gamma (1 + y * I)‖^2 * ‖sin (Real.pi * (y * I))‖ = y * Real.pi := by
    have hs : sin (Real.pi * (y * I)) ≠ 0 := by
      rw [show (Real.pi * (y * I) : ℂ) = ((Real.pi * y : ℝ) : ℂ) * I by push_cast; ring, sin_mul_I]
      refine mul_ne_zero ?_ I_ne_zero
      rw [← ofReal_sinh]
      exact_mod_cast (Real.sinh_pos_iff.mpr (by positivity)).ne'
    have h5 : Gamma (1 + y * I) * conj (Gamma (1 + y * I)) * sin (Real.pi * (y * I)) =
        y * I * Real.pi := by
      rw [← h2]
      conv_lhs => rw [h1]
      rw [show (y * I * Gamma (y * I) * Gamma (1 - y * I) * sin (Real.pi * (y * I)) : ℂ) =
        y * I * (Gamma (y * I) * Gamma (1 - y * I)) * sin (Real.pi * (y * I)) by ring, h3,
        mul_assoc, div_mul_cancel₀ _ hs]
    have h6 := congrArg norm h5
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_conj, norm_I, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hy0.le, Real.norm_of_nonneg Real.pi_pos.le] at h6
    rw [← h6]; ring
  have h7 : ‖sin (Real.pi * (y * I))‖ ≤ Real.exp (Real.pi * y) := by
    rw [show (Real.pi * (y * I) : ℂ) = ((Real.pi * y : ℝ) : ℂ) * I by push_cast; ring, sin_mul_I,
      norm_mul, norm_I, mul_one, ← ofReal_sinh, Complex.norm_real,
      Real.norm_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)), Real.sinh_eq]
    have := Real.exp_pos (-(Real.pi * y)); have := Real.exp_pos (Real.pi * y); linarith
  have h8 : 1 ≤ ‖Gamma (1 + y * I)‖^2 * Real.exp (Real.pi * y) := by
    have : 1 ≤ y * Real.pi := by nlinarith [Real.pi_gt_three]
    calc (1:ℝ) ≤ y * Real.pi := this
      _ = _ := h4.symm
      _ ≤ _ := by gcongr
  have h9 : Real.exp (-(2*y))^2 ≤ ‖Gamma (1 + y * I)‖^2 := by
    rw [← Real.exp_nat_mul]
    have h10 : Real.exp (-(Real.pi * y)) ≤ ‖Gamma (1 + y * I)‖^2 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; exact h8
    refine le_trans (Real.exp_le_exp.mpr ?_) h10
    push_cast; nlinarith [Real.pi_le_four]
  exact le_of_sq_le_sq h9 (norm_nonneg _)

/-- On the line `re s = 2`, `ζ` stays away from `0`: `1` outweighs the rest of the series. -/
theorem zeta_lower (t : ℝ) : 1/4 ≤ ‖riemannZeta (2 + t * I)‖ := by
  have hre : (2 + t * I : ℂ).re = 2 := by simp
  have hs0 : (2 + t * I : ℂ) ≠ 0 := fun h => by rw [h] at hre; simp at hre
  have hn : ∀ n : ℕ, ‖1 / (n:ℂ)^(2 + t * I : ℂ)‖ = 1/(n:ℝ)^2 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [hs0]
    · rw [norm_div, norm_one, norm_natCast_cpow_of_pos h, hre]; norm_num
  have hsum : Summable fun n : ℕ => 1 / (n:ℂ)^(2 + t * I : ℂ) :=
    Summable.of_norm (by simpa only [hn] using hasSum_zeta_two.summable)
  have h1 : riemannZeta (2 + t * I) = 1 + ∑' n : ℕ, 1 / ((n+2 : ℕ):ℂ)^(2 + t * I : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by rw [hre]; norm_num), ← hsum.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, hs0]
  have h2 : (1:ℝ) + ∑' n : ℕ, 1 / ((n+2 : ℕ):ℝ)^2 = Real.pi^2/6 := by
    rw [← hasSum_zeta_two.tsum_eq, ← hasSum_zeta_two.summable.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  have h3 : ‖∑' n : ℕ, 1 / ((n+2 : ℕ):ℂ)^(2 + t * I : ℂ)‖ ≤ ∑' n : ℕ, 1 / ((n+2 : ℕ):ℝ)^2 := by
    refine tsum_of_norm_bounded ?_ fun n => (hn (n+2)).le
    exact ((summable_nat_add_iff 2).mpr hasSum_zeta_two.summable).hasSum
  have h4 : ‖(1:ℂ)‖ ≤
      ‖riemannZeta (2 + t * I)‖ + ‖∑' n : ℕ, 1 / ((n+2 : ℕ):ℂ)^(2 + t * I : ℂ)‖ := by
    rw [h1]
    calc ‖(1:ℂ)‖ = ‖(1 + ∑' n : ℕ, 1 / ((n+2 : ℕ):ℂ)^(2 + t * I : ℂ)) -
        ∑' n : ℕ, 1 / ((n+2 : ℕ):ℂ)^(2 + t * I : ℂ)‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  rw [norm_one] at h4
  have h5 : Real.pi^2 ≤ 3.15^2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
  norm_num at h5
  linarith

/-- So `E` is not too small on the line `re s = 2`. -/
theorem E_lower {T : ℝ} (hT : 2 ≤ T) : Real.exp (-(4*T)) ≤ ‖E (2 + T * I)‖ := by
  set s : ℂ := 2 + T * I with hs
  have hre : s.re = 2 := by simp [hs]
  have h1 : s ≠ 1 := fun h => by rw [h] at hre; norm_num at hre
  rw [E_eq_phi (by rw [hre]; norm_num) h1, phi, norm_mul, norm_mul, norm_mul]
  have a1 : 2 ≤ ‖s‖ := by
    have := abs_re_le_norm s; rw [hre] at this; simpa using this
  have a2 : 1 ≤ ‖1 - s‖ := by
    have := abs_re_le_norm (1 - s)
    rw [sub_re, hre] at this; norm_num at this; exact this
  have a3 : Real.exp (-T) / 4 ≤ ‖Gammaℝ s‖ := by
    rw [Gammaℝ_def, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have e1 : (-s/2 : ℂ).re = -1 := by simp [hre]
    have e2 : s/2 = 1 + ((T/2 : ℝ) : ℂ) * I := by rw [hs]; push_cast; ring
    rw [e1, e2, Real.rpow_neg_one]
    have := Gamma_lower (y := T/2) (by linarith)
    rw [show 2*(T/2) = T by ring] at this
    have hp : (4:ℝ)⁻¹ ≤ Real.pi⁻¹ := inv_anti₀ Real.pi_pos Real.pi_le_four
    calc Real.exp (-T)/4 = 4⁻¹ * Real.exp (-T) := by ring
      _ ≤ _ := by gcongr
  have a4 := zeta_lower T
  have hexp : 16 * Real.exp (-(4*T)) ≤ Real.exp (-T) := by
    have h16 : (16:ℝ) ≤ Real.exp (3*T) := by
      have e1 : (16:ℝ) ≤ 2^4 := by norm_num
      have h2e : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
      calc (16:ℝ) ≤ 2^4 := e1
        _ ≤ Real.exp 1^4 := by gcongr
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    calc 16 * Real.exp (-(4*T)) ≤ Real.exp (3*T) * Real.exp (-(4*T)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-(4*T)) ≤ 1 * 1 * (Real.exp (-T)/4) * (1/4) := by linarith
    _ ≤ _ := by gcongr; linarith

/-- On a disc of radius 24 about `2 + iT` the function is at most `e^(KT)` times its value in the
middle. -/
theorem E_growth : ∃ K > 0, ∀ T : ℝ, 2 ≤ T → ∀ z : ℂ, ‖z - (2 + T * I)‖ ≤ 24 →
    ‖E z‖ ≤ Real.exp (K*T) * ‖E (2 + T * I)‖ := by
  obtain ⟨C, hC, hb⟩ := lam0_bound 26
  refine ⟨34 + C, by positivity, fun T hT z hz => ?_⟩
  have hc : ‖(2 + T * I : ℂ)‖ ≤ 2 + T := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    simp
  have hzn : ‖z‖ ≤ 26 + T := by
    calc ‖z‖ = ‖(z - (2 + T * I)) + (2 + T * I)‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hz1 : ‖1 - z‖ ≤ 27 + T := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hzre : |z.re| ≤ 26 := by
    have h1 := (abs_re_le_norm (z - (2 + T * I))).trans hz
    have h2 : (z - (2 + T * I)).re = z.re - 2 := by simp
    rw [h2] at h1
    have := abs_le.mp h1
    rw [abs_le]; constructor <;> linarith
  have h1 : ‖E z‖ ≤ (C + 1) * (27 + T)^2 := by
    unfold E
    calc ‖z * (1 - z) * completedRiemannZeta₀ z - 1‖
        ≤ ‖z‖ * ‖1 - z‖ * ‖completedRiemannZeta₀ z‖ + 1 := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul, norm_one]
      _ ≤ (27 + T) * (27 + T) * C + 1 := by
          have := hb z hzre
          gcongr
          linarith
      _ ≤ _ := by nlinarith
  have h2 : (27 + T)^2 ≤ Real.exp (30*T) := by
    have : 27 + T ≤ Real.exp (15*T) := by linarith [Real.add_one_le_exp (15*T)]
    calc (27 + T)^2 ≤ Real.exp (15*T)^2 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : C + 1 ≤ Real.exp (C*T) := by nlinarith [Real.add_one_le_exp (C*T)]
  calc ‖E z‖ ≤ (C + 1) * (27 + T)^2 := h1
    _ ≤ Real.exp (C*T) * Real.exp (30*T) := by gcongr
    _ = Real.exp ((34 + C)*T) * Real.exp (-(4*T)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := by gcongr; exact E_lower hT

/-! ### The gamma factor averages to zero along a wave -/

/-- `Γ'/Γ` grows more slowly than `|t|`. -/
theorem gamma_slow : ∀ ε > 0, ∀ᶠ U : ℝ in atTop, ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 →
    ‖logDeriv Gamma (σ + U * I)‖ ≤ ε * U := by
  intro ε hε
  set R := max (72/ε) 2
  have hR2 : 2 ≤ R := le_max_right _ _
  have hRε : 72/ε ≤ R := le_max_left _ _
  obtain ⟨C, hC, hb⟩ := Gamma_upper (1 + R) (by linarith)
  filter_upwards [eventually_ge_atTop (R + 1), eventually_ge_atTop C] with U hU1 hU2 σ h1 h2
  set c : ℂ := 1 + U * I with hc
  have hball : ∀ z ∈ ball c R, |z.re| ≤ 1 + R ∧ 1 ≤ |z.im| := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have r1 := (abs_re_le_norm (z - c)).trans hz.le
    have i1 := (abs_im_le_norm (z - c)).trans hz.le
    have e1 : (z - c).re = z.re - 1 := by simp [hc]
    have e2 : (z - c).im = z.im - U := by simp [hc]
    rw [e1, abs_le] at r1; rw [e2, abs_le] at i1
    constructor
    · rw [abs_le]; constructor <;> linarith
    · exact le_trans (by linarith) (le_abs_self _)
  have hnat : ∀ z ∈ ball c R, ∀ m : ℕ, z ≠ -m := by
    intro z hz m h
    have := (hball z hz).2
    rw [h] at this; simp at this; linarith
  have hlow := Gamma_lower (y := U) (by linarith)
  have h := logDeriv_le (g := Gamma) (c := c) (R := R) (M := C + 2*U) (by linarith) (by linarith)
    (fun z hz => (differentiableAt_Gamma z (hnat z hz)).differentiableWithinAt)
    (fun z hz => Gamma_ne_zero (hnat z hz)) (fun z hz => by
      have h3 := hb z (hball z hz).1 (hball z hz).2
      calc ‖Gamma z‖ ≤ C := h3
        _ ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
        _ = Real.exp (C + 2*U) * Real.exp (-(2*U)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := by gcongr) (z := σ + U * I) (by
      have : (σ + U * I - c : ℂ) = ((σ - 1 : ℝ) : ℂ) := by rw [hc]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have h4 : 72 ≤ ε * R := by rw [div_le_iff₀ hε] at hRε; linarith
  nlinarith

/-- The logarithmic derivative of everything in `E` that isn't zeta. -/
noncomputable def B : ℂ → ℂ := logDeriv phi

theorem B_diffAt {s : ℂ} (h : 1 < s.re) : DifferentiableAt ℂ B s := by
  have h1 : s ≠ 1 := by rintro rfl; simp at h
  exact ((phi_analytic (by linarith)).deriv.differentiableAt).div (phi_diffAt (by linarith))
    (phi_ne (by linarith) h1)

/-- `B` in terms of `Γ'/Γ`. -/
theorem B_eq {s : ℂ} (h : 1 < s.re) :
    B s = 1/s + 1/(s - 1) + (-(Real.log Real.pi : ℂ)/2 + logDeriv Gamma (s/2)/2) := by
  have hs : s ≠ 0 := by rintro rfl; simp at h; linarith
  have h1 : s ≠ 1 := by rintro rfl; simp at h
  have h1' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h1'' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hG : ∀ m : ℕ, s/2 ≠ -m := fun m hm => by
    have := congrArg re hm
    simp at this
    linarith
  have hG0 := Gamma_ne_zero hG
  have d1 : HasDerivAt (fun s : ℂ => s * (1 - s)) (1 * (1 - s) + s * (0 - 1)) s := by
    exact (hasDerivAt_id s).mul ((hasDerivAt_const s 1).sub (hasDerivAt_id s))
  have d2 : HasDerivAt (fun s : ℂ => (Real.pi:ℂ)^(-s/2))
      ((Real.pi:ℂ)^(-s/2) * log Real.pi * (-1/2)) s := by
    have := ((hasDerivAt_id s).neg.div_const 2).const_cpow (c := (Real.pi:ℂ)) (Or.inl hpi)
    simpa using this
  have d3 : HasDerivAt (fun s : ℂ => Gamma (s/2)) (deriv Gamma (s/2) * (1/2)) s := by
    have := (differentiableAt_Gamma _ hG).hasDerivAt.comp s ((hasDerivAt_id s).div_const 2)
    simpa [Function.comp_def] using this
  have d := d1.mul (d2.mul d3)
  have hphi : phi = fun s => s * (1 - s) * ((Real.pi:ℂ)^(-s/2) * Gamma (s/2)) := by
    ext s; rw [phi, Gammaℝ_def]
  have hd : deriv phi s = (1 * (1 - s) + s * (0 - 1)) * ((Real.pi:ℂ)^(-s/2) * Gamma (s/2)) +
      s * (1 - s) * ((Real.pi:ℂ)^(-s/2) * log Real.pi * (-1/2) * Gamma (s/2) +
        (Real.pi:ℂ)^(-s/2) * (deriv Gamma (s/2) * (1/2))) := by rw [hphi]; exact d.deriv
  rw [B, logDeriv_apply, hd, hphi, logDeriv_apply, ofReal_log Real.pi_pos.le]
  beta_reduce
  field_simp
  ring

/-- What the logarithmic derivative gains two units further to the right. -/
noncomputable def D (s : ℂ) : ℂ := 1/(s + 2) + 1/(s + 1) - 1/(s - 1)

theorem B_shift {s : ℂ} (h : s.re = 2) : B (s + 2) = B s + D s := by
  have hs : s ≠ 0 := by rintro rfl; simp at h
  have h1 : s - 1 ≠ 0 := fun h0 => by
    have := congrArg re h0; norm_num [h] at this
  have h2 : s + 2 ≠ 0 := fun h0 => by have := congrArg re h0; norm_num [h] at this
  have h3 : s + 1 ≠ 0 := fun h0 => by have := congrArg re h0; norm_num [h] at this
  have hG : ∀ m : ℕ, s/2 ≠ -m := fun m hm => by
    have := congrArg re hm
    simp [h] at this
    linarith
  have hG0 := Gamma_ne_zero hG
  have hgam : logDeriv Gamma (s/2 + 1) = logDeriv Gamma (s/2) + 2/s := by
    have h2s : s/2 ≠ 0 := div_ne_zero hs two_ne_zero
    rw [logDeriv_apply, logDeriv_apply, deriv_Gamma_add_one _ h2s, Gamma_add_one _ h2s]
    field_simp
    ring
  rw [B_eq (by simp [h]; norm_num), B_eq (by rw [h]; norm_num),
    show (s + 2)/2 = s/2 + 1 by ring, hgam, D, show s + 2 - 1 = s + 1 by ring]
  field_simp
  ring

theorem norm_inv_le {z : ℂ} {U : ℝ} (hU : 0 < U) (h : U ≤ |z.im|) : ‖1/z‖ ≤ U⁻¹ := by
  rw [norm_div, norm_one, one_div]
  exact inv_anti₀ hU (h.trans (abs_im_le_norm z))

/-- `B` grows more slowly than `|t|`. -/
theorem B_slow : ∀ ε > 0, ∀ᶠ U : ℝ in atTop, ∀ σ : ℝ, 2 ≤ σ → σ ≤ 4 →
    ‖B (σ + U * I)‖ ≤ ε * U := by
  intro ε hε
  have h1 := (gamma_slow ε hε)
  have h2 : ∀ᶠ U : ℝ in atTop, ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖logDeriv Gamma (σ + ((U/2 : ℝ):ℂ) * I)‖ ≤ ε * (U/2) :=
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually h1
  filter_upwards [h2, eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop ((1 + |Real.log Real.pi|)/(ε/2))] with U hU hU2 hU3 σ hs1 hs2
  rw [B_eq (by simp; linarith)]
  have hU0 : 0 < U := by linarith
  have a1 : ‖1/(σ + U * I : ℂ)‖ ≤ U⁻¹ := norm_inv_le hU0 (by simp [abs_of_pos hU0])
  have a2 : ‖1/(σ + U * I - 1 : ℂ)‖ ≤ U⁻¹ := norm_inv_le hU0 (by simp [abs_of_pos hU0])
  have a3 : U⁻¹ ≤ 1/2 := by rw [inv_le_comm₀ hU0 (by norm_num)]; linarith
  have a4 := hU (σ/2) (by linarith) (by linarith)
  rw [show (((σ/2 : ℝ):ℂ) + ((U/2 : ℝ):ℂ) * I) = (σ + U * I)/2 by push_cast; ring] at a4
  have a5 : ‖(-(Real.log Real.pi : ℂ)/2)‖ ≤ |Real.log Real.pi| := by
    rw [norm_div, norm_neg, Complex.norm_real, Complex.norm_two, Real.norm_eq_abs]
    linarith [abs_nonneg (Real.log Real.pi)]
  have a6 : ‖logDeriv Gamma ((σ + U * I)/2)/2‖ ≤ ε * U / 4 := by
    rw [norm_div, Complex.norm_two]; linarith
  rw [div_le_iff₀ (by positivity)] at hU3
  calc _ ≤ ‖1/(σ + U * I : ℂ)‖ + ‖1/(σ + U * I - 1 : ℂ)‖ + (‖(-(Real.log Real.pi : ℂ)/2)‖ +
      ‖logDeriv Gamma ((σ + U * I)/2)/2‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ _ := by nlinarith

/-! ### The line at 2 -/


theorem line_cont : Continuous fun t : ℝ => (2 + t * I : ℂ) :=
  continuous_const.add (continuous_ofReal.mul continuous_const)

theorem line_ne (k : ℂ) (t : ℝ) (hk : 2 + k.re ≠ 0) : (2 + t * I + k : ℂ) ≠ 0 := fun h0 => by
  exact hk (by simpa using congrArg re h0)

theorem inv_cont (k : ℂ) (hk : 2 + k.re ≠ 0) : Continuous fun t : ℝ => 1/(2 + t * I + k : ℂ) := by
  simp only [one_div]
  exact (line_cont.fun_add continuous_const).inv₀ fun t => line_ne k t hk

theorem D_cont : Continuous fun t : ℝ => D (2 + t * I) := by
  have h1 := inv_cont 2 (by norm_num)
  have h2 := inv_cont 1 (by norm_num)
  have h3 := inv_cont (-1) (by norm_num)
  have h4 := (h1.fun_add h2).fun_sub h3
  simpa only [D, sub_eq_add_neg] using h4

theorem D_bound {t : ℝ} (ht : 0 < t) : ‖D (2 + t * I)‖ ≤ 3 * t⁻¹ := by
  have a1 : ‖1/(2 + t * I + 2 : ℂ)‖ ≤ t⁻¹ := norm_inv_le ht (by simp [abs_of_pos ht])
  have a2 : ‖1/(2 + t * I + 1 : ℂ)‖ ≤ t⁻¹ := norm_inv_le ht (by simp [abs_of_pos ht])
  have a3 : ‖1/(2 + t * I - 1 : ℂ)‖ ≤ t⁻¹ := norm_inv_le ht (by simp [abs_of_pos ht])
  unfold D
  calc _ ≤ ‖1/(2 + t * I + 2 : ℂ)‖ + ‖1/(2 + t * I + 1 : ℂ)‖ + ‖1/(2 + t * I - 1 : ℂ)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by linarith

theorem D_zero : Tendsto (fun t : ℝ => D (2 + t * I)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => 3 * t⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (3:ℝ)
  exact squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun t ht => D_bound ht) h

/-- The gamma factor averages to `0` along a wave. -/
theorem mean_B {L : ℝ} (hL : L ≠ 0) :
    Mean (fun t => B (2 + t * I) * exp (L * t * I)) 0 := by
  exact mean_shift hL (fun s h => B_diffAt (by linarith)) (fun s h => B_shift h) D_cont D_zero
    B_slow

/-! ### The right side: the primes -/

/-- What is left of the prime powers at `e^L`. -/
noncomputable def left (L : ℝ) : ℂ :=
  ∑' n : ℕ, if L - Real.log n = 0 then -(ArithmeticFunction.vonMangoldt n : ℂ)/(n:ℂ)^2 else 0

/-- `ζ'/ζ` on the line `re s = 2`, as a sum of waves, one for each prime power. -/
theorem zeta_series {L t : ℝ} : logDeriv riemannZeta (2 + t * I) * exp (L * t * I) =
    ∑' n : ℕ, (-(ArithmeticFunction.vonMangoldt n : ℂ)/(n:ℂ)^2) *
      exp ((L - Real.log n : ℝ) * t * I) := by
  have hre : 1 < (2 + t * I : ℂ).re := by simp
  have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
  have h2 : logDeriv riemannZeta (2 + t * I) =
      -LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 + t * I) := by
    rw [h, logDeriv_apply]; ring
  rw [h2, LSeries, ← tsum_neg, ← tsum_mul_right]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn]
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    have hp : (n:ℂ)^(2 + t * I : ℂ) = (n:ℂ)^2 * exp (Real.log n * t * I) := by
      rw [cpow_add _ _ hn', cpow_ofNat, cpow_def_of_ne_zero hn', ← natCast_log]
      congr 2; push_cast; ring
    have he : exp ((L - Real.log n : ℝ) * t * I) = exp (L * t * I) / exp (Real.log n * t * I) := by
      rw [← exp_sub]; congr 1; push_cast; ring
    rw [hp, he]
    field_simp

theorem mangoldt_summable :
    Summable fun n : ℕ => ‖-(ArithmeticFunction.vonMangoldt n : ℂ)/(n:ℂ)^2‖ := by
  have := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)).norm
  refine this.congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, cpow_ofNat, neg_div, norm_neg]

theorem E_logDeriv {s : ℂ} (h : 1 < s.re) : logDeriv E s = B s + logDeriv riemannZeta s := by
  have h1 : s ≠ 1 := by rintro rfl; simp at h
  have hev : E =ᶠ[𝓝 s] fun s => phi s * riemannZeta s := by
    filter_upwards [(open_right 1).mem_nhds h] with w hw
    have hw' : (1:ℝ) < w.re := hw
    exact E_eq_phi (by linarith) (by rintro rfl; simp at hw')
  rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_fun_mul s (phi_ne (by linarith) h1)
    (riemannZeta_ne_zero_of_one_le_re h.le) (phi_diffAt (by linarith))
    (differentiableAt_riemannZeta h1), B]

theorem E_logDeriv_cont : Continuous fun t : ℝ => logDeriv E (2 + t * I) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have h : ContinuousAt (logDeriv E) (2 + t * I) :=
    ((E_diff.analyticAt _).deriv.continuousAt).div (E_diff.continuous.continuousAt)
      (E_ne_of_one_le (by simp))
  exact ContinuousAt.comp (g := logDeriv E) (f := fun t : ℝ => (2 + t * I : ℂ)) h (by fun_prop)

theorem B_cont : Continuous fun t : ℝ => B (2 + t * I) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact ContinuousAt.comp (g := B) (f := fun t : ℝ => (2 + t * I : ℂ))
    (B_diffAt (by simp)).continuousAt (by fun_prop)

/-- **The average along the line at 2** sees only the prime power that sits at `e^L`. -/
theorem mean_E {L : ℝ} (hL : L ≠ 0) :
    Mean (fun t => logDeriv E (2 + t * I) * exp (L * t * I)) (left L) := by
  have h1 := mean_B hL
  have e2 : (fun t : ℝ => ∑' n : ℕ, (-(ArithmeticFunction.vonMangoldt n : ℂ)/(n:ℂ)^2) *
      exp ((L - Real.log n : ℝ) * t * I)) =
      fun t : ℝ => (logDeriv E (2 + t * I) - B (2 + t * I)) * exp (L * t * I) := by
    ext t
    rw [← zeta_series, E_logDeriv (by simp), add_sub_cancel_left]
  have h2 : Mean (fun t : ℝ => (logDeriv E (2 + t * I) - B (2 + t * I)) * exp (L * t * I))
      (left L) := by
    rw [← e2]
    exact mean_series mangoldt_summable (fun n : ℕ => L - Real.log n)
  have cexpL : Continuous fun t : ℝ => exp (L * t * I) := by fun_prop
  have h3 := h1.add (B_cont.fun_mul cexpL)
    ((E_logDeriv_cont.fun_sub B_cont).fun_mul cexpL) h2
  rw [zero_add] at h3
  have e3 : (fun t : ℝ => logDeriv E (2 + t * I) * exp (L * t * I)) = fun t : ℝ =>
      B (2 + t * I) * exp (L * t * I) +
        (logDeriv E (2 + t * I) - B (2 + t * I)) * exp (L * t * I) := by
    ext t; ring
  rw [e3]; exact h3

/-- At a whole number `n > 1` the average is `-Λ(n)/n²`, with von Mangoldt's `Λ`. -/
theorem left_nat {n : ℕ} (hn : 1 < n) :
    left (Real.log n) = -(ArithmeticFunction.vonMangoldt n : ℂ)/(n:ℂ)^2 := by
  unfold left
  rw [tsum_eq_single n fun m hm => ?_]
  · simp
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · refine ite_eq_right fun h => hm ?_
    exact_mod_cast Real.log_injOn_pos (mem_Ioi.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)))
      (mem_Ioi.mpr (Nat.cast_pos.mpr (zero_lt_one.trans hn))) (sub_eq_zero.mp h).symm

/-- Where there is no whole number, nothing is left. -/
theorem left_other {x : ℝ} (hx : 0 < x) (h : ∀ n : ℕ, (n:ℝ) ≠ x) : left (Real.log x) = 0 := by
  unfold left
  refine (tsum_congr fun m => ?_).trans (tsum_zero (α := ℂ) (β := ℕ))
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · exact ite_eq_right fun h0 => h m (Real.log_injOn_pos
      (mem_Ioi.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))) hx (sub_eq_zero.mp h0).symm)

theorem left_neg {L : ℝ} (hL : L < 0) : left L = 0 := by
  unfold left
  refine (tsum_congr fun m => ?_).trans (tsum_zero (α := ℂ) (β := ℕ))
  exact ite_eq_right fun h0 => by linarith [Real.log_natCast_nonneg m]

end ZetaWaves
