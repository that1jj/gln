/-
SPDX-License-Identifier: Apache-2.0
Contributed by Derek Betances. For credit and sources see README.md in examples/zeta-waves.
-/
import ZetaWaves.Rectangle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Long averages

Averages along a half-line: of waves, of sums of waves, and with a weight that falls to zero at the
end. Nothing about zeta here. -/

open Complex Set MeasureTheory Filter Topology Metric

namespace ZetaWaves

/-- The average of `a` from `0` to `U` tends to `l`. -/
def Mean (a : ℝ → ℂ) (l : ℂ) : Prop :=
  Tendsto (fun U : ℝ => (∫ t in (0:ℝ)..U, a t) / U) atTop (𝓝 l)

/-- The running integral of `a` is at most `ε t`, up to a constant, if `a` averages to `0`. -/
theorem Mean.primitive_le {a : ℝ → ℂ} (ha : Continuous a) (h : Mean a 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → ‖∫ s in (0:ℝ)..t, a s‖ ≤ K + ε * t := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h ε hε
  have hc : Continuous fun t : ℝ => ∫ s in (0:ℝ)..t, a s :=
    intervalIntegral.continuous_primitive (fun _ _ => ha.intervalIntegrable _ _) 0
  obtain ⟨K, hK⟩ :=
    (isCompact_Icc (a := (0:ℝ)) (b := N)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun t ht => ?_⟩
  rcases le_total t N with h1 | h1
  · linarith [hK t ⟨ht, h1⟩, le_max_left K 0, mul_nonneg hε.le ht]
  · rcases ht.eq_or_lt with rfl | ht0
    · simp
    · have h2 := (hN t h1).le
      rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg ht,
        div_le_iff₀ ht0] at h2
      linarith [le_max_right K 0]

/-- A function that tends to `0` averages to `0`. -/
theorem mean_of_tendsto {a : ℝ → ℂ} (ha : Continuous a) (h : Tendsto a atTop (𝓝 0)) :
    Mean a 0 := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    (((tendsto_zero_iff_norm_tendsto_zero.mp h).eventually (gt_mem_nhds (half_pos hε))).and
      (eventually_ge_atTop 0))
  have hX0 := (hX X le_rfl).2
  set K := ‖∫ t in (0:ℝ)..X, a t‖
  refine ⟨max X (2*K/ε + 1), fun U hU => ?_⟩
  have hXU : X ≤ U := (le_max_left _ _).trans hU
  have hKU : 2*K/ε < U := by linarith [(le_max_right _ _).trans hU]
  have hU0 : 0 < U := lt_of_le_of_lt (by positivity) hKU
  rw [div_lt_iff₀ hε] at hKU
  rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hU0.le, div_lt_iff₀ hU0,
    ← intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable 0 X)
      (ha.intervalIntegrable X U)]
  have h2 : ‖∫ t in X..U, a t‖ ≤ ε/2 * |U - X| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [uIoc_of_le hXU] at ht
      exact (hX t ht.1.le).1.le
  rw [abs_of_nonneg (by linarith)] at h2
  refine (norm_add_le _ _).trans_lt ?_
  nlinarith

theorem Mean.add {a b : ℝ → ℂ} {l m : ℂ} (ha : Continuous a) (hb : Continuous b)
    (h1 : Mean a l) (h2 : Mean b m) : Mean (fun t => a t + b t) (l + m) := by
  refine (Tendsto.add h1 h2).congr fun U => ?_
  rw [intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    add_div]

theorem Mean.conj {a : ℝ → ℂ} {l : ℂ} (h : Mean a l) :
    Mean (fun t => (starRingEnd ℂ) (a t)) ((starRingEnd ℂ) l) := by
  refine ((Complex.continuous_conj.tendsto l).comp h).congr fun U => ?_
  simp only [Function.comp, map_div₀, conj_ofReal]
  congr 1
  exact intervalIntegral.intervalIntegral_conj.symm

/-! ### A weight that falls to zero -/

/-- The weight `(1 + iz) e^(cz)`. At `z = iu` it is `(1 - u) e^(icu)`, so it vanishes at `z = i`. -/
noncomputable def weight (c : ℝ) (z : ℂ) : ℂ := (1 + I * z) * exp (c * z)

theorem weight_diff (c : ℝ) : ContDiff ℂ 1 (weight c) := by unfold weight; fun_prop

/-- If `a` averages to `0`, so does `a` with the weight. -/
theorem Mean.weighted_zero {a : ℝ → ℂ} (ha : Continuous a) (h : Mean a 0) {τ : ℝ → ℝ}
    (hτ : ∀ᶠ T in atTop, T ≤ τ T ∧ τ T ≤ T + 1) (c e : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun T : ℝ => (∫ t in y..τ T, a t * weight c ((e + t * I) / T)) / T) atTop (𝓝 0) := by
  have hwc := weight_diff c
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0:ℂ) (|e| + 2)).exists_bound_of_continuousOn
    hwc.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall (0:ℂ) (|e| + 2)).exists_bound_of_continuousOn
    (hwc.continuous_deriv le_rfl).continuousOn
  set C := max (max C₁ C₂) 0
  have hC0 : 0 ≤ C := le_max_right _ _
  refine Metric.tendsto_atTop.mpr fun δ hδ => ?_
  set ε := δ / (16 * (C + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨K, hK0, hK⟩ := h.primitive_le ha hε0
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hτ
  refine ⟨max (max T₀ (y + 1)) (8*C*K/δ + 1), fun T hT => ?_⟩
  obtain ⟨h1, h2⟩ := hT₀ T ((le_max_left _ _).trans ((le_max_left _ _).trans hT))
  have hyT : y + 1 ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hKT : 8*C*K/δ < T := by linarith [(le_max_right _ _).trans hT]
  have hT0 : 0 < T := by linarith
  have hT' : (T:ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
  have hyτ : y ≤ τ T := by linarith
  -- integrate by parts, with the running integral `P` of `a`
  set P : ℝ → ℂ := fun t => ∫ s in (0:ℝ)..t, a s
  set w : ℝ → ℂ := fun t => weight c ((e + t * I) / T)
  set w' : ℝ → ℂ := fun t => deriv (weight c) ((e + t * I) / T) * (I / T)
  have hw : ∀ t, HasDerivAt w (w' t) t := fun t => by
    have k : HasDerivAt (fun z : ℂ => (e + z * I) / T) (I / T) t := by
      simpa using (((hasDerivAt_id (t:ℂ)).mul_const I).const_add (e:ℂ)).div_const (T:ℂ)
    exact ((hwc.differentiable one_ne_zero _).hasDerivAt.comp (t:ℂ) k).comp_ofReal
  have hw'c : Continuous w' := by
    fun_prop
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := y) (b := τ T)
    (fun t _ => hw t) (fun t _ => (ha.integral_hasStrictDerivAt 0 t).hasDerivAt)
    (hw'c.intervalIntegrable _ _) (ha.intervalIntegrable _ _)
  -- bounds on the range of integration
  have hball : ∀ t ∈ Icc y (τ T), (e + t * I) / T ∈ closedBall (0:ℂ) (|e| + 2) := fun t ht => by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hT0.le,
      div_le_iff₀ hT0]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (hy.trans ht.1)]
    nlinarith [abs_nonneg e, ht.2]
  have bw : ∀ t ∈ Icc y (τ T), ‖w t‖ ≤ C := fun t ht =>
    (hC₁ _ (hball t ht)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have bw' : ∀ t ∈ Icc y (τ T), ‖w' t‖ ≤ C / T := fun t ht => by
    rw [norm_mul, norm_div, norm_I, Complex.norm_real, Real.norm_of_nonneg hT0.le, mul_one_div]
    gcongr
    exact (hC₂ _ (hball t ht)).trans ((le_max_right _ _).trans (le_max_left _ _))
  set B := K + ε * (2 * T) with hB
  have hB0 : 0 ≤ B := by positivity
  have bP : ∀ t ∈ Icc y (τ T), ‖P t‖ ≤ B := fun t ht =>
    (hK t (hy.trans ht.1)).trans (by rw [hB]; gcongr; linarith [ht.2])
  have b3 : ‖∫ t in y..τ T, w' t * P t‖ ≤ C / T * B * |τ T - y| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [uIoc_of_le hyτ] at ht
      have ht' := Ioc_subset_Icc_self ht
      rw [norm_mul]
      exact mul_le_mul (bw' t ht') (bP t ht') (norm_nonneg _) (by positivity)
  have b4 : C / T * B * |τ T - y| ≤ 2 * C * B := by
    rw [abs_of_nonneg (by linarith)]
    calc C / T * B * (τ T - y) ≤ C / T * B * (2 * T) := by gcongr; linarith
      _ = 2 * C * B := by field_simp
  have b1 := mul_le_mul (bw _ (right_mem_Icc.mpr hyτ)) (bP _ (right_mem_Icc.mpr hyτ))
    (norm_nonneg _) hC0
  have b2 := mul_le_mul (bw _ (left_mem_Icc.mpr hyτ)) (bP _ (left_mem_Icc.mpr hyτ))
    (norm_nonneg _) hC0
  rw [← norm_mul] at b1 b2
  have key : ‖∫ t in y..τ T, a t * w t‖ ≤ 4 * C * B := by
    simp only [mul_comm (a _)]
    rw [hparts]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    linarith
  rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hT0.le, div_lt_iff₀ hT0]
  refine key.trans_lt ?_
  rw [div_lt_iff₀ hδ] at hKT
  have hCε : 16 * C * ε ≤ δ := by
    rw [hε, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  rw [hB]
  nlinarith

/-- **The average with the weight.** If `a` averages to `l`, then `a` with the weight averages to
`l · ∫₀¹ (1 - u) e^(icu) du`. -/
theorem Mean.weighted {a : ℝ → ℂ} {l : ℂ} (ha : Continuous a) (h : Mean a l) {τ : ℝ → ℝ}
    (hτ : ∀ᶠ T in atTop, T ≤ τ T ∧ τ T ≤ T + 1) (c e : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun T : ℝ => (∫ t in y..τ T, a t * weight c ((e + t * I) / T)) / T) atTop
      (𝓝 (l * ∫ u in (0:ℝ)..1, weight c (u * I))) := by
  have hwc := (weight_diff c).continuous
  -- the constant part
  have hF : Continuous fun q : ℝ × ℝ => ∫ u in (0:ℝ)..q.2, weight c (e * q.1 + u * I) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (q : ℝ × ℝ) (u : ℝ) => weight c (e * q.1 + u * I)) (by fun_prop) continuous_snd
  have hτ1 : Tendsto (fun T => τ T / T) atTop (𝓝 1) := by
    have hu : Tendsto (fun T : ℝ => 1 + T⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_inv_atTop_zero.const_add (1:ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [hτ, eventually_gt_atTop 0] with T h1 h2
      rw [le_div_iff₀ h2]; linarith [h1.1]
    · filter_upwards [hτ, eventually_gt_atTop 0] with T h1 h2
      rw [div_le_iff₀ h2, add_mul, inv_mul_cancel₀ h2.ne']; linarith [h1.2]
  have hone : Tendsto (fun T : ℝ => (∫ t in y..τ T, weight c ((e + t * I) / T)) / T) atTop
      (𝓝 (∫ u in (0:ℝ)..1, weight c (u * I))) := by
    have k1 := (hF.tendsto (0, 1)).comp (tendsto_inv_atTop_zero.prodMk_nhds hτ1)
    have k2 := (hF.tendsto (0, 0)).comp (tendsto_inv_atTop_zero.prodMk_nhds
      ((tendsto_const_nhds (x := y)).div_atTop tendsto_id))
    have k3 := k1.sub k2
    simp only [ofReal_zero, mul_zero, zero_add, intervalIntegral.integral_same, sub_zero] at k3
    refine k3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have hT' : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have hi : ∀ p q : ℝ, IntervalIntegrable (fun u : ℝ => weight c (e * (T⁻¹ : ℝ) + u * I))
        volume p q := fun p q => Continuous.intervalIntegrable (by fun_prop) _ _
    simp only [Function.comp, id]
    rw [intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]
    have := intervalIntegral.integral_comp_div (a := y) (b := τ T)
      (fun u : ℝ => weight c (e * (T⁻¹ : ℝ) + u * I)) hT.ne'
    rw [← inv_smul_eq_iff₀ hT.ne'] at this
    rw [← this, real_smul, div_eq_inv_mul, ofReal_inv]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    congr 1
    push_cast
    field_simp
  -- the rest
  have hb : Continuous fun t => a t - l := ha.sub continuous_const
  have hb0 : Mean (fun t => a t - l) 0 := by
    have := h.sub_const l
    rw [sub_self] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with U hU
    have hU' : (U:ℂ) ≠ 0 := by exact_mod_cast hU.ne'
    rw [intervalIntegral.integral_sub (ha.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero,
      real_smul]
    field_simp
  have := (hone.const_mul l).add (hb0.weighted_zero hb hτ c e hy)
  rw [add_zero] at this
  refine this.congr fun T => ?_
  have hi : Continuous fun t : ℝ => weight c ((e + t * I) / T) := by fun_prop
  rw [← mul_div_assoc, ← add_div, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((continuous_const.fun_mul hi).intervalIntegrable _ _)
      ((hb.fun_mul hi).intervalIntegrable _ _)]
  congr 1
  exact intervalIntegral.integral_congr fun t _ => by ring

/-! ### Waves -/

theorem mean_wave_le (w : ℝ) {U : ℝ} (hU : 0 < U) :
    ‖(∫ t in (0:ℝ)..U, exp (w * t * I)) / U‖ ≤ 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hU.le, div_le_one hU]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := U) (C := 1)
    (f := fun t : ℝ => exp (w * t * I)) fun t _ => by
      rw [show (w * t * I : ℂ) = ((w * t : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  simpa [abs_of_pos hU] using this

/-- A wave averages to `0`, unless it stands still. -/
theorem mean_wave (w : ℝ) :
    Mean (fun t => exp (w * t * I)) (if w = 0 then 1 else 0) := by
  by_cases hw : w = 0
  · subst hw
    rw [ite_eq_left rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with U hU
    have hU' : (U:ℂ) ≠ 0 := by exact_mod_cast hU.ne'
    simp [hU']
  · rw [ite_eq_right hw]
    have hc : (w * I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hw) I_ne_zero
    have hb : ∀ᶠ U : ℝ in atTop, ‖(∫ t in (0:ℝ)..U, exp (w * t * I)) / U‖ ≤ (2/|w|) * U⁻¹ := by
      filter_upwards [eventually_gt_atTop 0] with U hU
      have e1 : ∫ t in (0:ℝ)..U, exp (w * t * I) =
          (exp (w * I * U) - exp (w * I * (0:ℝ)))/(w*I) := by
        rw [← integral_exp_mul_complex hc]
        exact intervalIntegral.integral_congr fun t _ => by
          rw [show (w * t * I : ℂ) = w * I * t by ring]
      have e2 : ‖(w * I : ℂ)‖ = |w| := by
        rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have e3 : ‖exp (w * I * U) - exp (w * I * (0:ℝ))‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [show (w * I * U : ℂ) = ((w * U : ℝ) : ℂ) * I by push_cast; ring,
          show (w * I * (0:ℝ) : ℂ) = ((0 : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I]
        norm_num
      rw [e1, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hU.le, e2,
        div_eq_mul_inv]
      gcongr
    refine squeeze_zero_norm' hb ?_
    simpa using tendsto_inv_atTop_zero.const_mul (2/|w|)

/-- The average of a sum of waves: only the ones that stand still are left. -/
theorem mean_series {c : ℕ → ℂ} (hc : Summable fun n => ‖c n‖) (w : ℕ → ℝ) :
    Mean (fun t => ∑' n, c n * exp (w n * t * I)) (∑' n, if w n = 0 then c n else 0) := by
  have hnorm : ∀ n (t : ℝ), ‖c n * exp (w n * t * I)‖ = ‖c n‖ := fun n t => by
    rw [norm_mul, show (w n * t * I : ℂ) = ((w n * t : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, mul_one]
  have hswap : ∀ᶠ U : ℝ in atTop, ∑' n, c n * ((∫ t in (0:ℝ)..U, exp (w n * t * I)) / U) =
      (∫ t in (0:ℝ)..U, ∑' n, c n * exp (w n * t * I)) / U := by
    filter_upwards [eventually_gt_atTop 0] with U hU
    have hsum : Summable fun n => ∫ t in Ioc 0 U, ‖c n * exp (w n * t * I)‖ := by
      simp only [hnorm]
      simpa [max_eq_left hU.le] using hc.mul_left U
    have := integral_tsum_of_summable_integral_norm (μ := volume.restrict (Ioc 0 U))
      (F := fun n (t : ℝ) => c n * exp (w n * t * I)) (fun n => by
        have : Continuous fun t : ℝ => c n * exp (w n * t * I) := by fun_prop
        exact (this.integrableOn_Icc (a := 0) (b := U)).mono_set Ioc_subset_Icc_self) hsum
    rw [intervalIntegral.integral_of_le hU.le, ← this, ← tsum_div_const]
    refine tsum_congr fun n => ?_
    rw [intervalIntegral.integral_of_le hU.le, integral_const_mul, mul_div_assoc]
  refine Tendsto.congr' hswap ?_
  refine tendsto_tsum_of_dominated_convergence hc (fun n => ?_) ?_
  · have := Tendsto.const_mul (c n)
      (show Tendsto (fun U : ℝ => (∫ t in (0:ℝ)..U, exp (w n * t * I)) / U) atTop _ from
        mean_wave (w n))
    simpa [mul_ite] using this
  · filter_upwards [eventually_gt_atTop 0] with U hU n
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (mean_wave_le _ hU)

/-- `1/T` tends to zero, as complex numbers. -/
theorem inv_tendsto : Tendsto (fun T : ℝ => ((T:ℂ))⁻¹) atTop (𝓝 0) := by
  have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  simpa [Function.comp_def] using this

/-- A slowly growing factor that changes by something small two units to the right averages to
zero along a wave. This takes care of the gamma factor. -/
theorem mean_shift {B D : ℂ → ℂ} {L : ℝ} (hL : L ≠ 0)
    (hB : ∀ s : ℂ, 2 ≤ s.re → DifferentiableAt ℂ B s)
    (hBD : ∀ s : ℂ, s.re = 2 → B (s + 2) = B s + D s)
    (hD : Continuous fun t : ℝ => D (2 + t * I))
    (hD0 : Tendsto (fun t : ℝ => D (2 + t * I)) atTop (𝓝 0))
    (hgrow : ∀ ε > 0, ∀ᶠ U : ℝ in atTop, ∀ σ : ℝ, 2 ≤ σ → σ ≤ 4 → ‖B (σ + U * I)‖ ≤ ε * U) :
    Mean (fun t => B (2 + t * I) * exp (L * t * I)) 0 := by
  have hexp : ∀ t : ℝ, ‖exp (L * t * I)‖ = 1 := fun t => by
    rw [show (L * t * I : ℂ) = ((L * t : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have hBc : Continuous fun t : ℝ => B (2 + t * I) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact ContinuousAt.comp (g := B) (f := fun t : ℝ => (2 + t * I : ℂ))
      (hB _ (by simp)).continuousAt (by fun_prop)
  have hDm : Mean (fun t => D (2 + t * I) * exp (L * t * I)) 0 := by
    refine mean_of_tendsto (hD.mul (by fun_prop)) ?_
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simpa [norm_mul, hexp] using tendsto_zero_iff_norm_tendsto_zero.mp hD0
  set k : ℂ := exp (4*L) - exp (2*L) with hk
  have hk0 : k ≠ 0 := by
    rw [hk, sub_ne_zero]
    intro h
    have h1 : Real.exp (4*L) = Real.exp (2*L) := by exact_mod_cast h
    have := Real.exp_injective h1
    apply hL; linarith
  set bot : ℂ := ∫ x : ℝ in (2:ℝ)..4, B (x + (0:ℝ) * I) * exp (L * (x + (0:ℝ) * I))
  let top : ℝ → ℂ := fun U => ∫ x : ℝ in (2:ℝ)..4, B (x + U * I) * exp (L * (x + U * I))
  have htop : Tendsto (fun U : ℝ => top U / U) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have := (hgrow (ε / (4 * Real.exp (4*|L|))) (by positivity)).and (eventually_gt_atTop 0)
    obtain ⟨N, hN⟩ := eventually_atTop.mp this
    refine ⟨N, fun U hU => ?_⟩
    obtain ⟨h1, hU0⟩ := hN U hU
    rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hU0.le, div_lt_iff₀ hU0]
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (2:ℝ)) (b := 4)
      (C := ε/(4 * Real.exp (4*|L|)) * U * Real.exp (4*|L|))
      (f := fun x : ℝ => B (x + U * I) * exp (L * (x + U * I))) fun x hx => by
        rw [uIoc_of_le (by norm_num)] at hx
        rw [norm_mul, norm_exp]
        have h3 : (L * (x + U * I) : ℂ).re ≤ 4*|L| := by
          have : (L * (x + U * I) : ℂ).re = L * x := by simp
          rw [this]
          have := le_abs_self (L * x)
          rw [abs_mul, abs_of_pos (by linarith [hx.1] : 0 < x)] at this
          nlinarith [abs_nonneg L, hx.2]
        exact mul_le_mul (h1 x hx.1.le hx.2) (Real.exp_le_exp.mpr h3) (Real.exp_pos _).le
          (by positivity)
    refine h2.trans_lt ?_
    have e1 : ε/(4 * Real.exp (4*|L|)) * U * Real.exp (4*|L|) * |(4:ℝ) - 2| = ε * U / 2 := by
      rw [show |(4:ℝ) - 2| = 2 by norm_num]; field_simp; ring
    rw [e1]; nlinarith
  have hcauchy : ∀ᶠ U : ℝ in atTop,
      (∫ t in (0:ℝ)..U, B (2 + t * I) * exp (L * t * I)) / U =
      (I * k)⁻¹ * (top U / U - bot * (U:ℂ)⁻¹ -
        I * exp (4*L) * ((∫ t in (0:ℝ)..U, D (2 + t * I) * exp (L * t * I)) / U)) := by
    filter_upwards [eventually_gt_atTop 0] with U hU
    have hU' : (U:ℂ) ≠ 0 := by exact_mod_cast hU.ne'
    have h0 := around_zero (a := 2) (b := 4) (c := 0) (d := U) (by norm_num) hU.le
      (F := fun s => B s * exp (L * s)) fun s h1 _ _ _ => (hB s h1).mul (by fun_prop)
    unfold around at h0
    have r1 : ∫ y : ℝ in (0:ℝ)..U, B ((4:ℝ) + y * I) * exp (L * ((4:ℝ) + y * I)) =
        exp (4*L) * (∫ t in (0:ℝ)..U, B (2 + t * I) * exp (L * t * I)) +
        exp (4*L) * (∫ t in (0:ℝ)..U, D (2 + t * I) * exp (L * t * I)) := by
      rw [← mul_add, ← intervalIntegral.integral_add
        (f := fun t : ℝ => B (2 + t * I) * exp (L * t * I))
        (g := fun t : ℝ => D (2 + t * I) * exp (L * t * I))
        ((hBc.mul (by fun_prop : Continuous fun t : ℝ => exp (L * t * I))).intervalIntegrable _ _)
        ((hD.mul (by fun_prop : Continuous fun t : ℝ => exp (L * t * I))).intervalIntegrable _ _),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [show ((4:ℝ) + t * I : ℂ) = (2 + t * I) + 2 by push_cast; ring, hBD _ (by simp),
        show (L * (2 + t * I + 2) : ℂ) = 4 * L + L * t * I by ring, exp_add]
      ring
    have r2 : ∫ y : ℝ in (0:ℝ)..U, B ((2:ℝ) + y * I) * exp (L * ((2:ℝ) + y * I)) =
        exp (2*L) * (∫ t in (0:ℝ)..U, B (2 + t * I) * exp (L * t * I)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [show (L * ((2:ℝ) + t * I) : ℂ) = 2 * L + L * t * I by push_cast; ring, exp_add]
      push_cast; ring
    rw [r1, r2] at h0
    have h0' : bot - top U + I * (exp (4*L) * (∫ t in (0:ℝ)..U, B (2 + t * I) * exp (L * t * I)) +
        exp (4*L) * (∫ t in (0:ℝ)..U, D (2 + t * I) * exp (L * t * I))) -
        I * (exp (2*L) * (∫ t in (0:ℝ)..U, B (2 + t * I) * exp (L * t * I))) = 0 := h0
    have hIk : I * k ≠ 0 := mul_ne_zero I_ne_zero hk0
    rw [eq_inv_mul_iff_mul_eq₀ hIk]
    clear r1 r2 h0
    generalize (∫ t in (0:ℝ)..U, B (2 + t * I) * exp (L * t * I)) = X at h0' ⊢
    generalize (∫ t in (0:ℝ)..U, D (2 + t * I) * exp (L * t * I)) = Y at h0' ⊢
    generalize top U = Q at h0' ⊢
    rw [hk]
    generalize exp (4 * (L:ℂ)) = e4 at h0' ⊢
    generalize exp (2 * (L:ℂ)) = e2 at h0' ⊢
    field_simp
    linear_combination h0'
  unfold Mean
  rw [tendsto_congr' hcauchy]
  have := ((htop.sub (inv_tendsto.const_mul bot)).sub
    (Tendsto.const_mul (I * exp (4*L)) hDm)).const_mul ((I * k)⁻¹)
  simpa using this

end ZetaWaves
