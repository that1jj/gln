/-
SPDX-License-Identifier: Apache-2.0
Contributed by Derek Betances. For credit and sources see README.md in examples/zeta-waves.
-/
import ZetaWaves.Defs
import ZetaWaves.SafeHeight

/-! # Landau's formula, averaged

A sum over the zeros up to height `T`, with a weight that falls to zero at the top, divided by `T`.
Its limit sees only the prime power at `e^L`. No hypothesis is used: not Riemann's, and not Landau's
theorem. -/

open Complex Set Filter Topology
open scoped ComplexConjugate

namespace ZetaWaves

theorem mem_zeros_iff_E {T : ℝ} {ρ : ℂ} : ρ ∈ zeros T ↔ E ρ = 0 ∧ 0 < ρ.im ∧ ρ.im < T := by
  rw [mem_zeros]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨(E_zero_iff h2 h3).mpr h1, h4, h5⟩
  · rintro ⟨h1, h4, h5⟩
    obtain ⟨h2, h3⟩ := E_strip h1
    exact ⟨(E_zero_iff h2 h3).mp h1, h2, h3, h4, h5⟩

/-- Every zero in the strip counts at least once. -/
theorem one_le_mult {T : ℝ} {ρ : ℂ} (h : ρ ∈ zeros T) : 1 ≤ mult ρ := by
  obtain ⟨-, h1, h2, -, -⟩ := mem_zeros.mp h
  have := one_le_ord (mem_zeros_iff_E.mp h).1
  rwa [ord_E h1 h2] at this

/-- A height below all zeros. -/
theorem exists_floor : ∃ y : ℝ, 0 < y ∧ y < 1 ∧ ∀ ρ : ℂ, E ρ = 0 → 0 < ρ.im → y < ρ.im := by
  set S : Finset ℝ := insert 1 ((zeros 2).image im) with hS
  have hne : S.Nonempty := ⟨1, by simp [hS]⟩
  have hpos : ∀ s ∈ S, 0 < s := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | h
    · norm_num
    · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp h
      exact (mem_zeros_iff_E.mp hρ).2.1
  have hm := hpos _ (S.min'_mem hne)
  have hm1 : S.min' hne ≤ 1 := S.min'_le _ (by simp [hS])
  refine ⟨S.min' hne / 2, by positivity, by linarith, fun ρ h0 h1 => ?_⟩
  by_cases h2 : ρ.im < 2
  · have : S.min' hne ≤ ρ.im := S.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (mem_zeros_iff_E.mpr ⟨h0, h1, h2⟩)))
    linarith
  · linarith [not_lt.mp h2]

theorem logDeriv_one_sub (s : ℂ) : logDeriv E (1 - s) = -logDeriv E s := by
  have h : (fun x => E (1 - x)) = E := funext E_one_sub
  have h1 : deriv E s = -deriv E (1 - s) := by
    conv_lhs => rw [← h]
    exact deriv_comp_const_sub (f := E) (a := 1) (x := s)
  rw [logDeriv_apply, logDeriv_apply, h1, E_one_sub]
  ring

theorem logDeriv_conj' (s : ℂ) : logDeriv E (conj s) = conj (logDeriv E s) := by
  have h : (conj ∘ E ∘ conj) = E := by
    ext s; simp only [Function.comp]; rw [E_conj, conj_conj]
  have h1 := (E_diff s).hasDerivAt.conj_conj
  have h2 : deriv E (conj s) = conj (deriv E s) := by
    have := h1.deriv
    rwa [h] at this
  rw [logDeriv_apply, logDeriv_apply, h2, E_conj, map_div₀]

/-- What is summed over the zeros: `e^(Ls)` times the weight. On the critical line, at height `γ`,
it is `e^(L/2) (1 - γ/T) e^(iγ(L + c/T))`. -/
noncomputable def term (L c T : ℝ) (s : ℂ) : ℂ := exp (L * s) * weight c ((s - 1/2) / T)

theorem term_diff (L c T : ℝ) : Differentiable ℂ (term L c T) := by
  have := (weight_diff c).differentiable one_ne_zero
  unfold term; fun_prop

/-- Near height `T` the terms are small. -/
theorem term_le {L c T : ℝ} (hL : 0 < L) (hT : 1 ≤ T) {s : ℂ} (h1 : -1 ≤ s.re) (h2 : s.re ≤ 2)
    (h3 : T ≤ s.im) (h4 : s.im ≤ T + 1) : ‖term L c T s‖ ≤ 3 * Real.exp (2*L + 2*|c|) / T := by
  have hT0 : 0 < T := by linarith
  have hT' : (T:ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
  have a2 : |s.re - 1/2| ≤ 3/2 := by rw [abs_le]; constructor <;> linarith
  have e1 : ‖1 + I * ((s - 1/2) / T)‖ ≤ 3 / T := by
    have : 1 + I * ((s - 1/2) / T) = (((T - s.im : ℝ) : ℂ) + ((s.re - 1/2 : ℝ) : ℂ) * I) / T := by
      conv_lhs => rw [← re_add_im s]
      field_simp
      push_cast
      linear_combination (2 * s.im : ℂ) * I_sq
    rw [this, norm_div, Complex.norm_real, Real.norm_of_nonneg hT0.le]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have a1 : |T - s.im| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    linarith
  have e2 : ‖exp (L * s)‖ ≤ Real.exp (2*L) := by
    rw [norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have : (L * s : ℂ).re = L * s.re := by simp
    nlinarith
  have e3 : ‖exp (c * ((s - 1/2) / T))‖ ≤ Real.exp (2*|c|) := by
    rw [norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have : (c * ((s - 1/2) / T) : ℂ).re = c * (s.re - 1/2) / T := by
      rw [← mul_div_assoc, div_ofReal_re]; simp
    rw [this, div_le_iff₀ hT0]
    calc c * (s.re - 1/2) ≤ |c| * |s.re - 1/2| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |c| * (3/2) := by gcongr
      _ ≤ 2 * |c| * T := by nlinarith [abs_nonneg c]
  rw [term, weight, norm_mul, norm_mul, Real.exp_add]
  calc _ ≤ Real.exp (2*L) * (3 / T * Real.exp (2*|c|)) := by gcongr
    _ = _ := by ring

/-- **Landau's formula, averaged.** -/
theorem averaged {L : ℝ} (hL : 0 < L) (c : ℝ) :
    Tendsto (fun T : ℝ => (∑ ρ ∈ zeros T, (mult ρ : ℂ) * term L c T ρ) / T) atTop
      (𝓝 (exp (2*L) * left L * (∫ u in (0:ℝ)..1, weight c (u * I)) / (2 * Real.pi))) := by
  obtain ⟨K, hK, hsafe⟩ := safe_height
  obtain ⟨y, hy0, hy1, hy⟩ := exists_floor
  choose! τ hτ1 hτ2 hτ3 hτ4 hτ5 using hsafe
  have hτ : ∀ᶠ T in atTop, T ≤ τ T ∧ τ T ≤ T + 1 := by
    filter_upwards [eventually_ge_atTop 2] with T hT using ⟨hτ1 T hT, hτ2 T hT⟩
  have hwc := (weight_diff c).continuous
  set C := 3 * Real.exp (2*L + 2*|c|)
  have hC : 0 < C := by positivity
  -- the right side and, by symmetry, the left side
  let a : ℝ → ℂ := fun t => logDeriv E (2 + t * I) * exp (L * t * I)
  let b : ℝ → ℂ := fun t => conj (logDeriv E (2 + t * I) * exp ((-L : ℝ) * t * I))
  have hac : Continuous a := E_logDeriv_cont.fun_mul (by fun_prop)
  have hbc : Continuous b := Complex.continuous_conj.comp (E_logDeriv_cont.fun_mul (by fun_prop))
  have hmb : Mean b 0 := by
    have := (mean_E (L := -L) (by linarith)).conj
    rwa [left_neg (by linarith), map_zero] at this
  have hR := (mean_E hL.ne').weighted hac hτ c (3/2) hy0.le
  have hLf := hmb.weighted hbc hτ c (-(3/2)) hy0.le
  rw [zero_mul] at hLf
  -- the bottom
  have hybot : ∀ σ : ℝ, E (σ + y * I) ≠ 0 := fun σ h => by
    have := hy _ h (by simpa using hy0)
    simp at this
  have hbot : Tendsto (fun T : ℝ => (∫ σ : ℝ in (-1:ℝ)..2,
      logDeriv E (σ + y * I) * term L c T (σ + y * I)) / T) atTop (𝓝 0) := by
    have hc := E_logDeriv_cont_of_ne hybot
    have k : Continuous fun δ : ℝ => ∫ σ : ℝ in (-1:ℝ)..2, logDeriv E (σ + y * I) *
        (exp (L * (σ + y * I)) * weight c ((σ + y * I - 1/2) * δ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((hc.comp continuous_snd).fun_mul (by fun_prop)) _ _
    have := ((k.tendsto 0).comp tendsto_inv_atTop_zero).mul inv_tendsto
    rw [mul_zero] at this
    refine this.congr fun T => ?_
    simp only [Function.comp, term, div_eq_mul_inv, ofReal_inv]
  -- the top
  have htop : Tendsto (fun T : ℝ => (∫ σ : ℝ in (-1:ℝ)..2,
      logDeriv E (σ + τ T * I) * term L c T (σ + τ T * I)) / T) atTop (𝓝 0) := by
    have hs : Tendsto (fun T : ℝ => C * K * (√T)⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (C * K)
    refine squeeze_zero_norm' ?_ hs
    filter_upwards [eventually_ge_atTop 2] with T hT
    have hT0 : 0 < T := by linarith
    have hc := E_logDeriv_cont_of_ne (hτ3 T hT)
    have htc : Continuous fun σ : ℝ => term L c T (σ + τ T * I) :=
      (term_diff L c T).continuous.comp (by fun_prop)
    have hw : ∀ σ ∈ Icc (-1:ℝ) 2, ‖logDeriv E (σ + τ T * I) * term L c T (σ + τ T * I)‖ ≤
        ‖logDeriv E (σ + τ T * I)‖ * (C / T) := fun σ hσ => by
      rw [norm_mul]
      gcongr
      exact term_le hL (by linarith) (by simpa using hσ.1) (by simpa using hσ.2)
        (by simpa using hτ1 T hT) (by simpa using hτ2 T hT)
    have h1 : ‖∫ σ : ℝ in (-1:ℝ)..2, logDeriv E (σ + τ T * I) * term L c T (σ + τ T * I)‖ ≤
        K * (T * √T) * (C / T) := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans
        ((intervalIntegral.integral_mono_on (by norm_num)
          ((hc.fun_mul htc).norm.intervalIntegrable _ _)
          ((hc.norm.fun_mul continuous_const).intervalIntegrable _ _) hw).trans ?_)
      rw [intervalIntegral.integral_mul_const]
      gcongr
      exact hτ4 T hT
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hT0.le, div_le_iff₀ hT0]
    refine h1.trans (le_of_eq ?_)
    have hsT : √T ≠ 0 := by positivity
    have : √T * √T = T := Real.mul_self_sqrt hT0.le
    field_simp
    nlinarith
  -- all four sides together
  have hbox : ∀ᶠ T : ℝ in atTop, (∑ ρ ∈ zeros (τ T), (ord E ρ : ℂ) * term L c T ρ) / T =
      (2 * Real.pi * I)⁻¹ * (
        (∫ σ : ℝ in (-1:ℝ)..2, logDeriv E (σ + y * I) * term L c T (σ + y * I)) / T
        - (∫ σ : ℝ in (-1:ℝ)..2, logDeriv E (σ + τ T * I) * term L c T (σ + τ T * I)) / T
        + I * exp (2*L) * ((∫ t in y..τ T, a t * weight c (((3/2 : ℝ) + t * I) / T)) / T)
        + I * exp (-L) * ((∫ t in y..τ T, b t * weight c (((-(3/2) : ℝ) + t * I) / T)) / T)) := by
    filter_upwards [eventually_ge_atTop 2] with T hT
    have hT' : (T:ℂ) ≠ 0 := by exact_mod_cast (by linarith : T ≠ 0)
    have hyτ : y ≤ τ T := by linarith [hτ1 T hT]
    have hne : ∀ ρ, E ρ = 0 → ρ.im ≠ τ T := fun ρ h0 h1 =>
      hτ3 T hT ρ.re (by rwa [← h1, re_add_im])
    have h := around_logDeriv (a := -1) (b := 2) (c := y) (d := τ T) E_diff (term_diff L c T)
      ⟨0, by simp [E_zero]⟩ (by norm_num) hyτ (Z := zeros (τ T)) (fun ρ => by
        rw [mem_zeros_iff_E]
        constructor
        · rintro ⟨h0, h1, h2⟩
          obtain ⟨h3, h4⟩ := E_strip h0
          exact ⟨⟨by linarith, by linarith, (hy ρ h0 h1).le, h2.le⟩, h0⟩
        · rintro ⟨⟨-, -, h1, h2⟩, h0⟩
          exact ⟨h0, by linarith, lt_of_le_of_ne h2 (hne ρ h0)⟩) (fun ρ hρ => by
        obtain ⟨h0, h1, h2⟩ := mem_zeros_iff_E.mp hρ
        obtain ⟨h3, h4⟩ := E_strip h0
        exact ⟨by linarith, by linarith, hy ρ h0 h1, h2⟩)
    unfold around at h
    have r1 : ∫ t : ℝ in y..τ T, logDeriv E ((2:ℝ) + t * I) * term L c T ((2:ℝ) + t * I) =
        exp (2*L) * ∫ t in y..τ T, a t * weight c (((3/2 : ℝ) + t * I) / T) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [a, term]
      rw [show (L * ((2:ℝ) + t * I) : ℂ) = 2 * L + L * t * I by push_cast; ring, exp_add,
        show (((2:ℝ):ℂ) + t * I - 1/2) = (3/2 : ℝ) + t * I by push_cast; ring]
      push_cast
      ring
    have r2 : ∫ t : ℝ in y..τ T, logDeriv E ((-1:ℝ) + t * I) * term L c T ((-1:ℝ) + t * I) =
        -(exp (-L) * ∫ t in y..τ T, b t * weight c (((-(3/2) : ℝ) + t * I) / T)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [b, term]
      have e1 : (((-1:ℝ):ℂ) + t * I) = 1 - conj (2 + t * I) := by
        rw [map_add, map_mul, conj_ofReal, conj_I, map_ofNat]; push_cast; ring
      have e2 : logDeriv E (((-1:ℝ):ℂ) + t * I) = -conj (logDeriv E (2 + t * I)) := by
        rw [e1, logDeriv_one_sub, logDeriv_conj']
      have e3 : conj (exp ((-L : ℝ) * t * I)) = exp (L * t * I) := by
        rw [← exp_conj]; congr 1; simp
      rw [e2, map_mul, e3, show (L * (((-1:ℝ):ℂ) + t * I) : ℂ) = -L + L * t * I by push_cast; ring,
        exp_add, show (((-1:ℝ):ℂ) + t * I - 1/2) = (-(3/2) : ℝ) + t * I by push_cast; ring]
      ring
    rw [r1, r2] at h
    have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    rw [eq_inv_mul_iff_mul_eq₀ h2pi, ← mul_div_assoc, ← h]
    field_simp
    ring
  have hall : Tendsto (fun T : ℝ => (∑ ρ ∈ zeros (τ T), (ord E ρ : ℂ) * term L c T ρ) / T) atTop
      (𝓝 (exp (2*L) * left L * (∫ u in (0:ℝ)..1, weight c (u * I)) / (2 * Real.pi))) := by
    rw [tendsto_congr' hbox]
    generalize (∫ u in (0:ℝ)..1, weight c (u * I)) = J at hR ⊢
    convert (((hbot.sub htop).add (hR.const_mul (I * exp (2*L)))).add
      (hLf.const_mul (I * exp (-L)))).const_mul (2 * Real.pi * I : ℂ)⁻¹ using 2
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring
  -- the few zeros between `T` and `τ T`
  have hrest : Tendsto (fun T : ℝ =>
      (∑ ρ ∈ zeros (τ T) \ zeros T, (ord E ρ : ℂ) * term L c T ρ) / T) atTop (𝓝 0) := by
    have hs : Tendsto (fun T : ℝ => C * K * T⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (C * K)
    refine squeeze_zero_norm' ?_ hs
    filter_upwards [eventually_ge_atTop 2] with T hT
    have hT0 : 0 < T := by linarith
    have hin : ∀ ρ ∈ zeros (τ T) \ zeros T, E ρ = 0 ∧ T ≤ ρ.im ∧ ρ.im ≤ T + 1 := fun ρ hρ => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hρ
      obtain ⟨h3, h4, h5⟩ := mem_zeros_iff_E.mp h1
      refine ⟨h3, ?_, by linarith [hτ2 T hT]⟩
      by_contra h6
      exact h2 (mem_zeros_iff_E.mpr ⟨h3, h4, not_le.mp h6⟩)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hT0.le, div_le_iff₀ hT0]
    calc _ ≤ ∑ ρ ∈ zeros (τ T) \ zeros T, (ord E ρ : ℝ) * (C / T) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
          obtain ⟨h0, h1, h2⟩ := hin ρ hρ
          obtain ⟨h3, h4⟩ := E_strip h0
          rw [norm_mul, Complex.norm_natCast]
          gcongr
          exact term_le hL (by linarith) (by linarith) (by linarith) h1 h2
      _ = (∑ ρ ∈ zeros (τ T) \ zeros T, (ord E ρ : ℝ)) * (C / T) := by rw [Finset.sum_mul]
      _ ≤ K * T * (C / T) := by gcongr; exact hτ5 T hT _ hin
      _ = _ := by field_simp
  have hfin := hall.sub hrest
  rw [sub_zero] at hfin
  refine hfin.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with T hT
  rw [← sub_div]
  congr 1
  have hsub : zeros T ⊆ zeros (τ T) := fun ρ hρ => by
    obtain ⟨h1, h2, h3⟩ := mem_zeros_iff_E.mp hρ
    exact mem_zeros_iff_E.mpr ⟨h1, h2, by linarith [hτ1 T hT]⟩
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  obtain ⟨-, h2, h3, -⟩ := mem_zeros.mp hρ
  rw [ord_E h2 h3]
  rfl

end ZetaWaves
