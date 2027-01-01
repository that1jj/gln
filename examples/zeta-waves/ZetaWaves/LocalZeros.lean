/-
SPDX-License-Identifier: Apache-2.0
Contributed by Derek Betances. For credit and sources see README.md in examples/zeta-waves.
-/
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic

/-! # Zeros near a point

What the growth of an entire function says about its zeros near a point: how many there are, and how
large the logarithmic derivative can be (Jensen, Borel–Carathéodory). Nothing about zeta here. -/

open Complex Metric Set

namespace ZetaWaves

/-- A function without zeros in a disc, at most `e^M` times its value in the middle, has a small
logarithmic derivative in the inner half (Borel–Carathéodory). -/
theorem logDeriv_le {g : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hd : DifferentiableOn ℂ g (ball c R)) (h0 : ∀ z ∈ ball c R, g z ≠ 0)
    (hb : ∀ z ∈ ball c R, ‖g z‖ ≤ Real.exp M * ‖g c‖) {z : ℂ} (hz : ‖z - c‖ ≤ R/2) :
    ‖logDeriv g z‖ ≤ 24 * M / R := by
  have hcR : c ∈ ball c R := mem_ball_self hR
  have hd' : DifferentiableOn ℂ (logDeriv g) (ball c R) :=
    (hd.deriv isOpen_ball).div hd h0
  obtain ⟨h, hc, hh⟩ := (hd'.isExactOn_ball).with_val_at c 0
  have hhd : DifferentiableOn ℂ h (ball c R) := fun w hw =>
    (hh w hw).differentiableAt.differentiableWithinAt
  -- g = g(c) exp h
  have key : ∀ w ∈ ball c R, g w = g c * exp (h w) := by
    have hconst : ∀ w ∈ ball c R, g w * exp (-h w) = g c * exp (-h c) := by
      intro w hw
      refine isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
        (f := fun w => g w * exp (-h w)) ?_ ?_ hw hcR
      · exact hd.mul (hhd.neg.cexp)
      · intro u hu
        have h1 : HasDerivAt g (deriv g u) u :=
          (hd.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
        have h2 := h1.mul (hh u hu).neg.cexp
        have : deriv (fun w => g w * exp (-h w)) u = _ := h2.deriv
        rw [this]
        have := h0 u hu
        simp only [logDeriv_apply, Pi.zero_apply, Pi.neg_apply]
        field_simp
        ring
    intro w hw
    have := hconst w hw
    rw [hc, neg_zero, exp_zero, mul_one, exp_neg] at this
    field_simp [exp_ne_zero] at this
    rw [this, mul_comm]
  have hgc : 0 < ‖g c‖ := norm_pos_iff.mpr (h0 c hcR)
  have hre : ∀ w ∈ ball c R, (h w).re ≤ M := by
    intro w hw
    have h1 := hb w hw
    rw [key w hw, norm_mul, norm_exp, mul_comm] at h1
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_right h1 hgc)
  -- move the centre to 0
  let f : ℂ → ℂ := fun w => h (c + w)
  have hmaps : ∀ w ∈ ball (0:ℂ) R, c + w ∈ ball c R := by
    intro w hw; simpa [mem_ball, dist_eq_norm] using hw
  have hf : DifferentiableOn ℂ f (ball 0 R) := by
    refine hhd.comp ((differentiable_id.const_add c).differentiableOn) ?_
    intro w hw; exact hmaps w hw
  have hfb : ∀ w : ℂ, ‖w‖ ≤ 3*R/4 → ‖f w‖ ≤ 6 * M := by
    intro w hw
    have hwR : w ∈ ball (0:ℂ) R := by rw [mem_ball_zero_iff]; linarith
    have := borelCaratheodory_zero hM hf (fun u hu => hre _ (hmaps u hu)) hR hwR
      (by simp [f, hc])
    refine this.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg w]
  have hdz : deriv h z = logDeriv g z := by
    refine (hh z ?_).deriv
    rw [mem_ball, dist_eq_norm]; linarith
  rw [← hdz]
  have hR4 : 0 < R/4 := by linarith
  have hsub : closedBall z (R/4) ⊆ ball c R := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball, dist_eq_norm]
    calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
      _ < R := by linarith
  have := norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (C := 6*M) (f := h) hR4
    ((hhd.mono hsub).diffContOnCl_ball subset_rfl) (by
      intro w hw
      have hw' : ‖w - z‖ = R/4 := by simpa [mem_sphere, dist_eq_norm] using hw
      have : h w = f (w - c) := by simp [f]
      rw [this]
      apply hfb
      calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
        _ ≤ 3*R/4 := by linarith)
  refine this.trans (le_of_eq ?_)
  field_simp
  ring

/-- The order of a zero, as a number. -/
noncomputable def ord (f : ℂ → ℂ) (ρ : ℂ) : ℕ := (analyticOrderAt f ρ).toNat

theorem order_ne_top {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ 0) (a : ℂ) :
    analyticOrderAt f a ≠ ⊤ := by
  intro h
  rw [analyticOrderAt_eq_top] at h
  obtain ⟨z, hz⟩ := hne
  have han : AnalyticOnNhd ℂ f univ := fun x _ => hf.analyticAt x
  exact hz (congrFun (han.eq_of_eventuallyEq (g := 0) (fun _ _ => analyticAt_const) h) z)

/-- Divide one zero out. -/
theorem factor_one {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ 0) (a : ℂ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g a ≠ 0 ∧ ∀ z, f z = (z - a)^(ord f a) * g z := by
  have htop := order_ne_top hf hne a
  have hcast : analyticOrderAt f a = (ord f a : ℕ∞) := (ENat.natCast_toNat htop).symm
  obtain ⟨u, hu, hu0, hfu⟩ := ((hf.analyticAt a).analyticOrderAt_eq_natCast).mp hcast
  let g : ℂ → ℂ := fun z => if z = a then u a else f z / (z - a)^(ord f a)
  have hgu : g =ᶠ[nhds a] u := by
    filter_upwards [hfu] with z hz
    by_cases h : z = a
    · simp [g, h]
    · have : (z - a)^(ord f a) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h)
      simp only [g, h, ite_false]
      rw [hz, smul_eq_mul, mul_div_cancel_left₀ _ this]
  refine ⟨g, ?_, by simpa [g] using hu0, ?_⟩
  · intro z
    by_cases h : z = a
    · subst h; exact (hu.differentiableAt).congr_of_eventuallyEq hgu
    · have hev : g =ᶠ[nhds z] fun w => f w / (w - a)^(ord f a) := by
        filter_upwards [isOpen_ne.mem_nhds h] with w hw
        have hw' : w ≠ a := hw
        simp [g, hw']
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      exact (hf z).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.mpr h))
  · intro z
    by_cases h : z = a
    · subst h
      have := hfu.self_of_nhds
      simpa [g] using this
    · simp only [g, h, ite_false]
      field_simp

/-- Divide finitely many zeros out, each as often as it counts. -/
theorem factor {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ 0) (Z : Finset ℂ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ ρ ∈ Z, g ρ ≠ 0) ∧
      ∀ z, f z = (∏ ρ ∈ Z, (z - ρ)^(ord f ρ)) * g z := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨f, hf, by simp, by simp⟩
  | insert a Z ha ih =>
    obtain ⟨g, hg, hg0, hfg⟩ := ih
    have hgne : ∃ z, g z ≠ 0 := by
      obtain ⟨z, hz⟩ := hne
      exact ⟨z, fun h => hz (by rw [hfg z, h, mul_zero])⟩
    obtain ⟨g1, hg1, hg1a, hgg⟩ := factor_one hg hgne a
    have hord : ord f a = ord g a := by
      have hP : AnalyticAt ℂ (fun z => ∏ ρ ∈ Z, (z - ρ)^(ord f ρ)) a := by
        have : Differentiable ℂ (fun z => ∏ ρ ∈ Z, (z - ρ)^(ord f ρ)) := by fun_prop
        exact this.analyticAt a
      have hP0 : (∏ ρ ∈ Z, (a - ρ)^(ord f ρ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (by
          rintro rfl; exact ha hρ))
      have : f = (fun z => ∏ ρ ∈ Z, (z - ρ)^(ord f ρ)) * g := funext hfg
      have h2 : analyticOrderAt f a = analyticOrderAt g a := by
        conv_lhs => rw [this]
        rw [analyticOrderAt_mul hP (hg.analyticAt a), hP.analyticOrderAt_eq_zero.mpr hP0, zero_add]
      unfold ord; rw [h2]
    refine ⟨g1, hg1, ?_, ?_⟩
    · intro ρ hρ
      rcases Finset.mem_insert.mp hρ with rfl | h
      · exact hg1a
      · intro h0; exact hg0 ρ h (by rw [hgg ρ, h0, mul_zero])
    · intro z
      rw [Finset.prod_insert ha, hord, hfg z, hgg z]
      ring

/-- With the zeros divided out, each contributes `n/(z - ρ)` to the logarithmic derivative. -/
theorem logDeriv_factor {f g : ℂ → ℂ} (hg : Differentiable ℂ g) {Z : Finset ℂ} {n : ℂ → ℕ}
    (hfg : ∀ z, f z = (∏ ρ ∈ Z, (z - ρ)^(n ρ)) * g z) {z : ℂ} (hz : f z ≠ 0) (hZ : z ∉ Z) :
    logDeriv f z = logDeriv g z + ∑ ρ ∈ Z, (n ρ : ℂ) / (z - ρ) := by
  have hne : ∀ ρ ∈ Z, z - ρ ≠ 0 := fun ρ hρ => sub_ne_zero.mpr (by rintro rfl; exact hZ hρ)
  have hg0 : g z ≠ 0 := by intro h; exact hz (by rw [hfg, h, mul_zero])
  have hP0 : (∏ ρ ∈ Z, (z - ρ)^(n ρ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hne ρ hρ)
  have e : f = fun z => (∏ ρ ∈ Z, (z - ρ)^(n ρ)) * g z := funext hfg
  rw [e, logDeriv_fun_mul z hP0 hg0 (by fun_prop) (hg z), add_comm]
  congr 1
  rw [logDeriv_fun_prod (f := fun (ρ : ℂ) (z : ℂ) => (z - ρ)^(n ρ))
    (fun ρ hρ => pow_ne_zero _ (hne ρ hρ)) (fun ρ _ => by fun_prop)]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [logDeriv_fun_pow (by fun_prop)]
  simp [logDeriv_apply, div_eq_mul_inv]

/-- **The local step.** If `f` is at most `e^M` times its middle value on a disc of radius `3r`,
then there are at most `M / log 2` zeros within `r`, and near the middle the logarithmic
derivative is the sum over them, up to `24 M / r`. -/
theorem local_step {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (hM : 0 < M) (hc : f c ≠ 0)
    (hb : ∀ z, ‖z - c‖ ≤ 3*r → ‖f z‖ ≤ Real.exp M * ‖f c‖) {Z : Finset ℂ}
    (hZ : ∀ ρ, ρ ∈ Z ↔ ‖ρ - c‖ ≤ r ∧ f ρ = 0) :
    (∑ ρ ∈ Z, (ord f ρ : ℝ)) * Real.log 2 ≤ M ∧
    ∀ z, ‖z - c‖ ≤ r/2 → f z ≠ 0 →
      ‖logDeriv f z - ∑ ρ ∈ Z, (ord f ρ : ℂ) / (z - ρ)‖ ≤ 24 * M / r := by
  obtain ⟨g, hg, hg0, hfg⟩ := factor hf ⟨c, hc⟩ Z
  set N := ∑ ρ ∈ Z, ord f ρ with hN
  have hgc : g c ≠ 0 := by intro h; exact hc (by rw [hfg, h, mul_zero])
  have hgcp : 0 < ‖g c‖ := norm_pos_iff.mpr hgc
  -- the product at the centre and on the circle
  have hPc : ‖∏ ρ ∈ Z, (c - ρ)^(ord f ρ)‖ ≤ r^N := by
    rw [norm_prod, hN, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ρ hρ => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (by rw [norm_sub_rev]; exact ((hZ ρ).mp hρ).1) _
  have hPs : ∀ z, ‖z - c‖ = 3*r → (2*r)^N ≤ ‖∏ ρ ∈ Z, (z - ρ)^(ord f ρ)‖ := by
    intro z hz
    rw [norm_prod, hN, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun ρ hρ => ?_
    rw [norm_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 := ((hZ ρ).mp hρ).1
    have h2 : ‖z - c‖ ≤ ‖z - ρ‖ + ‖ρ - c‖ := by
      calc ‖z - c‖ = ‖(z - ρ) + (ρ - c)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  have hsph : ∀ z, ‖z - c‖ = 3*r → ‖g z‖ * 2^N ≤ Real.exp M * ‖g c‖ := by
    intro z hz
    have h1 := hb z hz.le
    rw [hfg z, hfg c, norm_mul, norm_mul] at h1
    have h2 : (2*r)^N * ‖g z‖ ≤ Real.exp M * (r^N * ‖g c‖) :=
      (mul_le_mul_of_nonneg_right (hPs z hz) (norm_nonneg _)).trans (h1.trans (by gcongr))
    have hrN : 0 < r^N := by positivity
    rw [mul_pow] at h2
    have : r^N * (‖g z‖ * 2^N) ≤ r^N * (Real.exp M * ‖g c‖) := by nlinarith
    exact le_of_mul_le_mul_left this hrN
  have h2N : (0:ℝ) < 2^N := by positivity
  have hmax : ∀ z, ‖z - c‖ ≤ 3*r → ‖g z‖ ≤ Real.exp M * ‖g c‖ / 2^N := by
    intro z hz
    refine norm_le_of_forall_mem_frontier_norm_le (U := ball c (3*r)) isBounded_ball
      hg.diffContOnCl (fun w hw => ?_) ?_
    · rw [frontier_ball c (by positivity), mem_sphere, dist_eq_norm] at hw
      rw [le_div_iff₀ h2N]; exact hsph w hw
    · rw [closure_ball c (by positivity), mem_closedBall, dist_eq_norm]; exact hz
  constructor
  · have h1 := hmax c (by rw [sub_self, norm_zero]; positivity)
    rw [le_div_iff₀ h2N, mul_comm] at h1
    have h2 : (2:ℝ)^N ≤ Real.exp M := le_of_mul_le_mul_right h1 hgcp
    have h3 := Real.log_le_log h2N h2
    rw [Real.log_exp, Real.log_pow] at h3
    simpa [hN] using h3
  · intro z hz hfz
    have hzZ : z ∉ Z := fun h => hfz ((hZ z).mp h).2
    rw [logDeriv_factor hg hfg hfz hzZ, add_sub_cancel_right]
    refine logDeriv_le hr hM hg.differentiableOn ?_ ?_ hz
    · intro w hw h0
      have hw' : ‖w - c‖ ≤ r := by rw [mem_ball, dist_eq_norm] at hw; exact hw.le
      exact hg0 w ((hZ w).mpr ⟨hw', by rw [hfg, h0, mul_zero]⟩) h0
    · intro w hw
      have hw' : ‖w - c‖ ≤ 3*r := by rw [mem_ball, dist_eq_norm] at hw; linarith
      refine (hmax w hw').trans (div_le_self (by positivity) ?_)
      exact one_le_pow₀ (by norm_num)

end ZetaWaves
