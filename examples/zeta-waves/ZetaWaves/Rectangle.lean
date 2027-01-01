/-
SPDX-License-Identifier: Apache-2.0
Contributed by Derek Betances. For credit and sources see README.md in examples/zeta-waves.
-/
import ZetaWaves.LocalZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # Zeros inside a rectangle

The integral of `f'/f · W` around a rectangle adds up `W` over the zeros of `f` inside, with
multiplicity. Nothing about zeta here. -/

open Complex Set MeasureTheory
open scoped Interval

namespace ZetaWaves

/-- The integral once around the rectangle `[a, b] × [c, d]`, against the clock. -/
noncomputable def around (F : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, F (x + c * I)) - (∫ x : ℝ in a..b, F (x + d * I)) +
    I * (∫ y : ℝ in c..d, F (b + y * I)) - I * (∫ y : ℝ in c..d, F (a + y * I))

/-- The boundary of the rectangle. -/
def edges (a b c d : ℝ) : Set ℂ :=
  {s | (a ≤ s.re ∧ s.re ≤ b ∧ c ≤ s.im ∧ s.im ≤ d) ∧
    (s.re = a ∨ s.re = b ∨ s.im = c ∨ s.im = d)}

section
variable {a b c d : ℝ}

theorem mem_low (hcd : c ≤ d) {x : ℝ} (hx : x ∈ Icc a b) : (x + c * I : ℂ) ∈ edges a b c d := by
  simp [edges, hx.1, hx.2, hcd]
theorem mem_high (hcd : c ≤ d) {x : ℝ} (hx : x ∈ Icc a b) : (x + d * I : ℂ) ∈ edges a b c d := by
  simp [edges, hx.1, hx.2, hcd]
theorem mem_right (hab : a ≤ b) {y : ℝ} (hy : y ∈ Icc c d) : (b + y * I : ℂ) ∈ edges a b c d := by
  simp [edges, hy.1, hy.2, hab]
theorem mem_left (hab : a ≤ b) {y : ℝ} (hy : y ∈ Icc c d) : (a + y * I : ℂ) ∈ edges a b c d := by
  simp [edges, hy.1, hy.2, hab]

theorem around_congr (hab : a ≤ b) (hcd : c ≤ d) {F G : ℂ → ℂ} (h : EqOn F G (edges a b c d)) :
    around F a b c d = around G a b c d := by
  have e1 := uIcc_of_le hab
  have e2 := uIcc_of_le hcd
  unfold around
  rw [intervalIntegral.integral_congr fun x hx => h (mem_low hcd (e1 ▸ hx)),
    intervalIntegral.integral_congr fun x hx => h (mem_high hcd (e1 ▸ hx)),
    intervalIntegral.integral_congr fun x hx => h (mem_right hab (e2 ▸ hx)),
    intervalIntegral.integral_congr fun x hx => h (mem_left hab (e2 ▸ hx))]

theorem int_low (hab : a ≤ b) (hcd : c ≤ d) {F : ℂ → ℂ} (h : ContinuousOn F (edges a b c d)) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume a b := by
  refine ContinuousOn.intervalIntegrable (h.comp (by fun_prop) fun x hx => ?_)
  exact mem_low hcd (by rwa [uIcc_of_le hab] at hx)
theorem int_high (hab : a ≤ b) (hcd : c ≤ d) {F : ℂ → ℂ} (h : ContinuousOn F (edges a b c d)) :
    IntervalIntegrable (fun x : ℝ => F (x + d * I)) volume a b := by
  refine ContinuousOn.intervalIntegrable (h.comp (by fun_prop) fun x hx => ?_)
  exact mem_high hcd (by rwa [uIcc_of_le hab] at hx)
theorem int_right (hab : a ≤ b) (hcd : c ≤ d) {F : ℂ → ℂ} (h : ContinuousOn F (edges a b c d)) :
    IntervalIntegrable (fun y : ℝ => F (b + y * I)) volume c d := by
  refine ContinuousOn.intervalIntegrable (h.comp (by fun_prop) fun x hx => ?_)
  exact mem_right hab (by rwa [uIcc_of_le hcd] at hx)
theorem int_left (hab : a ≤ b) (hcd : c ≤ d) {F : ℂ → ℂ} (h : ContinuousOn F (edges a b c d)) :
    IntervalIntegrable (fun y : ℝ => F (a + y * I)) volume c d := by
  refine ContinuousOn.intervalIntegrable (h.comp (by fun_prop) fun x hx => ?_)
  exact mem_left hab (by rwa [uIcc_of_le hcd] at hx)

theorem around_add (hab : a ≤ b) (hcd : c ≤ d) {F G : ℂ → ℂ} (hF : ContinuousOn F (edges a b c d))
    (hG : ContinuousOn G (edges a b c d)) :
    around (fun s => F s + G s) a b c d = around F a b c d + around G a b c d := by
  unfold around
  rw [intervalIntegral.integral_add (int_low hab hcd hF) (int_low hab hcd hG),
    intervalIntegral.integral_add (int_high hab hcd hF) (int_high hab hcd hG),
    intervalIntegral.integral_add (int_right hab hcd hF) (int_right hab hcd hG),
    intervalIntegral.integral_add (int_left hab hcd hF) (int_left hab hcd hG)]
  ring

theorem around_mul (k : ℂ) (F : ℂ → ℂ) :
    around (fun s => k * F s) a b c d = k * around F a b c d := by
  unfold around
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem around_sum (hab : a ≤ b) (hcd : c ≤ d) {Z : Finset ℂ} {F : ℂ → ℂ → ℂ}
    (hF : ∀ ρ ∈ Z, ContinuousOn (F ρ) (edges a b c d)) :
    around (fun s => ∑ ρ ∈ Z, F ρ s) a b c d = ∑ ρ ∈ Z, around (F ρ) a b c d := by
  induction Z using Finset.induction_on with
  | empty => simp [around]
  | insert x Z hx ih =>
    simp only [Finset.sum_insert hx]
    rw [around_add hab hcd (hF x (Finset.mem_insert_self _ _))
      (continuousOn_finsetSum _ fun ρ hρ => hF ρ (Finset.mem_insert_of_mem hρ)),
      ih fun ρ hρ => hF ρ (Finset.mem_insert_of_mem hρ)]

/-- Cauchy: a function without poles integrates to `0` around the rectangle. -/
theorem around_zero (hab : a ≤ b) (hcd : c ≤ d) {F : ℂ → ℂ}
    (h : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → c ≤ s.im → s.im ≤ d → DifferentiableAt ℂ F s) :
    around F a b c d = 0 := by
  have := integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a, c⟩ ⟨b, d⟩ (by
    intro s hs
    rw [uIcc_of_le hab, uIcc_of_le hcd, mem_reProdIm] at hs
    exact (h s hs.1.1 hs.1.2 hs.2.1 hs.2.2).differentiableWithinAt)
  simpa [around, smul_eq_mul] using this

/-! ### Once around a point -/

/-- The integral of `1/z` along a segment that stays on one side of a line through `0`. -/
theorem seg {k p v : ℂ} {s t : ℝ} (h : ∀ u ∈ [[s, t]], 0 < (k * (p + u * v)).re) :
    ∫ u : ℝ in s..t, v / (p + u * v) = log (k * (p + t * v)) - log (k * (p + s * v)) := by
  have hne : ∀ u ∈ [[s, t]], k * (p + u * v) ≠ 0 := fun u hu h0 => by
    have := h u hu; rw [h0] at this; simp at this
  have hd : ∀ u ∈ [[s, t]],
      HasDerivAt (fun u : ℝ => log (k * (p + u * v))) (v / (p + u * v)) u := by
    intro u hu
    have h1 : HasDerivAt (fun u : ℝ => k * (p + u * v)) (k * v) u := by
      have := (((hasDerivAt_id u).ofReal_comp.mul_const v).const_add p).const_mul k
      simpa using this
    have h2 := h1.clog_real (.inl (h u hu))
    rwa [mul_div_mul_left _ _ (left_ne_zero_of_mul (hne u hu))] at h2
  have hi : IntervalIntegrable (fun u : ℝ => v / (p + u * v)) volume s t := by
    have hc : Continuous fun u : ℝ => p + (u : ℂ) * v :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    exact (continuousOn_const.div hc.continuousOn
      fun u hu => right_ne_zero_of_mul (hne u hu)).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi

theorem log_I_mul' {z : ℂ} (hz : 0 < z.re) : log (I * z) = log z + Real.pi / 2 * I := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  rw [log_mul I_ne_zero hz0, log_I]
  · ring
  · have := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
    rw [arg_I]
    constructor <;> linarith [this.1, this.2]

/-- Once around a point gives `2πi`. -/
theorem around_inv {ρ : ℂ} (ha : a < ρ.re) (hb : ρ.re < b) (hc : c < ρ.im) (hd : ρ.im < d) :
    around (fun s => (s - ρ)⁻¹) a b c d = 2 * Real.pi * I := by
  have low : ∫ x : ℝ in a..b, ((x + c * I : ℂ) - ρ)⁻¹ =
      log (I * ((c * I - ρ) + b * 1)) - log (I * ((c * I - ρ) + a * 1)) := by
    rw [← seg (v := 1) (k := I) (p := c * I - ρ)]
    · refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [one_div]; congr 1; ring
    · intro x _; simp; linarith
  have high : ∫ x : ℝ in a..b, ((x + d * I : ℂ) - ρ)⁻¹ =
      log (-I * ((d * I - ρ) + b * 1)) - log (-I * ((d * I - ρ) + a * 1)) := by
    rw [← seg (v := 1) (k := -I) (p := d * I - ρ)]
    · refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [one_div]; congr 1; ring
    · intro x _; simp; linarith
  have right : I * ∫ y : ℝ in c..d, ((b + y * I : ℂ) - ρ)⁻¹ =
      log (1 * ((b - ρ) + d * I)) - log (1 * ((b - ρ) + c * I)) := by
    rw [← seg (v := I) (k := 1) (p := b - ρ), ← intervalIntegral.integral_const_mul]
    · refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [div_eq_mul_inv]; congr 2; ring
    · intro x _; simp; linarith
  have left : I * ∫ y : ℝ in c..d, ((a + y * I : ℂ) - ρ)⁻¹ =
      log (-1 * ((a - ρ) + d * I)) - log (-1 * ((a - ρ) + c * I)) := by
    rw [← seg (v := I) (k := -1) (p := a - ρ), ← intervalIntegral.integral_const_mul]
    · refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [div_eq_mul_inv]; congr 2; ring
    · intro x _; simp; linarith
  unfold around
  rw [low, high, right, left]
  -- the four corners
  have c1 : log (I * ((c * I - ρ) + b * 1)) = log (1 * ((b - ρ) + c * I)) + Real.pi / 2 * I := by
    rw [← log_I_mul' (by simp; linarith)]; congr 1; ring
  have c2 : log (1 * ((b - ρ) + d * I)) =
      log (-I * ((d * I - ρ) + b * 1)) + Real.pi / 2 * I := by
    rw [← log_I_mul' (by simp; linarith)]; congr 1
    linear_combination ((b - ρ + d * I) : ℂ) * I_sq
  have c3 : log (-I * ((d * I - ρ) + a * 1)) =
      log (-1 * ((a - ρ) + d * I)) + Real.pi / 2 * I := by
    rw [← log_I_mul' (by simp; linarith)]; congr 1; ring
  have c4 : log (-1 * ((a - ρ) + c * I)) =
      log (I * ((c * I - ρ) + a * 1)) + Real.pi / 2 * I := by
    rw [← log_I_mul' (by simp; linarith)]; congr 1
    linear_combination (-(a - ρ + c * I) : ℂ) * I_sq
  rw [c1, c2, c3, c4]
  ring

/-- **Zeros inside a rectangle.** -/
theorem around_logDeriv {f W : ℂ → ℂ} (hf : Differentiable ℂ f) (hW : Differentiable ℂ W)
    (hne : ∃ z, f z ≠ 0) (hab : a ≤ b) (hcd : c ≤ d) {Z : Finset ℂ}
    (hZ : ∀ ρ, ρ ∈ Z ↔ (a ≤ ρ.re ∧ ρ.re ≤ b ∧ c ≤ ρ.im ∧ ρ.im ≤ d) ∧ f ρ = 0)
    (hin : ∀ ρ ∈ Z, a < ρ.re ∧ ρ.re < b ∧ c < ρ.im ∧ ρ.im < d) :
    around (fun s => logDeriv f s * W s) a b c d =
      2 * Real.pi * I * ∑ ρ ∈ Z, (ord f ρ : ℂ) * W ρ := by
  obtain ⟨g, hg, hg0, hfg⟩ := factor hf hne Z
  have hedge : ∀ s ∈ edges a b c d, s ∉ Z := by
    intro s hs h
    obtain ⟨h1, h2, h3, h4⟩ := hin s h
    rcases hs.2 with h | h | h | h <;> linarith
  have hfs : ∀ s ∈ edges a b c d, f s ≠ 0 := fun s hs h0 => hedge s hs ((hZ s).mpr ⟨hs.1, h0⟩)
  have hgs : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → c ≤ s.im → s.im ≤ d → g s ≠ 0 := by
    intro s h1 h2 h3 h4 h0
    exact hg0 s ((hZ s).mpr ⟨⟨h1, h2, h3, h4⟩, by rw [hfg, h0, mul_zero]⟩) h0
  have hdg : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → c ≤ s.im → s.im ≤ d →
      DifferentiableAt ℂ (fun s => logDeriv g s * W s) s := by
    intro s h1 h2 h3 h4
    exact (((hg.analyticAt s).deriv.differentiableAt).div (hg s) (hgs s h1 h2 h3 h4)).mul (hW s)
  have hds : ∀ ρ, Differentiable ℂ (dslope W ρ) := fun ρ => by
    rw [← differentiableOn_univ, differentiableOn_dslope Filter.univ_mem]
    exact hW.differentiableOn
  have hci : ∀ ρ ∈ Z, ContinuousOn (fun s : ℂ => (s - ρ)⁻¹) (edges a b c d) := fun ρ hρ =>
    ContinuousOn.inv₀ (by fun_prop) fun s hs => sub_ne_zero.mpr (by
      rintro rfl; exact hedge _ hs hρ)
  have hsplit : EqOn (fun s => logDeriv f s * W s) (fun s => logDeriv g s * W s +
      ∑ ρ ∈ Z, (ord f ρ : ℂ) * (dslope W ρ s + W ρ * (s - ρ)⁻¹)) (edges a b c d) := by
    intro s hs
    simp only
    rw [logDeriv_factor hg hfg (hfs s hs) (hedge s hs), add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hsρ : s ≠ ρ := by rintro rfl; exact hedge _ hs hρ
    have hsρ' : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
    rw [dslope_of_ne _ hsρ, slope_def_field]
    field_simp
    ring
  have hcp : ∀ ρ ∈ Z, ContinuousOn (fun s : ℂ => (ord f ρ : ℂ) *
      (dslope W ρ s + W ρ * (s - ρ)⁻¹)) (edges a b c d) := fun ρ hρ =>
    continuousOn_const.mul ((hds ρ).continuous.continuousOn.add
      (continuousOn_const.mul (hci ρ hρ)))
  rw [around_congr hab hcd hsplit, around_add hab hcd
    (fun s hs => (hdg s hs.1.1 hs.1.2.1 hs.1.2.2.1 hs.1.2.2.2).continuousAt.continuousWithinAt)
    (continuousOn_finsetSum _ hcp), around_zero hab hcd hdg, zero_add,
    around_sum hab hcd hcp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hin ρ hρ
  rw [around_mul, around_add hab hcd (F := dslope W ρ) (G := fun s => W ρ * (s - ρ)⁻¹)
    (hds ρ).continuous.continuousOn
    (continuousOn_const.mul (hci ρ hρ)), around_mul, around_inv h1 h2 h3 h4,
    around_zero hab hcd fun s _ _ _ _ => hds ρ s]
  ring

end
end ZetaWaves
