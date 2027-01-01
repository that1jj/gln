/-
SPDX-License-Identifier: Apache-2.0
Contributed by Derek Betances. For credit and sources see README.md in examples/zeta-waves.
-/
import ZetaWaves.Completed
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # A safe height

Between `T` and `T + 1` there is always a height where one can cross the strip without coming too
close to a zero. -/

open Complex Set
open scoped Interval

namespace ZetaWaves


theorem E_zeros_finite {S : Set ℂ} (hS : IsCompact S) : {ρ | ρ ∈ S ∧ E ρ = 0}.Finite := by
  refine (hS.inter_riemannZetaZeros_finite).subset fun ρ hρ => ⟨hρ.1, ?_⟩
  obtain ⟨h0, h1⟩ := E_strip hρ.2
  exact (E_zero_iff h0 h1).mp hρ.2

theorem one_le_ord {ρ : ℂ} (h : E ρ = 0) : 1 ≤ ord E ρ := by
  obtain ⟨g, -, hg0, hE⟩ := factor_one E_diff ⟨0, by simp [E_zero]⟩ ρ
  by_contra hlt
  have h0 : ord E ρ = 0 := by omega
  have := hE ρ
  rw [h0, pow_zero, one_mul, h] at this
  exact hg0 this.symm

/-- `E'/E` is continuous along a horizontal line that meets no zero. -/
theorem E_logDeriv_cont_of_ne {y : ℝ} (h : ∀ σ : ℝ, E (σ + y * I) ≠ 0) :
    Continuous fun σ : ℝ => logDeriv E (σ + y * I) :=
  continuous_iff_continuousAt.mpr fun σ =>
    ContinuousAt.comp (g := logDeriv E) (f := fun σ : ℝ => (σ + y * I : ℂ))
      ((E_diff.analyticAt _).deriv.continuousAt.div E_diff.continuous.continuousAt (h σ))
      (by fun_prop)

/-- Among finitely many heights there is always a gap. -/
theorem gap (H : Finset ℝ) (T : ℝ) : ∃ τ, T ≤ τ ∧ τ ≤ T + 1 ∧
    ∀ h ∈ H, 1/(2*((H.card : ℝ) + 1)) ≤ |τ - h| := by
  set k := H.card with hk
  have hk0 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  by_contra hcon
  push Not at hcon
  have hp : ∀ i ∈ Finset.range (k+1), ∃ h ∈ H, |T + (i:ℝ)/((k:ℝ)+1) - h| < 1/(2*((k:ℝ)+1)) := by
    intro i hi
    have hi' : (i:ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine hcon _ (by have : (0:ℝ) ≤ (i:ℝ)/((k:ℝ)+1) := by positivity
                      linarith) ?_
    have : (i:ℝ)/((k:ℝ)+1) ≤ 1 := by rw [div_le_one hk0]; linarith
    linarith
  choose! f hf hfd using hp
  obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (k+1)) (t := H) (by simp [hk]) (fun i hi => hf i hi)
  have h1 := hfd i hi
  have h2 := hfd j hj
  rw [he] at h1
  have h3 : |(i:ℝ) - j| / ((k:ℝ)+1) < 1/((k:ℝ)+1) := by
    have e : (T + (i:ℝ)/((k:ℝ)+1) - f j) - (T + (j:ℝ)/((k:ℝ)+1) - f j) = ((i:ℝ) - j)/((k:ℝ)+1) := by
      ring
    calc |(i:ℝ) - j| / ((k:ℝ)+1) = |((i:ℝ) - j)/((k:ℝ)+1)| := by rw [abs_div, abs_of_pos hk0]
      _ ≤ _ := by rw [← e]; exact abs_sub _ _
      _ < 1/(2*((k:ℝ)+1)) + 1/(2*((k:ℝ)+1)) := add_lt_add h1 h2
      _ = _ := by field_simp; norm_num
  rw [div_lt_div_iff_of_pos_right hk0] at h3
  have h4 : (1:ℝ) ≤ |(i:ℝ) - j| := by
    have : (1:ℤ) ≤ |(i:ℤ) - j| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hij))
    exact_mod_cast this
  linarith

/-- Crossing at distance at least `δ` from a point costs at most `4 / √δ`. -/
theorem cross {ρ : ℂ} {τ δ : ℝ} (hδ : 0 < δ) (h : δ ≤ |τ - ρ.im|) :
    ∫ σ : ℝ in (-1:ℝ)..2, ‖(σ + τ * I - ρ : ℂ)⁻¹‖ ≤ 4 / √δ := by
  set b := ρ.re
  set v := |τ - ρ.im| with hv
  have hv0 : 0 < v := hδ.trans_le h
  set l := (√δ)⁻¹ with hl
  have hs : 0 < √δ := Real.sqrt_pos.mpr hδ
  have hl0 : 0 < l := inv_pos.mpr hs
  have hsq : ∀ x : ℝ, ‖(x + τ * I - ρ : ℂ)‖^2 = (x - b)^2 + v^2 := fun x => by
    rw [hv, sq_abs, Complex.sq_norm, normSq_apply]; simp [b]; ring
  have hpos : ∀ x : ℝ, 0 < (x - b)^2 + v^2 := fun x => by positivity
  have hn0 : ∀ x : ℝ, 0 < ‖(x + τ * I - ρ : ℂ)‖ := fun x =>
    (sq_pos_iff.mp (by rw [hsq]; exact hpos x)).symm.lt_of_le (norm_nonneg _)
  -- `1/n ≤ l/2 + 1/(2 l n²)`
  have hpt : ∀ x : ℝ, ‖(x + τ * I - ρ : ℂ)⁻¹‖ ≤
      1/2 * l + 1/(2*l) * (1/((x - b)^2 + v^2)) := fun x => by
    rw [norm_inv, ← hsq x]
    have := hn0 x
    set n := ‖(x + τ * I - ρ : ℂ)‖
    have e : 1/2 * l + 1/(2*l) * (1/n^2) - n⁻¹ = (l*n - 1)^2/(2*l*n^2) := by field_simp; ring
    have : 0 ≤ (l*n - 1)^2/(2*l*n^2) := by positivity
    linarith
  have hc1 : Continuous fun x : ℝ => ‖(x + τ * I - ρ : ℂ)⁻¹‖ :=
    (Continuous.inv₀ (by fun_prop) fun x => norm_pos_iff.mp (hn0 x)).norm
  have hc2 : Continuous fun x : ℝ => 1/((x - b)^2 + v^2) :=
    continuous_const.div (by fun_prop) fun x => (hpos x).ne'
  have hint : ∫ x : ℝ in (-1:ℝ)..2, 1/((x - b)^2 + v^2) ≤ Real.pi / v := by
    have hd : ∀ x ∈ [[(-1:ℝ), 2]], HasDerivAt (fun x : ℝ => Real.arctan ((x - b)/v)/v)
        (1/((x - b)^2 + v^2)) x := fun x _ => by
      have h1 : HasDerivAt (fun x : ℝ => (x - b)/v) (1/v) x :=
        ((hasDerivAt_id x).sub_const b).div_const v
      convert h1.arctan.div_const v using 1
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc2.intervalIntegrable _ _), ← sub_div]
    have h1 := Real.arctan_lt_pi_div_two ((2 - b)/v)
    have h2 := Real.neg_pi_div_two_lt_arctan ((-1 - b)/v)
    exact div_le_div_of_nonneg_right (by linarith) hv0.le
  calc ∫ x : ℝ in (-1:ℝ)..2, ‖(x + τ * I - ρ : ℂ)⁻¹‖
      ≤ ∫ x : ℝ in (-1:ℝ)..2, (1/2 * l + 1/(2*l) * (1/((x - b)^2 + v^2))) :=
        intervalIntegral.integral_mono_on (by norm_num) (hc1.intervalIntegrable _ _)
          ((continuous_const.fun_add (hc2.const_mul _)).intervalIntegrable _ _)
          fun x _ => hpt x
    _ = 3/2 * l + 1/(2*l) * ∫ x : ℝ in (-1:ℝ)..2, 1/((x - b)^2 + v^2) := by
        rw [intervalIntegral.integral_add (by simp) ((hc2.const_mul _).intervalIntegrable _ _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
        norm_num; ring
    _ ≤ 3/2 * l + 1/(2*l) * (Real.pi / δ) := by
        gcongr
        exact hint.trans (div_le_div_of_nonneg_left Real.pi_pos.le hδ h)
    _ = (3 + Real.pi)/2 / √δ := by
        have e : Real.pi / δ = Real.pi / (√δ * √δ) := by rw [Real.mul_self_sqrt hδ.le]
        rw [hl, e]
        field_simp
    _ ≤ 4 / √δ := by gcongr; linarith [Real.pi_le_four]

/-- The zeros near height `T`: with multiplicity they are at most `K T`, and they account for
`E'/E` up to `K T`. -/
theorem zeros_near : ∃ K > 0, ∀ T : ℝ, 2 ≤ T → ∃ Z : Finset ℂ,
    (∀ ρ ∈ Z, E ρ = 0) ∧ (∀ ρ, E ρ = 0 → |ρ.im - T| ≤ 1 → ρ ∈ Z) ∧
    ∑ ρ ∈ Z, (ord E ρ : ℝ) ≤ K * T ∧
    ∀ z : ℂ, |z.re - 2| ≤ 3 → |z.im - T| ≤ 1 → E z ≠ 0 →
      ‖logDeriv E z - ∑ ρ ∈ Z, (ord E ρ : ℂ) / (z - ρ)‖ ≤ K * T := by
  obtain ⟨K, hK, hgr⟩ := E_growth
  refine ⟨3*K, by positivity, fun T hT => ?_⟩
  set c : ℂ := 2 + T * I with hc
  have hfin := E_zeros_finite (isCompact_closedBall c 8)
  have hZ : ∀ ρ, ρ ∈ hfin.toFinset ↔ ‖ρ - c‖ ≤ 8 ∧ E ρ = 0 := fun ρ => by simp [dist_eq_norm]
  have hM : 0 < K*T := by positivity
  obtain ⟨hcount, hlog⟩ := local_step E_diff (c := c) (r := 8) (M := K*T) (by norm_num) hM
    (E_ne_of_one_le (by simp [hc])) (fun z hz => hgr T hT z (by norm_num at hz; exact hz)) hZ
  have hdist : ∀ z : ℂ, |z.re - 2| ≤ 3 → |z.im - T| ≤ 1 → ‖z - c‖ ≤ 4 := fun z h1 h2 => by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : (z - c).re = z.re - 2 := by simp [hc]
    have e2 : (z - c).im = z.im - T := by simp [hc]
    rw [e1, e2]; linarith
  refine ⟨hfin.toFinset, fun ρ h => ((hZ ρ).mp h).2, fun ρ h0 h1 => (hZ ρ).mpr ⟨?_, h0⟩, ?_, ?_⟩
  · obtain ⟨h2, h3⟩ := E_strip h0
    linarith [hdist ρ (by rw [abs_le]; constructor <;> linarith) h1]
  · have h1 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : 0 ≤ ∑ ρ ∈ hfin.toFinset, (ord E ρ : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    nlinarith
  · intro z h1 h2 h3
    exact (hlog z (by linarith [hdist z h1 h2]) h3).trans (le_of_eq (by ring))

/-- **A safe height.** -/
theorem safe_height : ∃ K > 0, ∀ T : ℝ, 2 ≤ T → ∃ τ, T ≤ τ ∧ τ ≤ T + 1 ∧
    (∀ σ : ℝ, E (σ + τ * I) ≠ 0) ∧
    (∫ σ : ℝ in (-1:ℝ)..2, ‖logDeriv E (σ + τ * I)‖ ≤ K * (T * √T)) ∧
    ∀ Z : Finset ℂ, (∀ ρ ∈ Z, E ρ = 0 ∧ T ≤ ρ.im ∧ ρ.im ≤ T + 1) →
      ∑ ρ ∈ Z, (ord E ρ : ℝ) ≤ K * T := by
  obtain ⟨K, hK, hnear⟩ := zeros_near
  refine ⟨3*K + K*(4*√(2*K + 1)), by positivity, fun T hT => ?_⟩
  obtain ⟨Z, hZ0, hZ1, hN, hlog⟩ := hnear T hT
  obtain ⟨τ, h1, h2, h3⟩ := gap (Z.image im) T
  have hτ : |τ - T| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  set k := (Z.image im).card
  have hkN : (k:ℝ) ≤ K * T := by
    have h4 : (k:ℝ) ≤ Z.card := by exact_mod_cast Finset.card_image_le
    refine (h4.trans ?_).trans hN
    rw [Finset.card_eq_sum_ones]
    push_cast
    exact Finset.sum_le_sum fun ρ hρ => by exact_mod_cast one_le_ord (hZ0 ρ hρ)
  set δ := 1/(2*((k:ℝ) + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hgap : ∀ ρ ∈ Z, δ ≤ |τ - ρ.im| := fun ρ hρ => h3 _ (Finset.mem_image_of_mem _ hρ)
  have hne : ∀ σ : ℝ, E (σ + τ * I) ≠ 0 := fun σ h0 => by
    have := hgap _ (hZ1 _ h0 (by simpa using hτ))
    simp at this
    linarith
  refine ⟨τ, h1, h2, hne, ?_, fun Z' hZ' => ?_⟩
  · have hc1 : Continuous fun σ : ℝ => logDeriv E (σ + τ * I) := E_logDeriv_cont_of_ne hne
    have hc2 : ∀ ρ ∈ Z, Continuous fun σ : ℝ => (ord E ρ : ℝ) * ‖(σ + τ * I - ρ : ℂ)⁻¹‖ :=
      fun ρ hρ => by
        refine (Continuous.inv₀ (by fun_prop) fun σ h0 => ?_).norm.const_mul _
        have h4 := hgap ρ hρ
        have h5 : τ - ρ.im = 0 := by simpa using congrArg im h0
        rw [h5, abs_zero] at h4
        linarith
    have hpt : ∀ σ ∈ Icc (-1:ℝ) 2, ‖logDeriv E (σ + τ * I)‖ ≤ K*T +
        ∑ ρ ∈ Z, (ord E ρ : ℝ) * ‖(σ + τ * I - ρ : ℂ)⁻¹‖ := by
      intro σ hσ
      have h5 := hlog (σ + τ * I) (by rw [abs_le]; constructor <;> simp <;> linarith [hσ.1, hσ.2])
        (by simpa using hτ) (hne σ)
      have h6 : ‖∑ ρ ∈ Z, (ord E ρ : ℂ) / (σ + τ * I - ρ)‖ ≤
          ∑ ρ ∈ Z, (ord E ρ : ℝ) * ‖(σ + τ * I - ρ : ℂ)⁻¹‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
        rw [div_eq_mul_inv, norm_mul, Complex.norm_natCast]
      linarith [norm_le_norm_sub_add (logDeriv E (σ + τ * I))
        (∑ ρ ∈ Z, (ord E ρ : ℂ) / (σ + τ * I - ρ))]
    have hsum := continuous_finsetSum Z hc2
    have hroot : 4/√δ ≤ 4*√(2*K + 1) * √T := by
      have e1 : 4/√δ = 4*√(2*((k:ℝ) + 1)) := by
        rw [hδ, Real.sqrt_div zero_le_one, Real.sqrt_one, div_div_eq_mul_div, div_one]
      rw [e1, mul_assoc, ← Real.sqrt_mul (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) (by norm_num)
    have h1T : 1 ≤ √T := Real.one_le_sqrt.mpr (by linarith)
    calc ∫ σ : ℝ in (-1:ℝ)..2, ‖logDeriv E (σ + τ * I)‖
        ≤ ∫ σ : ℝ in (-1:ℝ)..2, (K*T + ∑ ρ ∈ Z, (ord E ρ : ℝ) * ‖(σ + τ * I - ρ : ℂ)⁻¹‖) :=
          intervalIntegral.integral_mono_on (by norm_num) (hc1.norm.intervalIntegrable _ _)
            ((continuous_const.add hsum).intervalIntegrable _ _) hpt
      _ = 3*(K*T) + ∑ ρ ∈ Z, (ord E ρ : ℝ) * ∫ σ : ℝ in (-1:ℝ)..2, ‖(σ + τ * I - ρ : ℂ)⁻¹‖ := by
          rw [intervalIntegral.integral_add (by simp) (hsum.intervalIntegrable _ _),
            intervalIntegral.integral_const,
            intervalIntegral.integral_finsetSum fun ρ hρ => (hc2 ρ hρ).intervalIntegrable _ _]
          simp only [intervalIntegral.integral_const_mul]
          norm_num
      _ ≤ 3*(K*T) + ∑ ρ ∈ Z, (ord E ρ : ℝ) * (4*√(2*K + 1) * √T) := by
          gcongr with ρ hρ
          exact (cross hδ0 (hgap ρ hρ)).trans hroot
      _ ≤ 3*(K*T)*√T + K*T * (4*√(2*K + 1) * √T) := by
          rw [← Finset.sum_mul]
          exact add_le_add (le_mul_of_one_le_right (by positivity) h1T) (by gcongr)
      _ = _ := by ring
  · have hsub : Z' ⊆ Z := fun ρ hρ => by
      obtain ⟨a, b, d⟩ := hZ' ρ hρ
      exact hZ1 ρ a (by rw [abs_le]; constructor <;> linarith)
    have h4 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun ρ => (ord E ρ : ℝ)) hsub
      fun _ _ _ => Nat.cast_nonneg _
    have h5 : 0 ≤ (2*K + K*(4*√(2*K + 1))) * T := by positivity
    linarith

end ZetaWaves
