/-
SPDX-License-Identifier: Apache-2.0
Contributed by Derek Betances. For credit and sources see README.md in examples/zeta-waves.
-/
import GaussianModel.Foundations.RiemannHypothesisAndCodes
import ZetaWaves.Limit

/-! # Waves from the zeros of zeta: a small use of the Riemann hypothesis proved in this repository

`GaussianFoundations.Main.riemann` proves Mathlib's own `RiemannHypothesis`. This file hands it to
theorems about Mathlib's `riemannZeta`. It is the only file of the example that imports the
repository; the rest needs Mathlib alone. The wave is defined in `ZetaWaves/Defs.lean`:

`wave T x = -(4π/T) · ∑ m(ρ) (1 - γ/T) cos(γ log x)`, over the zeros `ρ = β + iγ` of `ζ` with
`0 < β < 1` and `0 < γ < T`, each counted with its multiplicity `m(ρ)`. -/

open Filter Topology

namespace ZetaWaves

/-- **The limit at a prime power.** At `q = p^k` the wave tends to `log p / √q`. -/
theorem wave_limit_prime_power {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    Tendsto (fun T => wave T (p^k : ℕ)) atTop (𝓝 (Real.log p / √(p^k : ℕ))) := by
  simpa using wave_tendsto_prime_power GaussianFoundations.Main.riemann hp hk 0

/-- **The limit elsewhere.** At every other `x > 1` the wave tends to `0`. -/
theorem wave_limit_other {x : ℝ} (hx : 1 < x) (hq : ∀ q : ℕ, IsPrimePow q → (q:ℝ) ≠ x) :
    Tendsto (fun T => wave T x) atTop (𝓝 0) := by
  simpa using wave_tendsto_zero GaussianFoundations.Main.riemann hx hq 0

/-- **The shape of a peak.** Close to `q = p^k`, at `q e^(c/T)`, the wave tends to
`(log p / √q) · 2(1 - cos c)/c²`, which is `(log p / √q) · sinc²(c/2)`. -/
theorem wave_peak_shape {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun T => wave T ((p^k : ℕ) * Real.exp (c/T))) atTop
      (𝓝 (Real.log p / √(p^k : ℕ) * (2 * (1 - Real.cos c) / c^2))) := by
  simpa only [sinc_sq hc] using wave_tendsto_prime_power GaussianFoundations.Main.riemann hp hk c

/-- **No peak elsewhere.** Close to any other `x > 1`, at `x e^(c/T)`, the wave tends to `0`. -/
theorem wave_no_peak {x : ℝ} (hx : 1 < x) (hq : ∀ q : ℕ, IsPrimePow q → (q:ℝ) ≠ x) (c : ℝ) :
    Tendsto (fun T => wave T (x * Real.exp (c/T))) atTop (𝓝 0) :=
  wave_tendsto_zero GaussianFoundations.Main.riemann hx hq c

/-- **The first ripple on each side.** At `q e^(±3π/T)`, near its top, the wave tends to
`(log p / √q) · 4/(9π²)`. -/
theorem wave_ripple_height {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Tendsto (fun T => wave T ((p^k : ℕ) * Real.exp (s * (3 * Real.pi) / T))) atTop
      (𝓝 (Real.log p / √(p^k : ℕ) * (4 / (9 * Real.pi^2)))) := by
  simpa only [sinc_sq_ripple hs] using
    wave_tendsto_prime_power GaussianFoundations.Main.riemann hp hk (s * (3 * Real.pi))

/-- **The ripples don't go away.** For all large `T` the wave is positive at `q e^(±3π/T)`, although
these points are more than `2π/T` from every whole number on the log scale. -/
theorem wave_ripples {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∀ᶠ T in atTop, 0 < wave T ((p^k : ℕ) * Real.exp (s * (3 * Real.pi) / T)) ∧
      ∀ n : ℕ, 1 ≤ n → 2 * Real.pi / T <
        |Real.log ((p^k : ℕ) * Real.exp (s * (3 * Real.pi) / T)) - Real.log n| := by
  have h : 0 < Real.log p / √(p^k : ℕ) * (4 / (9 * Real.pi^2)) := by
    have := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
    have : 0 < √((p^k : ℕ):ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (pow_pos hp.pos k))
    positivity
  exact ((wave_ripple_height hp hk hs).eventually (lt_mem_nhds h)).and
    (ripple_apart (pow_pos hp.pos k) hs)

end ZetaWaves
