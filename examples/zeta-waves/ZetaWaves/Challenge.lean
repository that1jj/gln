/-
SPDX-License-Identifier: Apache-2.0
Contributed by Derek Betances. For credit and sources see README.md in examples/zeta-waves.
-/
import ZetaWaves.Defs

/-! # The statements, on Mathlib alone

What this example claims, with `sorry` in place of every proof. This file imports Mathlib and
`ZetaWaves/Defs.lean`, and nothing from the repository, so nothing there can change what the words
mean. `comparator.json` has the proved theorems compared with these statements. -/

open Filter Topology

/-- The repository's theorem, under its own name, with Mathlib's statement. -/
theorem GaussianFoundations.Main.riemann : RiemannHypothesis := sorry

namespace ZetaWaves

theorem wave_limit_prime_power {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    Tendsto (fun T => wave T (p^k : ℕ)) atTop (𝓝 (Real.log p / √(p^k : ℕ))) := sorry

theorem wave_limit_other {x : ℝ} (hx : 1 < x) (hq : ∀ q : ℕ, IsPrimePow q → (q:ℝ) ≠ x) :
    Tendsto (fun T => wave T x) atTop (𝓝 0) := sorry

theorem wave_peak_shape {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun T => wave T ((p^k : ℕ) * Real.exp (c/T))) atTop
      (𝓝 (Real.log p / √(p^k : ℕ) * (2 * (1 - Real.cos c) / c^2))) := sorry

theorem wave_no_peak {x : ℝ} (hx : 1 < x) (hq : ∀ q : ℕ, IsPrimePow q → (q:ℝ) ≠ x) (c : ℝ) :
    Tendsto (fun T => wave T (x * Real.exp (c/T))) atTop (𝓝 0) := sorry

theorem wave_ripple_height {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Tendsto (fun T => wave T ((p^k : ℕ) * Real.exp (s * (3 * Real.pi) / T))) atTop
      (𝓝 (Real.log p / √(p^k : ℕ) * (4 / (9 * Real.pi^2)))) := sorry

theorem wave_ripples {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∀ᶠ T in atTop, 0 < wave T ((p^k : ℕ) * Real.exp (s * (3 * Real.pi) / T)) ∧
      ∀ n : ℕ, 1 ≤ n → 2 * Real.pi / T <
        |Real.log ((p^k : ℕ) * Real.exp (s * (3 * Real.pi) / T)) - Real.log n| := sorry

end ZetaWaves
