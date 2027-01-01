/-
SPDX-License-Identifier: Apache-2.0
Contributed by Derek Betances. For credit and sources see README.md in examples/zeta-waves.
-/
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The wave made from the zeros of zeta

Everything needed to read the statements in `ZetaWaves.lean`, and nothing else. The only import is
Mathlib, and `riemannZeta` is Mathlib's.

`wave T x = -(4π/T) · ∑ m(ρ) (1 - γ/T) cos(γ log x)`, over the zeros `ρ = β + iγ` of `ζ` with
`0 < β < 1` and `0 < γ < T`, where `m(ρ)` is the multiplicity of `ρ`. -/

open Complex Set

namespace ZetaWaves

/-- Only finitely many zeros in the critical strip lie below a given height. -/
theorem zeros_finite (T : ℝ) :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T}.Finite := by
  have hK : IsCompact (Icc (0:ℝ) 1 ×ℂ Icc (0:ℝ) T) := isCompact_Icc.reProdIm isCompact_Icc
  refine hK.inter_riemannZetaZeros_finite.subset fun ρ ⟨h1, h2, h3, h4, h5⟩ => ?_
  exact ⟨mem_reProdIm.mpr ⟨⟨h2.le, h3.le⟩, ⟨h4.le, h5.le⟩⟩, h1⟩

/-- The zeros of `ζ` in the critical strip with height between `0` and `T`. -/
noncomputable def zeros (T : ℝ) : Finset ℂ := (zeros_finite T).toFinset

/-- The multiplicity of a zero: the order of vanishing of `ζ` there. It is at least `1` at every
point of `zeros T` (`one_le_mult`). -/
noncomputable def mult (ρ : ℂ) : ℕ := (analyticOrderAt riemannZeta ρ).toNat

/-- **The wave** of all zeros below height `T`, at the point `x`. -/
noncomputable def wave (T x : ℝ) : ℝ :=
  -(4 * Real.pi / T) * ∑ ρ ∈ zeros T, (mult ρ : ℝ) * ((1 - ρ.im / T) * Real.cos (ρ.im * Real.log x))

theorem mem_zeros {T : ℝ} {ρ : ℂ} : ρ ∈ zeros T ↔
    riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T := by
  simp [zeros]

end ZetaWaves
