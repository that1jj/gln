# Waves from the zeros of zeta

A small project that *uses* the Riemann hypothesis proved in this repository.
`GaussianFoundations.Main.riemann` proves `RiemannHypothesis` exactly as Mathlib defines it, so any
theorem about Mathlib's `riemannZeta` can take it as it is. Here one does: add up one wave for every
zero of ζ, and peaks appear at the prime powers.

$$W_T(x) = -\frac{4\pi}{T} \sum_{0<\gamma<T} m(\rho) \left(1 - \frac{\gamma}{T}\right) \cos(\gamma \log x)$$

The sum runs over the zeros ρ = β + iγ of ζ with 0 < β < 1, and m(ρ) is the multiplicity of ρ. In Lean
this is `wave T x`, defined in [`ZetaWaves/Defs.lean`](ZetaWaves/Defs.lean) on Mathlib alone.

## The theorems

Let q = pᵏ be a power of a prime p, with k ≥ 1. As T → ∞:

| Where | The wave tends to | In Lean |
| --- | --- | --- |
| at q | log p / √q | `wave_limit_prime_power` |
| at any real x > 1 that isn't a prime power | 0 | `wave_limit_other` |
| at q · e^(c/T), for a fixed c ≠ 0 | (log p / √q) · 2(1 − cos c)/c² | `wave_peak_shape` |
| at x · e^(c/T), for such an x and a fixed c | 0 | `wave_no_peak` |
| at q · e^(±3π/T) | (log p / √q) · 4/(9π²), about 1/22 of the peak | `wave_ripple_height` |

The third line is the shape of a peak: (sin(c/2)/(c/2))², which is zero at c = ±2π and has smaller and
smaller ripples beyond. `wave_ripples` says that the first ripple on each side never goes away. For all
large T the wave is positive at q · e^(±3π/T), and the logarithm of that point is more than 2π/T from
log n for every whole number n ≥ 1, so the point lies outside every peak.

The exact statements are in [`ZetaWaves.lean`](ZetaWaves.lean), and again in
[`ZetaWaves/Challenge.lean`](ZetaWaves/Challenge.lean), which doesn't import this repository. None of
them has a hypothesis beyond those in the table.

## What it is good for

- **It shows the theorem can be used as it stands.** One import and one name are enough. Nothing has to
  be translated between this repository's definitions and Mathlib's.
- **It is a short way to check the Riemann hypothesis alone.** The import needs 649 of this
  repository's 129,497 Lean files. They build in about 17 minutes on 4 cores, with 16 GB of memory.
- **It has its own challenge file.** `comparator.json` has the Riemann hypothesis and the six theorems
  compared with `ZetaWaves/Challenge.lean`, in the way the repository's own `comparator.json` works.

## Check it

On Linux, with git, curl, which and [elan](https://github.com/leanprover/elan), about 16 GB of memory and
30 GB of free disk:

```bash
examples/zeta-waves/verify.sh
```

[`verify.sh`](verify.sh) fetches the compiled Mathlib, builds the 649 files and this example, and prints
the axioms. Then it downloads Lean 4.37.1 for its `lake comparator`, builds lean4lean from its source,
exports the seven theorems with everything they use, and hands them to the comparator. That compares the
statements with the challenge file, allows only the three standard axioms, and replays every proof the
theorems rest on, Mathlib's included, in six checker programs: Lean's own kernel in two builds, lean4lean
(derived from that kernel), nanoda, con-leche, and con-ron (con-leche in Rust). Where bubblewrap works,
the checkers run in a sandbox; where it doesn't, they run without one and Lake prints a warning. The whole
thing takes about 37 minutes on 4 cores, and only a run that ends in PASS has passed.

The script builds and exports both sides itself, and all six programs read the same export. So it guards
against mistakes, not against code written to deceive.

To build only, from the top of the repository:
`lake exe cache get && cd examples/zeta-waves && lake build`.

## Use the theorem in a project of your own

With the same `lean-toolchain`, and this in `lakefile.toml`:

```toml
[[require]]
name = "gln"
git = "https://github.com/constantterm/gln"
rev = "9924a353b78b2920c20fdf585ae0e302d6206451"
```

`import GaussianModel.Foundations.RiemannHypothesisAndCodes` then gives you
`GaussianFoundations.Main.riemann : RiemannHypothesis`.

## Who did what

| Part | Whose it is |
| --- | --- |
| The Riemann hypothesis, `GaussianFoundations.Main.riemann` | The anonymous author or authors of this repository. Nothing here adds to their proof. |
| ζ, its basic theory, and the statement `RiemannHypothesis` | [Mathlib](https://github.com/leanprover-community/mathlib4) and its authors. |
| The mathematics of the limits | Known. That the primes show up in sums over the zeros goes back to Riemann (1859), and the limit at a fixed x to Landau (1911). The shape beside a prime power is in print for the sum without the weight (Ford and Zaharescu 2005, Lemma 1). The weight averages that sum over the cutoff, with x held fixed, and the shape and the ripples here follow in a few lines. We claim nothing new. |
| The Lean proof from `RiemannHypothesis` to the limits, and this text | This example. Derek Betances started and directed the work; Claude, an AI assistant, wrote it. |

## What this doesn't show

- It isn't a review of the proof of the Riemann hypothesis by a person. Programs checked that proof here;
  nobody read it for this example.
- It isn't a sign that the limits need the Riemann hypothesis. Selberg's bound (1946) on how many zeros
  can lie off the critical line is enough: see (3.8) in Ford and Zaharescu. The hypothesis makes the
  proof short.
- It says nothing about how fast the limits are reached, or about many x at once, so it isn't a way to
  find primes.
- It says nothing about the other theorems of this repository. Some are in the 649 files and get compiled
  with them, but they aren't compared, and only those that the proof rests on are replayed. The rest of
  the repository isn't built.

## How the proof goes

Only `ZetaWaves.lean` imports this repository. Everything else needs Mathlib alone, and up to
`Landau.lean` no hypothesis is used.

| File | What it does |
| --- | --- |
| `Defs` | The zeros, their multiplicity and the wave |
| `LocalZeros`, `Rectangle`, `Means` | Complex analysis that isn't about ζ: zeros near a point, zeros inside a rectangle, long averages |
| `Completed` | The completed zeta function and its growth. Along the line Re s = 2, its logarithmic derivative times x^(it) has an average that sees only the prime power at x |
| `SafeHeight` | Between T and T + 1 there is a height where the critical strip can be crossed |
| `Landau` | Landau's formula, averaged, for the zeros wherever they are |
| `Limit` | If all of them have real part 1/2, the wave is that average. This is the one use of the hypothesis, in `re_eq_half` |

## Exact versions

| | |
| --- | --- |
| Lean | 4.34.1, from [`lean-toolchain`](lean-toolchain), the same as the repository's |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612`, the repository's own pin |
| The eight other packages | [`lake-manifest.json`](lake-manifest.json), the same revisions as the repository's |
| This repository, when this was written | `9924a353b78b2920c20fdf585ae0e302d6206451` |
| Checkers | Those that come with Lean 4.37.1, except lean4lean: `d51e8adaabaaed19d838adbece49757d2a770b3c`, its branch for Lean 4.34, since the one in 4.37.1 can't read exports from before 4.35 |
| Exporter | lean4export `076e8e57707e813375e8f9da8bf989799ace9680`, the one that lean4lean names |

## Sources

- B. Riemann, *Ueber die Anzahl der Primzahlen unter einer gegebenen Grösse*, 1859.
- E. Landau, *Über die Nullstellen der Zetafunktion*, Math. Ann. 71 (1911), 548–564,
  [doi:10.1007/BF01456808](https://doi.org/10.1007/BF01456808).
- A. Selberg, *Contributions to the theory of the Riemann zeta-function*, Arch. Math. Naturvid. 48
  (1946), no. 5, 89–155.
- K. Ford and A. Zaharescu, *On the distribution of imaginary parts of zeros of the Riemann zeta
  function*, J. reine angew. Math. 579 (2005), 145–158, [arXiv:math/0405459](https://arxiv.org/abs/math/0405459).

## Licence

Apache 2.0, like the rest of the repository: see [`LICENSE`](../../LICENSE). No code is copied from
Mathlib or from this repository; both are only imported.
