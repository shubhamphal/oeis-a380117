# Unconditional Sign Changes and Super-Bias Oscillations of OEIS A380117

Unconditional Lean 4 resolution of Peter Luschny's sign-change conjecture for
[OEIS A380117](https://oeis.org/A380117) (*"a(n) = n - A380118(n)."*, published January 30, 2025;
companion sequence [OEIS A380118](https://oeis.org/A380118) with identity by Amiram Eldar),
together with a standalone 28-page AMS LaTeX paper.

## Main Results

For each integer $n \ge 1$, define
$$a(n) = n - \sum_{k=1}^{n} \bigl(\exp(\Lambda(k)) - \mathbf{1}_{\mathbb{P}}(k)\,k\bigr) = \pi(n) - \sum_{\substack{p^e \le n \\ e \ge 2}} (p - 1),$$
and decompose $a(n) = \Delta(n) + R(n)$ with $\Delta(n) = \pi(n) - \sum_{p^2 \le n} p$ and
$|R(n)| \le 4 n^{2/3}$. Although the leading $\mathrm{Li}(n)$ terms cancel identically and the
quadratic layer carries a positive Chebyshev bias $+\frac{2}{3} n^{3/4} / \log n$, we establish
unconditionally:

1. **`OeisA380117.a_unconditional_super_bias_oscillation`** and
   **`OeisA380117.a_unconditional_exponent_oscillation`**: For every $K \in \mathbb{R}$, both
   $a(n) > K n^{3/4} / \log n$ and $a(n) < -K n^{3/4} / \log n$ hold for infinitely many
   $n \ge 2$; moreover, with
   $\Theta = \sup\{\mathrm{Re}(\rho) : \zeta(\rho) = 0,\, 0 < \mathrm{Re}(\rho) < 1\} \in [1/2, 1]$,
   both $a(n) > n^{\sigma}$ and $a(n) < -n^{\sigma}$ hold infinitely often for every
   $\sigma < (1 + \Theta) / 2$.
2. **`OeisA380117.a_sign_changes_infinitely_often`** and
   **`OeisA380117.a_strict_sign_alternation`**: Both $\{n \ge 1 : a(n) > 0\}$ and
   $\{n \ge 1 : a(n) < 0\}$ are infinite, and beyond every $N$ there exist $N \le m < k$ with
   $a(m) > 0$ and $a(k) < 0$, resolving Luschny's conjecture.
3. **`OeisA380117.primeSquareRace_unconditional_oscillation`** and
   **`OeisA380117.primeCount_sq_sub_sumPrimes_oscillation`**: For every $K \in \mathbb{R}$,
   $\pi(n) - \sum_{p^2 \le n} p$ crosses $\pm K n^{3/4} / \log n$ infinitely often, and
   $\pi(m^2) - \sum_{p \le m} p$ crosses $\pm K m^{3/2} / \log m$ infinitely often.
4. **Analytic and arithmetic infrastructure** (14 further exported theorems in `OeisA380117`):
   Luschny's divisor-lcm identity, Eldar's identity, step recurrence, and exponent-stratified
   decomposition; certified initial sign flips; $|R(n)| \le 4 n^{2/3}$ ($n \ge 1$); negativity of
   $\zeta(\sigma)$ on $(0, 1)$, entireness and symmetry of $\xi(s)$, sharp $1/(2\pi)$
   averaged-Jensen Riemann--von Mangoldt lower bound on $N(T)$, and $\Theta \in [1/2, 1]$; the
   Mellin logarithmic-derivative identity on $\mathrm{Re}(s) > 2/3$; off-critical Landau Mellin
   oscillation ($\Theta > 1/2$); and critical-line Ingham--Fejer--Poisson--Dirichlet oscillation
   ($\Theta = 1/2$).

All twenty exported theorems use strictly the standard axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero custom axioms, zero `decide` or
`native_decide`, zero `set_option` or `maxHeartbeats` overrides).

## Repository Layout

- `Challenge.lean` -- concise statement module (14 public definitions, 20 theorem signatures; 244 lines).
- `Solution.lean` -- re-exports `OeisA380117` for mechanical verification by `lake comparator`.
- `OeisA380117.lean` -- complete self-contained Lean 4 formalization (7,711 lines).
- `paper/oeis_a380117.tex`, `paper/oeis_a380117.pdf` -- standalone 28-page AMS LaTeX paper and PDF.
- `comparator.json` -- `lake comparator` verification specification (20 exported theorems).
- `formalization.yaml` -- structured provenance, source alignment, and AI-assistance metadata.
- `LICENSE` -- Apache License 2.0.

## Verification

```bash
python3 scripts/check-lean-sources.py OeisA380117.lean Challenge.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake build
./scripts/verify-comparator.sh
```
