module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

set_option maxSynthPendingDepth 3

namespace OeisA380117

/-- The exponential von Mangoldt function (OEIS A014963): `p` when `k = p^e` (`e >= 1`) is a
prime power, and `1` otherwise. -/
def expMangoldt (k : ℕ) : ℤ :=
  if IsPrimePow k then (k.minFac : ℤ) else 1

/-- The prime-or-zero indicator (OEIS A061397): `k` if `k` is prime, and `0` otherwise. -/
def primeOrZero (k : ℕ) : ℤ :=
  if k.Prime then (k : ℤ) else 0

/-- The cumulative proper-prime-power weight (OEIS A380118):
`sum_{k = 1}^n (expMangoldt k - primeOrZero k)`. -/
def sumProperPrimePow (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, (expMangoldt k - primeOrZero k)

/-- Peter Luschny's sequence OEIS A380117:
`a(n) = n - sum_{k = 1}^n (expMangoldt k - primeOrZero k)`. -/
def a (n : ℕ) : ℤ :=
  (n : ℤ) - ∑ k ∈ Finset.Icc 1 n, (expMangoldt k - primeOrZero k)

/-- The least common multiple of the nontrivial proper divisors `{d | k : 1 < d < k}`
(OEIS A048671). -/
def properDivisorLcm (k : ℕ) : ℕ :=
  (k.divisors \ {1, k}).lcm id

/-- Luschny's divisor-lcm quotient `k / lcm(divisors(k) \ {1, k})` implementing `expMangoldt k`
for `k >= 1`. -/
def mapleExpLambda (k : ℕ) : ℕ :=
  k / properDivisorLcm k

/-- The prime-counting function `pi(n)` (OEIS A000720), counting primes in `[1, n]`. -/
def primeCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter Nat.Prime).card

/-- The sum of primes `sum_{p <= n} p` (OEIS A034387). -/
def sumPrimes (n : ℕ) : ℕ :=
  ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p

/-- The primary prime-counting versus prime-sum race `pi(n) - sum_{p^2 <= n} p` governing
`a(n)` up to `O(n^{2/3})`. -/
def primeSquareRace (n : ℕ) : ℤ :=
  (primeCount n : ℤ) - (sumPrimes (Nat.sqrt n) : ℤ)

/-- The secondary prime-power remainder `R(n) = a(n) - (pi(n) - sum_{p^2 <= n} p)`, equal to
`pi(floor(sqrt n)) - sum_{e >= 3} sum_{p^e <= n} (p - 1)`. -/
def higherPrimePowerBias (n : ℕ) : ℤ :=
  a n - primeSquareRace n

/-- Riemann's entire completed xi function `xi(s) = (s * (s - 1) * Lambda_0(s) + 1) / 2`, equal
to `(1 / 2) * s * (s - 1) * pi^{-s / 2} * Gamma(s / 2) * zeta(s)` away from `0` and `1`. -/
noncomputable def completedXi (s : ℂ) : ℂ :=
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2

/-- The multiplicity-weighted count `N(T)` of nontrivial zeros `rho` of `riemannZeta` in the
upper critical strip `{0 < Re(rho) < 1, 0 < Im(rho) <= T}`. -/
noncomputable def zetaZeroCount (T : ℝ) : ℕ :=
  ∑ᶠ ρ : ℂ,
    if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T then
      (analyticOrderAt riemannZeta ρ).toNat
    else 0

/-- The supremum `Theta = sup {Re(rho) : zeta(rho) = 0, 0 < Re(rho) < 1}` of the real parts of
the nontrivial zeros of the Riemann zeta function. -/
noncomputable def zetaZeroSup : ℝ :=
  sSup {σ : ℝ | ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ ρ.re = σ}

/-- The Mellin transform `F(s) = int_1^infty a(floor t) * t^{-s - 1} dt` of OEIS A380117. -/
noncomputable def seqMellin (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (1 : ℝ), (a ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-s - 1)

/-- Luschny's divisor-lcm formula `k / lcm(divisors(k) \ {1, k})` coincides with `expMangoldt k`
for every `k >= 1`. -/
theorem expMangoldt_eq_mapleExpLambda (k : ℕ) (hk : 1 ≤ k) :
    expMangoldt k = (mapleExpLambda k : ℤ) := by
  sorry

/-- Amiram Eldar's decomposition of OEIS A380118 into OEIS A072107 minus OEIS A034387. -/
theorem sumProperPrimePow_eq_eldar (n : ℕ) :
    sumProperPrimePow n = (∑ k ∈ Finset.Icc 1 n, expMangoldt k) - (sumPrimes n : ℤ) := by
  sorry

/-- Exact first-difference trichotomy for OEIS A380117: `a(n + 1) - a(n)` equals `+1` when
`n + 1` is prime, `-(p - 1)` when `n + 1 = p^e` (`e >= 2`) is a proper prime power, and `0`
otherwise. -/
theorem a_step (n : ℕ) :
    a (n + 1) - a n =
      if (n + 1).Prime then 1
      else if IsPrimePow (n + 1) then (1 : ℤ) - ((n + 1).minFac : ℤ)
      else 0 := by
  sorry

/-- Exact decomposition of OEIS A380117 into `pi(n)` minus `sum (p - 1)` over all proper prime
powers `p^e <= n` (`e >= 2`). -/
theorem a_eq_primeCount_sub_properPrimePowers (n : ℕ) :
    a n = (primeCount n : ℤ) -
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => IsPrimePow k ∧ ¬ k.Prime),
        ((k.minFac : ℤ) - 1) := by
  sorry

/-- Exponent-stratified prime-power decomposition of OEIS A380117:
`a(n) = pi(n) - sum_{e = 2}^{floor(log_2 n)} sum_{p^e <= n} (p - 1)`. -/
theorem a_eq_primeCount_sub_exponent_sum (n : ℕ) :
    a n = (primeCount n : ℤ) -
      ∑ e ∈ Finset.Icc 2 (Nat.log 2 n),
        ∑ p ∈ (Finset.Icc 1 n).filter (fun p => p.Prime ∧ p ^ e ≤ n), ((p : ℤ) - 1) := by
  sorry

/-- Certified initial terms and the first four sign reversals of OEIS A380117 (`a(2) = 1 > 0`,
`a(27) = -2 < 0`, `a(41) = 1 > 0`, `a(49) = -3 < 0`, `a(71) = 1 > 0`, `a(79) = 3 > 0`). -/
theorem a_initial_sign_witnesses :
    a 1 = 0 ∧ a 2 = 1 ∧ a 24 = 4 ∧ a 25 = 0 ∧ a 27 = -2 ∧ a 41 = 1 ∧
      a 48 = 3 ∧ a 49 = -3 ∧ a 71 = 1 ∧ a 79 = 3 := by
  sorry

/-- Explicit `O(n^{2/3})` bound on the cubic-and-higher prime-power remainder
`higherPrimePowerBias n = a n - primeSquareRace n`: for every `n >= 1`,
`|higherPrimePowerBias n| <= 4 * n^{2/3}`. -/
theorem abs_higherPrimePowerBias_le (n : ℕ) (hn : 1 ≤ n) :
    |(higherPrimePowerBias n : ℝ)| ≤ 4 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  sorry

/-- On the open unit interval `(0, 1)`, the Riemann zeta function is strictly negative on the
real axis and hence nonvanishing. -/
theorem riemannZeta_neg_on_unit_interval (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    (riemannZeta (σ : ℂ)).re < 0 ∧ riemannZeta (σ : ℂ) ≠ 0 := by
  sorry

/-- Entirety, functional equation `xi(1 - s) = xi(s)`, and exact nontrivial-zero characterization
of the completed Riemann xi function `completedXi`. -/
theorem completedXi_entire_and_symm :
    Differentiable ℂ completedXi ∧
      (∀ s : ℂ, completedXi (1 - s) = completedXi s) ∧
      (∀ s : ℂ, completedXi s = 0 ↔ riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1) := by
  sorry

/-- Sharp averaged-Jensen asymptotic lower bound for the nontrivial zero-counting function `N(T)`
of `riemannZeta`, achieving the exact Riemann-von Mangoldt leading constant `1 / (2 * pi)`: for
every `c < 1 / (2 * pi)` and every `T_0`, there exists `T >= T_0` with
`c * T * log T <= zetaZeroCount T`. -/
theorem zetaZeroCount_jensen_lower_bound (c : ℝ) (hc : c < 1 / (2 * Real.pi)) (T₀ : ℝ) :
    ∃ T : ℝ, T₀ ≤ T ∧ c * T * Real.log T ≤ (zetaZeroCount T : ℝ) := by
  sorry

/-- The supremum `Theta = zetaZeroSup` of the real parts of the nontrivial zeros of
`riemannZeta` satisfies `1 / 2 <= Theta <= 1`. -/
theorem zetaZeroSup_mem_Icc : (1 : ℝ) / 2 ≤ zetaZeroSup ∧ zetaZeroSup ≤ 1 := by
  sorry

/-- Exact Mellin-Euler-Mobius logarithmic-derivative decomposition for OEIS A380117: there is a
function `H` complex-analytic on `{Re(s) > 2 / 3}` such that for every `s` with `Re(s) > 1`,
`(s * F(s))' = zeta'(s)/zeta(s) - 2 * zeta'(2s - 1)/zeta(2s - 1) + 2 * zeta'(4s - 2)/zeta(4s - 2)
+ H(s)`. -/
theorem seqMellin_logDeriv_decomposition :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {s : ℂ | (2 : ℝ) / 3 < s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        deriv (fun w : ℂ => w * seqMellin w) s =
          deriv riemannZeta s / riemannZeta s -
            2 * (deriv riemannZeta (2 * s - 1) / riemannZeta (2 * s - 1)) +
            2 * (deriv riemannZeta (4 * s - 2) / riemannZeta (4 * s - 2)) + H s := by
  sorry

/-- Off-critical-line Landau oscillation theorem: whenever `Theta = zetaZeroSup > 1 / 2`, for
every `sigma < (1 + Theta) / 2` the sequence `a(n)` exceeds `+n^sigma` infinitely often and falls
below `-n^sigma` infinitely often. -/
theorem a_offCritical_oscillation (hΘ : (1 : ℝ) / 2 < zetaZeroSup) (σ : ℝ)
    (hσ : σ < (1 + zetaZeroSup) / 2) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ (n : ℝ) ^ σ < (a n : ℝ)} ∧
      Set.Infinite {n : ℕ | 1 ≤ n ∧ (a n : ℝ) < -(n : ℝ) ^ σ} := by
  sorry

/-- Critical-line Ingham-Fejer-Poisson oscillation theorem: if every nontrivial zero of
`riemannZeta` lies on the critical line `Re(rho) = 1 / 2`, then for every real constant `K` the
sequence `a(n)` exceeds `+K * n^{3/4} / log n` infinitely often and falls below
`-K * n^{3/4} / log n` infinitely often. -/
theorem a_critical_fejer_oscillation
    (hRH : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = (1 : ℝ) / 2) (K : ℝ) :
    Set.Infinite {n : ℕ | 2 ≤ n ∧
        K * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.log (n : ℝ) < (a n : ℝ)} ∧
      Set.Infinite {n : ℕ | 2 ≤ n ∧
        (a n : ℝ) < -K * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.log (n : ℝ)} := by
  sorry

/-- Unconditional two-sided super-`n^{3/4} / log n` oscillation of Peter Luschny's sequence
OEIS A380117: for every real constant `K`, both `{n >= 2 : K * n^{3/4} / log n < a(n)}` and
`{n >= 2 : a(n) < -K * n^{3/4} / log n}` are infinite. -/
theorem a_unconditional_super_bias_oscillation (K : ℝ) :
    Set.Infinite {n : ℕ | 2 ≤ n ∧
        K * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.log (n : ℝ) < (a n : ℝ)} ∧
      Set.Infinite {n : ℕ | 2 ≤ n ∧
        (a n : ℝ) < -K * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.log (n : ℝ)} := by
  sorry

/-- Unconditional sharp zero-supremum oscillation theorem for OEIS A380117: for every real
exponent `sigma < (1 + zetaZeroSup) / 2`, both `{n >= 1 : n^sigma < a(n)}` and
`{n >= 1 : a(n) < -n^sigma}` are infinite. -/
theorem a_unconditional_exponent_oscillation (σ : ℝ) (hσ : σ < (1 + zetaZeroSup) / 2) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ (n : ℝ) ^ σ < (a n : ℝ)} ∧
      Set.Infinite {n : ℕ | 1 ≤ n ∧ (a n : ℝ) < -(n : ℝ) ^ σ} := by
  sorry

/-- Unconditional two-sided super-`n^{3/4} / log n` oscillation of the prime-counting versus
prime-sum race `primeSquareRace n = pi(n) - sum_{p^2 <= n} p`. -/
theorem primeSquareRace_unconditional_oscillation (K : ℝ) :
    Set.Infinite {n : ℕ | 2 ≤ n ∧
        K * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.log (n : ℝ) < (primeSquareRace n : ℝ)} ∧
      Set.Infinite {n : ℕ | 2 ≤ n ∧
        (primeSquareRace n : ℝ) < -K * (n : ℝ) ^ ((3 : ℝ) / 4) / Real.log (n : ℝ)} := by
  sorry

/-- Unconditional two-sided super-`m^{3/2} / log m` oscillation (and hence infinitely many sign
changes) of `pi(m^2) - sum_{p <= m} p` across positive integers `m >= 2`. -/
theorem primeCount_sq_sub_sumPrimes_oscillation (K : ℝ) :
    Set.Infinite {m : ℕ | 2 ≤ m ∧
        K * (m : ℝ) ^ ((3 : ℝ) / 2) / Real.log (m : ℝ) <
          ((primeCount (m ^ 2) : ℤ) - (sumPrimes m : ℤ) : ℝ)} ∧
      Set.Infinite {m : ℕ | 2 ≤ m ∧
        ((primeCount (m ^ 2) : ℤ) - (sumPrimes m : ℤ) : ℝ) <
          -K * (m : ℝ) ^ ((3 : ℝ) / 2) / Real.log (m : ℝ)} := by
  sorry

/-- Unconditional resolution of Peter Luschny's conjecture on OEIS A380117: the sequence `a(n)`
assumes strictly positive values for infinitely many `n >= 1` and strictly negative values for
infinitely many `n >= 1`. -/
theorem a_sign_changes_infinitely_often :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ 0 < a n} ∧ Set.Infinite {n : ℕ | 1 ≤ n ∧ a n < 0} := by
  sorry

/-- Unconditional alternating sign-change formulation for OEIS A380117: beyond every threshold
`N`, there exist indices `N <= m < k` with `a(m) > 0` and `a(k) < 0`. -/
theorem a_strict_sign_alternation (N : ℕ) :
    ∃ m k : ℕ, N ≤ m ∧ m < k ∧ 0 < a m ∧ a k < 0 := by
  sorry

end OeisA380117

end
