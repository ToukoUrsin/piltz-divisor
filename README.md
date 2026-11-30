# The Piltz divisor problem under RH, in Lean 4

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. No `sorry`. Licence: Apache-2.0.

Let d_k(n) be the number of ways to write n as an ordered product of k positive integers,
D_k(x) = Σ_{n ≤ x} d_k(n), and

    Δ_k(x) = D_k(x) − Res_{s=1} ζ(s)^k x^s / s = D_k(x) − x·P(log x),

P a real polynomial of degree k − 1 (Titchmarsh, *The Theory of the Riemann Zeta-function*, 2nd ed., §12.1).
This project proves, in Lean 4 with Mathlib:

1. **RH ⟹ Δ_k(x) ≪ x^{1/2+ε}** for every k ≥ 2 and ε > 0 (`piltz_divisor_problem`).
2. **The sharpened bound:** under RH, |Δ_k(x)| ≤ x^{1/2} exp(C_k log x / log log x) for x ≥ 3
   (`piltz_divisor_problem_sharp`).
3. **Lindelöf ⟺ α_k ≤ 1/2 for all k ≥ 2**, with no hypothesis (`Piltz.lindelof_iff_piltz`): the Lindelöf
   hypothesis holds if and only if Δ_k(x) ≪ x^{1/2+ε} for every k ≥ 2 and ε > 0. This is condition (13.4.1) of
   Titchmarsh's Theorem 13.4. The other two conditions of that theorem, (13.4.2) and (13.4.3), on the
   mean-square exponents β_k, are not formalized.

Results 1 and 2 come in two forms: with RH as an explicit hypothesis `(hRH : RiemannHypothesis)` (Mathlib's
definition), depending on Lean's three standard axioms only; and without that hypothesis, depending on one more
axiom, `riemannHypothesis : RiemannHypothesis` (see "What is assumed").

What the bounds add to what is known without RH: α_k ≤ (k−1)/(k+1) for k ≥ 2 and α_k ≤ (k−1)/(k+2) for k ≥ 4
(Titchmarsh, Theorems 12.2 and 12.3) give α_2 ≤ 1/3, α_3 ≤ 1/2 and α_4 ≤ 1/2 unconditionally, where α_k is the
least exponent with Δ_k(x) ≪ x^{α_k+ε}. So result 1 is new information, as mathematics, only for k ≥ 5. For
k = 2 it is weaker than Dirichlet's unconditional O(√x).

## Provenance

The Lean code in this repository was written by AI agents (Anthropic's Claude) working under the direction of
Touko Ursin, and checked before release by a separate agent that had no part in writing it. The Lean kernel checks
every proof; no human mathematician has refereed the statements or this write-up. Corrections are welcome as
issues.

Companion projects named in this README: [montgomery-vaughan](https://github.com/ToukoUrsin/montgomery-vaughan), [zeta-moments](https://github.com/ToukoUrsin/zeta-moments).

## What is new

As far as we could find on 2026-11-30 (GitHub code and repository search, the pull requests of
google-deepmind/formal-conjectures, and web searches for arXiv and the Lean Zulip; X was not searched):

**First in Lean, as far as found:** results 1, 2 and 3 above. A GitHub code search for "Piltz" in Lean files
finds statements only.

**Not first:**

* RH ⟹ the Lindelöf hypothesis (`Piltz.lindelofOfRH` here) was public in Lean from 2026-11-20:
  [AIOvernight/rh-implies-lindelof](https://github.com/AIOvernight/rh-implies-lindelof) (2026-11-20),
  [anaxia-research/lindelof-rh](https://github.com/anaxia-research/lindelof-rh) (2026-11-21),
  [finndoolan-m/rh-lindelof](https://github.com/finndoolan-m/rh-lindelof) (2026-11-22),
  [senamakel/lindelof-rh](https://github.com/senamakel/lindelof-rh) (2026-11-22),
  [Riemann15/RH-to-Lindelof-Lean](https://github.com/Riemann15/RH-to-Lindelof-Lean) (2026-11-27). The proof
  here is a port of anaxia-research/lindelof-rh (see "Licence").
* Littlewood's bound, RH ⟹ |ζ(1/2+it)| ≤ exp(C log|t| / log log|t|) (`littlewood_bound` here), is in
  AIOvernight/rh-implies-lindelof (2026-11-20). The proof here is another one, from Soundararajan's
  Proposition.
* k = 2: Dirichlet's unconditional O(√x), and Hardy's Ω-result, are in
  [ChironTheCentaur/rh-lab-divisor-problem](https://github.com/ChironTheCentaur/rh-lab-divisor-problem)
  (2026-11-26); see also google-deepmind/formal-conjectures pull request 8354 and
  gotrevor/lean-formalizations. `dirichlet_divisor_problem_half` here (k = 2, O(x^{1/2+ε}) under RH) is
  weaker. It is included as a check of the main term for k = 2, x log x + (2γ − 1)x, not as a result on the
  Dirichlet divisor problem.

**Statements without proof elsewhere:** the Dirichlet divisor problem (k = 2) in google-deepmind/formal-conjectures
(`FormalConjectures/Wikipedia/DirichletDivisorProblem.lean`); the unconditional Piltz conjecture
α_k = (k−1)/(2k) in lefttosolve2/open-math-agents and aburan28/crypto-lean (2026-11-25; it writes the main term
as the same circle integral over C(1, 1/2); the definition here was written independently of that file);
VladimirReshetnikov/ProveIt (`HeathBrown.lean`); tadamcz/autoformalization-results.

## Exact Lean statements

`Piltz/Main.lean`:

```lean
theorem piltz_divisor_problem (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |Piltz.Delta k x| ≤ C * x ^ (1 / 2 + ε)
```

with (`Piltz/Defs.lean`)

```lean
noncomputable def dk (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k
noncomputable def summatory (k : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dk k n : ℝ)
noncomputable def mainTermC (k : ℕ) (x : ℝ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∮ s in C(1, 1 / 2), riemannZeta s ^ k * (x : ℂ) ^ s / s
noncomputable def mainTerm (k : ℕ) (x : ℝ) : ℝ := (mainTermC k x).re
noncomputable def Delta (k : ℕ) (x : ℝ) : ℝ := summatory k x - mainTerm k x
```

`Piltz/Statement.lean` imports only Mathlib and writes the same statements without project definitions
(`PiltzStatement.PiltzBound`, `PiltzBoundPoly`, `DirichletDivisorBound`, `PiltzBoundSharp`, `Littlewood`,
`Lindelof`, `LindelofIffPiltz`). It contains definitions only and proves nothing. The theorems:

```lean
theorem piltz_divisor_problem_statement : PiltzStatement.PiltzBound
-- ∑_{n ≤ x} d_k(n) = x P(log x) + O(x^(1/2+ε)),  deg P = k − 1,  leading coefficient 1/(k−1)!
theorem piltz_divisor_problem_poly : PiltzStatement.PiltzBoundPoly
-- k = 2:  ∑_{n ≤ x} d(n) = x log x + (2γ − 1) x + O(x^(1/2+ε))
theorem dirichlet_divisor_problem_half : PiltzStatement.DirichletDivisorBound
```

The sharpening (`Piltz/MainSharp.lean`):

```lean
theorem piltz_divisor_problem_sharp (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
      |Piltz.Delta k x| ≤ x ^ (1 / 2 : ℝ) * Real.exp (C * Real.log x / Real.log (Real.log x))
theorem piltz_divisor_problem_sharp_statement : PiltzStatement.PiltzBoundSharp
theorem littlewood_bound : PiltzStatement.Littlewood
  -- ∃ C, ∀ t, 3 ≤ |t| → ‖ζ(1/2 + it)‖ ≤ exp (C log|t| / log log|t|)
```

That the sharpened bound implies the x^{1/2+ε} bound for every ε (on x ≥ 3) is `PiltzStatement.sharp_imp_eps`
(`Piltz/SharpImpEps.lean`, Mathlib only).

Without the axiom (`#print axioms`: `[propext, Classical.choice, Quot.sound]`):

```lean
theorem Piltz.lindelof_iff_piltz : LindelofHypothesis ↔
    ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |Delta k x| ≤ C * x ^ (1 / 2 + ε)
-- LindelofHypothesis := ∀ ε > 0, ∃ C, ∀ t : ℝ, 1 ≤ |t| → ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε
theorem Piltz.lindelofIffPiltz : PiltzStatement.LindelofIffPiltz

theorem Piltz.piltz_of_lindelof : Piltz.Iface.PiltzOfLindelof      -- Lindelöf ⟹ Δ_k(x) ≪ x^(1/2+ε), all k ≥ 1
theorem Piltz.piltz_of_riemannHypothesis (hRH : RiemannHypothesis) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |Delta k x| ≤ C * x ^ (1 / 2 + ε)
theorem Piltz.piltz_sharp_of_riemannHypothesis (hRH : RiemannHypothesis) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
      |Delta k x| ≤ x ^ (1 / 2 : ℝ) * Real.exp (C * Real.log x / Real.log (Real.log x))
theorem Piltz.lindelofOfRH : Piltz.Iface.LindelofOfRH              -- RiemannHypothesis → LindelofHypothesis
theorem Piltz.littlewoodOfRH : Piltz.Iface.LittlewoodOfRH          -- RiemannHypothesis → Littlewood's bound
```

### The main term

The main term is defined as a circle integral, so the statements above do not depend on any formula for it.
That it is the main term of the literature is proved in `Piltz/Residue/` (`Poly.lean`, `Main.lean`), not in
`Piltz/Statement.lean`:

* `mainTerm k x = x · P(log x)` for x > 0, with P a real polynomial of degree k − 1 and leading coefficient
  1/(k−1)! (`Piltz.mainTermPoly`); the circle integral is real (`Piltz.mainTermReal`) and does not depend on the
  radius r ∈ (0, 1) of the circle;
* `mainTerm 1 x = x` and `mainTerm 2 x = x log x + (2γ − 1) x` (`Piltz.mainTermOne`, `Piltz.mainTermTwo`).

These reach the headline theorems in `Piltz/Main.lean`: `Piltz.statement_D` and `Piltz.statement_mainTerm`
(both `rfl`) identify the Mathlib-only definitions with the project's, and `piltz_divisor_problem_poly` and
`dirichlet_divisor_problem_half` state the bound with the polynomial.

For d_k (`Piltz/Sanity/Dk.lean`): `dk k n = (Nat.finMulAntidiag k n).card`, `dk 2 n = n.divisors.card`, the
Dirichlet series of `dk k` is ζ^k, `dk` is multiplicative, and `dk k (p^a) = C(a+k−1, k−1)`.

`piltz_mainTerm_unique`: any x·Q(log x), Q a real polynomial, that approximates D_k(x) with an error O(x^θ),
θ < 1, is the main term. This fact does not need RH (Theorem 12.2 gives a power saving unconditionally), but
Theorem 12.2 is not formalized here and the proof takes the power saving from RH; so `piltz_mainTerm_unique`
depends on the axiom, and `Piltz.mainTerm_unique_of_riemannHypothesis` has RH as a hypothesis.

## What is assumed

`Piltz.lindelof_iff_piltz` and the theorems with the hypothesis `hRH` assume nothing beyond Lean's three
standard axioms.

The other theorems use the one axiom of the project, in `Piltz/Upstream.lean`:

```lean
axiom riemannHypothesis : RiemannHypothesis     -- Mathlib's RiemannHypothesis
```

Its name and type are those of `theorem riemannHypothesis` in `grh/src/Main.lean` of
<https://github.com/lsernau/grh-lean> at commit `72fead10` (the Lean proof of RH and of GRH for Dirichlet
L-functions by Levent Alpöge, with Claude). That repository states that its proof depends on `propext`,
`Classical.choice` and `Quot.sound` only. We did not build or check it; here it is assumed.

Version difference: grh-lean is checked with Lean 4.35.0 and Mathlib `56a00585`; this project uses Lean 4.36.0
and Mathlib `fc4f59e5`. Mathlib's definition of `RiemannHypothesis` is the same text at both revisions, so the
axiom is the same statement; but grh-lean is not built at this project's revision, so the axiom cannot be
replaced by an import of it as it stands. To combine this project with a proof of `RiemannHypothesis`, use the
theorems with the hypothesis `hRH`, which do not depend on the axiom.

The Lean and Mathlib revisions of this project are those of AxiomMath/erh-totally-real (commit `c578e9b1`).
Nothing else is taken from that repository. Its own main theorems, on totally real and CM fields, assume three
published theorems as axioms (its `external.lean`: `averagedColmez`, Yuan–Zhang; `dasguptaKakde`,
Dasgupta–Kakde; `dkswDyadicUnits`, Dasgupta–Kakde–Silliman–Wang). None of the three is used or assumed here.

## Verification

Clean build of this tree on 2026-11-30 (fresh copy, no `.lake`; Mathlib's compiled files from its cache;
4 cores, 8 GiB):

    lake exe cache get && LEAN_NUM_THREADS=3 lake build

Result: `Build completed successfully (18500 jobs).`, exit code 0, about 8 minutes; warnings only (Mathlib's hint
about the module system, and one deprecated lemma name in `ZetaMoments/`). `Piltz.lean` ends with
`#print axioms` for the theorems above; the build printed:

    info: Piltz.lean:18:0: 'piltz_divisor_problem' depends on axioms: [propext, riemannHypothesis, Classical.choice, Quot.sound]
    info: Piltz.lean:19:0: 'piltz_divisor_problem_statement' depends on axioms: [propext, riemannHypothesis, Classical.choice, Quot.sound]
    info: Piltz.lean:20:0: 'piltz_divisor_problem_poly' depends on axioms: [propext, riemannHypothesis, Classical.choice, Quot.sound]
    info: Piltz.lean:21:0: 'dirichlet_divisor_problem_half' depends on axioms: [propext, riemannHypothesis, Classical.choice, Quot.sound]
    info: Piltz.lean:22:0: 'piltz_mainTerm_unique' depends on axioms: [propext, riemannHypothesis, Classical.choice, Quot.sound]
    info: Piltz.lean:23:0: 'piltz_divisor_problem_sharp' depends on axioms: [propext, riemannHypothesis, Classical.choice, Quot.sound]
    info: Piltz.lean:24:0: 'piltz_divisor_problem_sharp_statement' depends on axioms: [propext, riemannHypothesis, Classical.choice, Quot.sound]
    info: Piltz.lean:25:0: 'littlewood_bound' depends on axioms: [propext, riemannHypothesis, Classical.choice, Quot.sound]
    info: Piltz.lean:26:0: 'Piltz.lindelof_iff_piltz' depends on axioms: [propext, Classical.choice, Quot.sound]
    info: Piltz.lean:27:0: 'Piltz.lindelofIffPiltz' depends on axioms: [propext, Classical.choice, Quot.sound]
    info: Piltz.lean:28:0: 'Piltz.piltz_of_lindelof' depends on axioms: [propext, Classical.choice, Quot.sound]
    info: Piltz.lean:29:0: 'Piltz.piltz_of_riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
    info: Piltz.lean:30:0: 'Piltz.piltz_sharp_of_riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
    info: Piltz.lean:31:0: 'Piltz.littlewoodOfRH' depends on axioms: [propext, Classical.choice, Quot.sound]
    info: Piltz.lean:32:0: 'Piltz.lindelofOfRH' depends on axioms: [propext, Classical.choice, Quot.sound]
    info: Piltz.lean:33:0: 'PiltzStatement.sharp_imp_eps' depends on axioms: [propext, Classical.choice, Quot.sound]

The files under `ZetaMoments/` print the axioms of their own results as well (all
`[propext, Classical.choice, Quot.sound]`).

Also checked on this tree: the only `axiom` in the 125 Lean files is the one in `Piltz/Upstream.lean`; no
file contains `sorry`, `admit`, `native_decide`, `implemented_by`, `unsafe`, `opaque` or `extern`; the only
`set_option` is `maxHeartbeats 1600000`, twice (`Piltz/Converse/ThreeLines.lean`,
`Piltz/Lindelof/Hadamard.lean`). `lakefile.toml` sets `autoImplicit = false`.

## The proof

Smoothed Perron formula instead of the truncated one (no Perron error terms):

1. `Piltz/Perron`: A₁(x) = Σ_{n ≤ x} d_k(n)(x − n) = (1/2πi) ∫_{(2)} ζ(s)^k x^{s+1}/(s(s+1)) ds (Mellin
   inversion, absolutely convergent).
2. `Piltz/Strip`: Lindelöf on the critical line ⟹ ζ(s) ≪ |t|^ε in 1/2 ≤ Re s ≤ 2 (Phragmén–Lindelöf).
3. `Piltz/Shift`: the line is moved to Re s = 1/2; the residue at s = 1 appears as a circle integral.
4. `Piltz/Error`: the integral over Re s = 1/2 changes by O(x^{1/2+ε}) between x and x + 1.
5. `Piltz/MainDiff`: the residue of the smoothed integrand changes by the main term + O(x^{1/2}).
6. `Piltz/Assembly`: D_k(x) ≤ A₁(x+1) − A₁(x) ≤ D_k(x+1) (monotonicity) gives the theorem from Lindelöf.
7. `Piltz/Lindelof`: RH ⟹ Lindelöf (Borel–Carathéodory for log ζ and Hadamard's three-lines theorem; ported
   from anaxia-research/lindelof-rh).

Source: Titchmarsh, Theorem 13.4 (the direction Lindelöf ⟹ α_k ≤ 1/2) together with Theorem 14.2 (RH ⟹
Lindelöf, Littlewood).

The sharpening:

8. `Piltz/Littlewood`: RH ⟹ Littlewood's bound (Titchmarsh, Theorem 14.14 (A)), from Soundararajan's
   Proposition (arXiv:math/0612106) with λ = 1, x = (log T)², and Chebyshev's bound for Σ Λ(n)/(√n log n).
   The Proposition under RH is proved in the companion project zeta-moments; the files needed are in
   `ZetaMoments/`.
9. `Piltz/Sharp`: steps 4 and 6 redone with the Littlewood majorant instead of |t|^ε.

The sharpened theorem has no single source theorem: it is the Perron argument of Theorem 13.4 with the bound of
Theorem 14.14 (A) in place of the Lindelöf hypothesis.

The converse:

10. `Piltz/Converse`: from the Δ_k bounds, ζ(s)^k = s ∫₁^∞ D_k(x) x^{−s−1} dx continues to Re s > 1/2 with
    ζ(σ+it)^k ≪ |t| there, so ζ(σ+it) ≪ |t|^{1/k} for every k; three lines carry this to the critical line.

## Where the Lean differs from the book

None of this weakens the statements above.

* The main-term polynomial of degree k − 1 is written P or P_{k−1} here; Titchmarsh writes P_k.
* D_k(x) is the plain sum over n ≤ x (no half weight at integers x); the difference is O(x^ε).
* The main term is the real part of the circle integral; the integral is real for x > 0
  (`Piltz.mainTermReal`), so nothing is dropped.
* The bounds are stated as "there is C with |Δ_k(x)| ≤ C x^{1/2+ε} for all x ≥ 1" (x ≥ 3 for the sharpened
  bound); in the sharpened bound C depends on k.
* Only condition (13.4.1) of Theorem 13.4 is formalized.
* Soundararajan's Proposition is used in exponentiated form, for λ in a bounded range 0 < λ ≤ L with
  exp(−λ) ≤ λ + λ²/2 (the paper's λ ≥ λ₀), the constants depending on L.

## Layout

125 Lean files: 39 of this project (`Piltz.lean` and 38 under `Piltz/`, about 6,100 lines), 22 of zeta-moments
(about 3,000 lines), 62 of PrimeNumberTheoremAnd (about 15,200 lines), one from OpenAI's library and one from
Breakthrough-problems-3.

| Path | Content |
|---|---|
| `Piltz.lean` | root file; prints the axioms of the headline theorems during the build |
| `Piltz/Upstream.lean` | the one axiom |
| `Piltz/Statement.lean` | the statements in Mathlib terms only (definitions, no proofs) |
| `Piltz/Defs.lean`, `Piltz/Interfaces.lean`, `Piltz/Interfaces2.lean` | definitions; the statements of the pieces |
| `Piltz/Main.lean`, `Piltz/MainSharp.lean`, `Piltz/SharpImpEps.lean` | headline theorems |
| `Piltz/Residue`, `Piltz/Sanity` | the main term as x·P(log x); facts on d_k; uniqueness of the main term |
| `Piltz/{Perron,Strip,Shift,Error,MainDiff,Assembly,Lindelof,Littlewood,Sharp,Converse}` | the pieces of the proof |
| `OAI/`, `Vinogradov/`, `PrimeNumberTheoremAnd/`, `ZetaMoments/` | reused code (below) |

`piltz_divisor_problem`, `piltz_divisor_problem_poly`, `dirichlet_divisor_problem_half`,
`piltz_mainTerm_unique` and `Piltz.lindelof_iff_piltz` do not use `PrimeNumberTheoremAnd/` or `ZetaMoments/`;
only the sharpening and `littlewood_bound` do. The libraries `OAI`, `Vinogradov`, `PrimeNumberTheoremAnd`
and `ZetaMoments` have no root file: `lake build` (target `Piltz`) builds what is imported from them.

## Licence

Apache License 2.0, see `LICENSE` and `NOTICE`. Copyright 2026 Touko Ursin. The parts taken
from anaxia-research/lindelof-rh are under the MIT License (`LICENSES/MIT-lindelof-rh.txt`).

The only Lake dependency is Mathlib (Apache-2.0). Reused code, with commits and changes in `NOTICE` and in the
header of each file:

| What | Where here | Origin | Licence |
|---|---|---|---|
| RH ⟹ Lindelöf (a-priori bound for ζ, strip bound, three-lines argument) | `Piltz/Lindelof/{ZetaBound,Disk,Strip,Hadamard}.lean`; adapted parts of `Piltz/Strip/Apriori.lean` and `Piltz/Converse/ThreeLines.lean` | anaxia-research/lindelof-rh, commit `33c7ae7e` | MIT |
| Euler-product logarithm; one lemma of `Piltz/Lindelof/Disk.lean` | `Vinogradov/EulerLog.lean` | anaxia-research/Breakthrough-problems-3, commit `46b2f31c` | Apache-2.0 |
| Logarithmic control (Borel–Carathéodory for log L) | `OAI/NumberTheory/DirichletL/LogarithmicControl.lean` | OpenAI's Lean library (openai/math), one proof step changed | Apache-2.0 |
| Hadamard factorisation, Riemann's ξ, Stirling bounds, digamma series (62 files) | `PrimeNumberTheoremAnd/Mathlib/**` | AlexKontorovich/PrimeNumberTheoremAnd, commit `471f10c8`, unchanged | Apache-2.0 (`PrimeNumberTheoremAnd/LICENSE`) |
| Soundararajan's Proposition under RH (22 files) | `ZetaMoments/**` | companion project zeta-moments, unchanged | Apache-2.0 |
| The type of the axiom | `Piltz/Upstream.lean` | lsernau/grh-lean, commit `72fead10` | Apache-2.0 |

Everything else under `Piltz/` is new.
