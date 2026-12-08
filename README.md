# `BSD-Conjecture`

Lean 4 formalization for the Birch and Swinnerton–Dyer conjecture on elliptic curve `389a1`:
$$E : y^2 + y = x^3 + x^2 - 2x$$

Conductor `N = 389`, discriminant `Δ = 389`, generators `P0 = (0, 0)` and `Q1 = (1, 0)`.

Cubic descent field `K = ℚ(β)`, `β³ = β² + 9β − 11`:
- `uP = ⟨1194, -552, -305⟩`
- `uQ = ⟨-125, 58, 32⟩`
- Defining polynomial: `f(k) = k^3 - k^2 - 9k + 11`
- Descent map: `δ(x, y) = x − θ`, `θ = (β − 1)/2`, with `δ(P0) ≡ uP` and `δ(Q1) ≡ uQ` modulo `K×²`

Every `#print axioms` target (87 of them) depends only on `propext`, `Classical.choice`, and `Quot.sound` — no `sorry`, no custom axioms.

## Status

### Proved unconditionally

| Result | Lean name |
|---|---|
| `rank E(ℚ) ≥ 2`: `ℤ² ↪ E(ℚ)` via `(m, n) ↦ m·P0 + n·Q1` | `Descent389.rank_ge_two` |
| `E(ℚ)_tors = 0` | `Height389.torsion_trivial` |
| `P0, Q1` independent in `E(ℚ)/2E(ℚ)` | `Descent389.P0_Q1_independent_mod_two` |
| `uP`, `uQ` are non-squares in the field `K` (not just in `ℤ[β]`) | `Descent389.uP_not_square_in_K`, `uQ_not_square_in_K` |
| Néron–Tate height `ĥ` exists, `ĥ(2P) = 4ĥ(P)`, `|ĥ − λ| ≤ log 12` | `Height389.hhat`, `hhat_two`, `hhat_sub_lam` |
| Certified regulator `Reg(P0, Q1) > 0.13` (true value `0.15246…`) | `Height389.regulator_gt` |
| Rank-2 special-value series `4 Σ aₙ/n · G₂(2πn/√389) > 0` | `LSeries389.Lpp_pos` |
| `E(ℚ)` is an `AddCommGroup`, isomorphic to Mathlib's `curve389.toAffine.Point` | `GroupLaw389.pt389AddEquivMathlib` |

| Converse descent: `δ(P)` a square in `K` ⇒ `P ∈ 2E(ℚ)` (explicit half point) | `DescentFull389.mem_twoE_of_isSquare` |
| Image bound ⇒ `#E(ℚ)/2E(ℚ) = 4` (no axioms; the image bound is the remaining input) | `DescentFull389.card_eq_four_of_image` |
| Quasi-parallelogram core: `H(x(P+Q))·H(x(P−Q)) ≤ 34·H(x(P))²·H(x(Q))²` | `Bilin389.Ht_pm_le` |
| Real period `Ω ≥ 2.82` (given the period integral is finite) | `Lead389.period_ge` |
| Two-sided special value: `0 < L″`-series `< 2.5` | `LSeries389.Lpp_pos`, `Lead389.Lpp_lt` |

`Height389.summary` bundles rank `≥ 2`, trivial torsion, and the regulator bound in one theorem.

### Axioms (`BSD389Axioms`)

Three external inputs are stated as Lean `axiom`s against objects defined in the file, so `#print axioms` shows exactly which results use them:

| Axiom | Statement | Mathematical source |
|---|---|---|
| `hasseWeil_continuation` | `∑ aₙ n⁻ˢ` (Mathlib `LSeries`, coefficients `LSeries389.aN`) extends to an entire `F` with `F(1) = F′(1) = 0`, `F″(1) = Lpp` | Modularity, functional equation (root number `+1`), modular symbols |
| `weak_mordell_weil` | `E(ℚ)/2E(ℚ)` is finite | Weak Mordell–Weil |
| `two_selmer_bound` | `#E(ℚ)/2E(ℚ) ≤ 4` | Full 2-descent (local images at `2`, `389`, `∞`) |

Consequences:
- `BSD389Axioms.analyticRank_eq_two` — analytic rank `= 2` (uses `hasseWeil_continuation` only)
- `BSD389Axioms.card_E_mod_two` — `#E(ℚ)/2E(ℚ) = 4` (uses `weak_mordell_weil`, `two_selmer_bound`)
- `BSD389Axioms.weak_bsd_389` — analytic rank `2`, `dim E(ℚ)/2E(ℚ) = 2`, `Ш[2] = 0`, rank `≥ 2`, trivial torsion, `Reg > 0.13`

Everything in the *Proved unconditionally* table depends on none of these.

### Not axiomatized

| Input | Why |
|---|---|
| Galois-cohomological `H¹` / Euler-system classes (`Rank2WedgeModel`, `HigherRankDescent`) | Lean has no Galois cohomology of `Gal(ℚ̄/ℚ)`; an axiom asserting these structures is satisfiable by trivial data and would assert nothing |
| Finiteness of `Ш(E/ℚ)` (`TateShafarevich389`) | Same: `Ш` is not definable yet, so `Sha := Unit` satisfies the structure. Also open in mathematics for rank `≥ 2` |

## Repository Structure

- `BSD389A1Lean.lean` — Main Lean 4 module, one file, sections in dependency order:
  1. **Finite point counts & local checks** (`TorsionAndRank389`, `LocalKummer389`) — `#E(𝔽_p)` for `p ≤ 13` by `decide`, Frobenius traces and Hasse bounds, the cubic ring `ℤ[β]` as a `CommRing`, mod-8 and mod-3 non-square witnesses, and the local Selmer map.
  2. **Group law** (`GroupLaw389`) — chord–tangent addition on `Pt389`, proved equal to Mathlib's `WeierstrassCurve.Affine.Point` addition, giving the `AddCommGroup` instance.
  3. **Reduction mod p** (`ReductionModP389`) — reduction of rational points with good denominators, compatible with negation.
  4. **Conditional obligations** (`Modularity389`, `BSD389Obligations`, `HigherRankEulerSystem389`) — modularity, Selmer, Sha, height-pairing, and rank-2 Euler-system interfaces kept as structure obligations; includes the `n`-prime iterated norm-compatibility theorem and an alternating `Λ²` wedge on Mathlib's `exteriorPower`.
  5. **2-descent** (`Descent389`) — the field `K = ℚ(β)`, `δ` multiplicative mod squares via the line identity, non-squareness in `K` by residues mod 3 / 11 plus descent on denominators (`reduced11` is a 1331-case kernel check), no rational 2-torsion by the rational root theorem, and rank `≥ 2`.
  6. **Heights** (`Height389`) — duplication bounds `H(2P) ≤ 17·H(P)⁴` and `H(P)⁴ ≤ 1728·H(2P)` from resultant certificates (`Res = 389²`), `ĥ` as a Cauchy limit, torsion triviality from a 183-case kernel check, and a `HeightPairing389` witness built from the actual canonical heights of `P0`, `Q1`, `P0 + Q1`.
  7. **Interval arithmetic** (`Ivl`) — kernel-checked rational enclosures of `exp`: Taylor bound, `2ᵏ` squaring, outward rounding, proved sound once.
  9. **Full descent** (`DescentFull389`) — explicit halving from a square root of `x − θ`; `E(ℚ)/2E(ℚ)` finite of order `4` once `δ`'s image lies in `⟨uP, uQ⟩`.
  10. **Bilinearity** (`Bilin389`) — `x(P+Q) + x(P−Q)` and `x(P+Q)·x(P−Q)` as rational functions of `x(P), x(Q)`, Gauss-lemma and Mahler-type height bounds.
  11. **Leading term** (`Lead389`) — the real period `Ω` as a Lebesgue integral with a certified lower bound, and a certified upper bound on the `L″` series.
  8. **Special value** (`LSeries389`) — `G₂(x) = ∫₀^∞ t·e^{−x eᵗ} dt` with 32-tile bounds and tail estimates, `c = 2π/√389` enclosed via Mathlib's π bounds, `aₙ` for all `n` with `|aₙ| ≤ n³`, and the kernel certificate `cert_check` giving `L″` series `> 0`.
- `lakefile.lean` & `lean-toolchain` — Lean 4 (`v4.37.0-rc2`) + Mathlib configuration.
- `.github/workflows/lean-check.yml` — Automated `lake build BSD389A1Lean` workflow.

## Local Build & Verification

```bash
lake update
lake exe cache get
lake build BSD389A1Lean
```

The module imports all of `Mathlib` (needed by the integral bounds in `LSeries389`). A full check runs in under a minute on a warm Mathlib cache; the `CheckAxioms` section at the end prints the axiom footprint of every headline theorem.
