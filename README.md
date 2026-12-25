# Local-Field $L^q$-Dimension Formulas, Bernoulli Convolutions, and the $\mathbb{Z}_p^\times$-Odometer versus $\mathbb{F}_Q[[t]]^\times$ Frobenius-Collapse Slicing Dichotomy

Companion research manuscript, **Lean 4.36.0** formalization (`LocalFieldLqSlicing`), and deterministic zero-random-seed Python verification suite for:

> **Ultrametric $L^q$-Dimension Formulas Without Tree Regularization, Local-Field Bernoulli Convolutions, and the $\mathbb{Z}_p^\times$-Odometer versus $\mathbb{F}_Q[[t]]^\times$ Frobenius-Collapse Slicing Dichotomy**

> **Verification Scope Note:** The companion **Lean 4.36.0** library machine-verifies the finite-ring algebraic, combinatorial, Fourier, and information-theoretic cores (Tier 1, `8,329` lines, `142` public theorems/lemmas, `57` `#print axioms` checks), while continuous local-field limits, Tao-Vu Asymmetric BSG, and ergodic/measure-theoretic passages are proved in `paper/main.tex` (Tier 2). See Table 1 of `paper/main.tex` for the full item-by-item verification boundary.

## Key Results

1. **Tree-Free $\mathbb{Z}_p$ $L^q$-Inverse Engine & Exact $L^q$-Dimensions (Theorem 1.1):** Eliminates tree regularization entirely via an exact four-line Jensen-Gibbs $L^q$-telescoping lemma paired directly with asymmetric BSG, zero-error multiscale entropy, a four-line $\mathbb{Z}/p^L\mathbb{Z}$ local Fourier spectral gap, and greedy disjoint interval covering, yielding $D_q(\mu) = \min(1, \sigma_q)$ for all $q \in (1, \infty)$ under exponential separation.
2. **Characteristic-$p$ $L^q$-PFR Inverse Theory & Polynomial-Digit Dichotomy (Theorem 1.2 & Proposition 1.3):** Establishes an ultrametric $L^q$-PFR inverse theorem (wired live to `teorth/pfr`), exact constant-$1$ $L^q$ graded-filtration contraction, a three-line pigeonhole-Hölder proof of $D_q(\mu) = \sigma_q$ for all $q > 1$ without exact overlaps over $\mathbb{F}_p[\lambda]_{\le B}^d$, and a sharp $(B+1)$ Markov-Pivot $L^2$ subspace-expansion and singularity ceiling $D_2(\mu) < 1$ whenever $\psi_{\min} > 0$.
3. **Local-Field Bernoulli Convolutions (Theorem 1.4):** Proves a $p$-adic Erdős-Kahane theorem ($\dim_{\mathrm{H}} = 0$), sharp $L^q(m_{\mathbb{Z}_p})$ densities whenever $\sigma_q > 1$ ($q \in [2, \infty)$) via Strassmann separation and $p$-adic martingale Hölder interpolation, sharp $p$-adic Pisot singularities, and characteristic-$p$ height-$1$ separable transversality $L^2$-density.
4. **$\mathbb{Z}_p^\times$-Odometer vs. $\mathbb{F}_Q[[t]]^\times$ Frobenius-Collapse Dichotomy (Proposition 1.5, Theorems 1.6-1.7, Proposition 1.8):** Proves empty exceptional sets for $L^q$-projections across all $q \in (1, \infty)$ without separation assumptions and uniform Furstenberg slicing for all $\theta \in \mathbb{Z}_p^\times$, $x \in \mathbb{Z}_p$ whenever $\log_p(u_1^b / u_2^a) \neq 0$, contrasted sharply with universal characteristic-$p$ Frobenius collapse ($\dim_{\mathrm{B}}(\overline{\Gamma}) = 0$), the explicit infinite-order counterexample $u = 1 + t^2$ on $\mathbb{F}_Q[[t^2]]$, and the non-commutative affine orbit valuation dichotomy $1/v_t(u - 1)$.

## Repository Layout

- `paper/main.tex` — Complete pure-ASCII AMS-LaTeX manuscript (`2,618` lines, 40 primary-source verified references, Table 1 Honest Verification Boundary with explicit scope disclosures, Table 2 Deterministic Controls C1-C10).
- `paper/local_field_lq_furstenberg_slicing.md` — Synchronized Markdown companion overview.
- `lean/` — Lean 4.36.0 + Mathlib (`fc4f59e5`) + `teorth/pfr` (`54dc86a9`) library (`8,329` lines across 7 files, `142` public theorems/lemmas, `60` public definitions, `57` substantive `#print axioms` checks, `0` errors, `0` warnings, `0` `sorry`):
  - `lean/LocalFieldLqSlicing/UltrametricRenyi.lean` (`1,692` lines)
  - `lean/LocalFieldLqSlicing/ZModLocalFourierKVM.lean` (`1,639` lines)
  - `lean/LocalFieldLqSlicing/CharpLqPFRAndPolyDigits.lean` (`1,298` lines)
  - `lean/LocalFieldLqSlicing/PadicErdosKahaneAndPisot.lean` (`1,299` lines)
  - `lean/LocalFieldLqSlicing/PadicOdometerAndSlicing.lean` (`969` lines)
  - `lean/LocalFieldLqSlicing/CharpFrobeniusAndAffine.lean` (`1,342` lines)
  - `lean/LocalFieldLqSlicing.lean` (`90` lines, root aggregator & `#print axioms` audit)
- `scripts/verify_local_field_lq_slicing.py` — Deterministic zero-random-seed Python dual-litmus suite (`C1`-`C10`, runtime `0.38 s`).
- `scripts/verify_lean_audit.py` — Automated full-repository audit (Lean banned-token scan, live `lake build`, `#print axioms` audit, pure-ASCII & closure LaTeX check, Markdown hygiene check, privacy scan).
- `.github/workflows/ci.yml` — Dual-job GitHub Actions CI verifying Python numerics, manuscript/audit checks, and fresh-runner Lean 4.36.0 build & axiom audit.

## Reproducibility & Verification

### 1. Deterministic Numerical Controls (Python 3.10+ with NumPy)

```bash
pip install numpy
python scripts/verify_local_field_lq_slicing.py
```

Expected final line: `ALL_10_DUAL_LITMUS_CONTROLS_PASSED`.

### 2. Lean 4.36.0 Build & Axiom Verification

Requires `elan` (Lean toolchain `leanprover/lean4:v4.36.0`).

```bash
cd lean
lake exe cache get
lake build LocalFieldLqSlicing
lake env lean LocalFieldLqSlicing.lean
```

All 57 substantive flagship `#print axioms` checks must report strictly within `{propext, Classical.choice, Quot.sound}` with zero errors and zero warnings.

### 3. Automated Full-Repository Audit

```bash
python scripts/verify_lean_audit.py
```

## Authorship & AI Transparency

Developed by Weibin Fu with AI-assisted mathematical drafting, Lean 4 formalization, and deterministic numerical verification under human mathematical direction, review, and stewardship. See Table 1 of `paper/main.tex` for the explicit item-by-item separation between Tier 1 (Lean 4 machine-verified) and Tier 2 (paper-verified analytic/literature) components.

## License

Released under the [MIT License](LICENSE).
