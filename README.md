# Tree-Free Higher-Dimensional Local-Field $L^q$-Inverse Theory, Galois-Non-Conjugate $K/\mathbb{Q}_p$ Slicing, and the Positive-Characteristic Breakdown of Shmerkin's Paradigm

Companion repository (`v5.0.0`) containing **two focused, self-contained pure-ASCII AMS-LaTeX submission manuscripts** (plus the unified `v3.0.0` archival monograph `paper/main.tex`), the machine-verified **Lean 4.36.0** formalization library `LocalFieldLqSlicing` (`16` files, `14,851` lines, `228` public theorems/lemmas, `93` public definitions, `118` substantive `#print axioms` checks), and the deterministic zero-random-seed Python finite-ring verification suite (`C1`-`C31`).

> **Scope & Verification Boundary Note**: The Lean 4.36.0 library (`16` files, `14,851` lines, `228` public theorems/lemmas, `93` public definitions, `118` substantive `#print axioms` checks strictly within `{propext, Classical.choice, Quot.sound}`, zero `sorry`, zero warnings, `autoImplicit = false`) machine-verifies the **Tier 1** algebraic, combinatorial, finite-ring information-theoretic, and genuine Mathlib `PadicInt` topological & Diophantine helpers/engines. All **Tier 2** analytic, martingale, measure-theoretic, and limiting passages are proved rigorously on paper and itemized explicitly in Table 1 of each manuscript.

## Focused Standalone Manuscripts (`v5.0.0`)

### 1. Flagship Paper II (Characteristic-$0$ All-Degree $K/\mathbb{Q}_p$ Engine & Zero-Separation Slicing): [`paper/paper2_padic_zero_sep_slicing.tex`](paper/paper2_padic_zero_sep_slicing.tex)
**Title**: *Tree-Free Higher-Dimensional $L^q$-Inverse Theory, Galois-Non-Conjugate Projections, and Zero-Separation Furstenberg Slicing over Arbitrary Finite Extensions $K/\mathbb{Q}_p$* (`23` primary-source verified references).

- **Tree-Free Nakayama-SNF $d$-Dimensional Ultrametric $L^q$-Inverse Theorem (`thm:kqp-lq-inverse`)**: Self-contained $d$-dimensional $L^q$-inverse theorem on $(\mathbb{Z}/p^{k L_0}\mathbb{Z})^d$ ($d \ge 1$) via elementary $L$-fold Nakayama bases, 5-line Fourier-TV + Fannes-Audenaert + KVM cancellation, exact Smith Normal Form transition-block counting ($\le d$ non-free blocks), exact filtration conditioning, and 4-line global Quotient-Fiber Jensen-Gibbs telescoping — eliminating Euclidean tree regularization, approximate subspaces, and Freiman black boxes.
- **All-Degree $d \ge 2$ Galois-Non-Conjugate Zero-Separation & Zero-Unsaturation Projections and Pointwise Furstenberg Slicing (`thm:kqp-galois-slicing`)**: Under canonical uniformizer-invariant Iwasawa Galois non-conjugacy `(GNC)` ($\mathbb{Q}_p(\log_p^{\mathrm{Iw}}(\lambda_1)) = \mathbb{Q}_p(\log_p^{\mathrm{Iw}}(\lambda_2)) = K$, distinct minimal polynomials of $\log_p^{\mathrm{Iw}}(\lambda_i)/v_p(\lambda_i)$), proves codimension-$k$ projections $D_q(\pi_{K/V}(\mu_A * S_\theta \mu_B)) = \min(k/d, D_q(\mu_A) + D_q(\mu_B))$ for all $q \in (1, \infty)$, $k \in \{1, \dots, d\}$, $V \in \operatorname{Gr}(d-k, K)$, and $\theta \in \mathcal{O}_K^\times$ — removing **both** separation and Corso-Shmerkin's $q$-unsaturation hypothesis across every degree $d \ge 2$ — alongside single-measure $D_q(\mu) = \min(1, \tau_q)$ under exponential separation and uniform pointwise Furstenberg slicing for weak-Ahlfors/OSC attractors and compact base-$\lambda$ subshifts.
- **Commensurable-Phase Extension & Three-Part Sharpness/Method-Obstruction Atlas (`thm:kqp-commensurable-sharpness`)**: Extends `thm:kqp-galois-slicing`(a) to commensurable-phase varying-valuation IFSs in all degrees $d \ge 2$ via quasi-subadditive Sturman-Stark semi-uniformity, paired with the ramified $e_K = 2$ Eisenstein $\varpi^2 + 6\varpi - 3 = 0$ kill-example ($K = \mathbb{Q}_3(\sqrt{3})$, $\mu_{3^\infty}(K)=\{1\}$), the $d = 2$ Norm-$1$ torus non-product/Vandermonde obstruction, and the $d = 4$ biquadratic subfield-product trap.
- **Universal $q = 1$ Non-Homogeneous $K/\mathbb{Q}_p$ Projections, Subfield-Trap Phase Transitions, and $\mathbb{Z}_p$ Zero-Separation Diophantine Slicing (`thm:A1`, `thm:B-nonhom-q1`, `prop:B-phase`, `thm:B-diophantine`)**: Complete $q=1$ theory over every $K/\mathbb{Q}_p$, $p=101$ and $\mathbb{Q}_3(\sqrt{2})$ $q=1$ vs. $q>1$ phase transitions, and zero-separation irrational-direction $\mathbb{Z}_p$ $L^q$-projections (complete algebraic iff via Yu 2007, unconditional $\mathbb{Q}$-rank $\le 2$ super-Liouville theorem, sharp rank-$3$ interleaved-Liouville barrier).

### 2. Flagship Paper I (Characteristic-$p$ Paradigm Breakdown & Exact Height-$1$ Regularity): [`paper/paper1_charp_lq_flagship.tex`](paper/paper1_charp_lq_flagship.tex)
**Title**: *Failure of Shmerkin's $L^q$-Paradigm in Positive Characteristic: Asymmetric $L^q$-PFR, Rank-$1$ Disproofs, Positive-Dimension Exceptional Sets, and Full-$\mathrm{SL}_2$ Non-Commutative Dichotomies* (`31` primary-source verified references).

- **Asymmetric $L^q$-PFR, Rank-$1$ $q=1$ Exact Dimension, and Complete Rank-$1$ ($\mathbb{F}_p[[t]]$) $L^q$-Disproof (`thm:A2`, `prop:A2poly`, `prop:charp-q1-rank1`, `thm:A2-nonclosure`, `thm:A2-rank1-disproof`)**: Quotient Jensen-Gibbs bridge from `teorth/pfr`, minimal 3-map degree-2 Artin-Schreier counterexample, universal all-$(p, \lambda, q)$ Hensel-algebraic and DVR Smith Normal Form strictly $L^1$-AC counterexamples, and uniform-weight ($p_0 = 0$) counterexamples with $\sigma_q \to \infty$.
- **Uniformizer Height-$1$ Compositional-Inversion Isometry, $\dim_{\mathrm{H}} \to 1$ Exceptional Sets, and Exact Toeplitz Fourier-Moment Factorization (`thm:C`, `prop:height1-toeplitz-moments`)**: Exact all-$s$ lower-triangular Toeplitz moment identity on $U_1^*$ yielding sharp Peres-Schlag $L^2$ bounds $\le 2 - \sigma_2$, all-$q < \infty$ $L^q$-density and $C^\alpha$-Hölder continuous density bounds, and $\dim_{\mathrm{H}}(\{\dim_{\mathrm{F}}(\mu_\lambda) = 0\}) = 0$ via a closed-form Legendre rate function.
- **Full-$\mathrm{SL}_2(\mathbb{F}_p[[t]])$ All-Prime Disproof Matching Universal Kaufman & Falconer Bounds (`thm:D`, `prop:sl2-kaufman-falconer-matching`)**: Equal-weight SSC measures generating all of $\mathrm{SL}_2(\mathbb{F}_p[[t]])$ ($p \ge 2$, including exact char-$2$ commutator shift $[D_t, I + t^m E] = I + t^{m+2} E$) with $E_1(\eta) = \emptyset$, upgraded via $\mathbb{F}_p[[t^k]]$-submodules $V_a \cdot R_k \subseteq V_a$ to match both Kaufman and Falconer $L^2$ upper bounds to within $1/k$ (reaching $1 - 1/k \to 1$ at fixed $p \ge 2$).
- **Frobenius Collapse, Arbitrary-Gap Upper-Triangular Dichotomy, and Exact-Haar-Mixing $L^2$ Lower Bound / Counterexample (`prop:C`, `prop:C-sft`, `thm:E`, `prop:arbitrary-gap-uppertri`, `prop:exact-haar-lq-threshold`)**: Exact Fourier iff for $N$-step Haar mixing at arbitrary $\Delta \ge 1$, unconditional $\frac{2\Delta}{2\Delta + e_1}$ $L^2$ lower bound, and $\Delta < \frac{q-1}{q} e_1$ equal-weight SSC counterexample.

### 3. Unified Archival Monograph (`v3.0.0`): [`paper/main.tex`](paper/main.tex)
Preserves the unified `v3.0.0` monograph (`5,354` lines, `46` references, including local-field Bernoulli convolutions `thm:A3`).

## Repository Layout

- `paper/paper2_padic_zero_sep_slicing.tex` — Standalone Paper II (all-degree $K/\mathbb{Q}_p$ $L^q$-inverse & slicing flagship, pure-ASCII AMS-LaTeX, `23` references).
- `paper/paper1_charp_lq_flagship.tex` — Standalone Paper I (characteristic-$p$ flagship + Toeplitz/submodule upgrades, pure-ASCII AMS-LaTeX, `31` references).
- `paper/main.tex` — Unified `v3.0.0` archival monograph (`5,354` lines, pure-ASCII AMS-LaTeX, `46` references).
- `paper/local_field_lq_furstenberg_slicing.md` — Synchronized Markdown companion summary.
- `lean/LocalFieldLqSlicing.lean` — Root entry module executing `118` substantive `#print axioms` checks (`177` lines).
- `lean/LocalFieldLqSlicing/` — Fifteen verified Lean 4.36.0 modules (`mathlib4` + `teorth/pfr`, `14,674` lines, `228` public theorems/lemmas, `93` public definitions), including v5.0 modules:
  - `V5HigherDimLqInverse.lean` (`543` lines, `5` non-vacuous analytic/combinatorial helpers: elementary $L$-fold Nakayama $p^L$-torsion iteration, pair-collision coset-concentration averaging, interval transition-block pigeonhole $\le d$, exact finite-map Quotient-Fiber Jensen-Gibbs for $q > 1$, and all-$q$ near/far power inequality)
  - `V5CharpToeplitzAndSubmodule.lean` (`682` lines, `12` theorems/lemmas: `toeplitzMap_apply` specification guard, anti-triangular Toeplitz bijection, exact all-$s$ finite-field Toeplitz Fourier-moment factorization, subcritical $V_a \cdot R_k \subseteq V_a$ and supercritical $V_b \cdot V_a \subseteq V_{a+b-1}$ submodule closures with cardinality guards $|R_k|=p^M, |V_a|=p^{aM}$, exact finite-ring Haar-average $L^2$ projection identity, and discrete Kaufman linear-congruence bound $\le p^j$)
  - Plus the 13 foundational v1-v4 modules (`UltrametricRenyi.lean`, `ZModLocalFourierKVM.lean`, `CharpLqPFRAndPolyDigits.lean`, `PadicErdosKahaneAndPisot.lean`, `PadicOdometerAndSlicing.lean`, `CharpFrobeniusAndAffine.lean`, `V2QuotientJensenAndCharpNonClosure.lean`, `V2NonHomogeneousAndPadicIntBridge.lean`, `V2CharpSFTAndUpperTriangular.lean`, `V3Rank1CharpDisproof.lean`, `V3DiophantineNonHomogSlicing.lean`, `V4CharpFlagship.lean`, `V4PadicZeroSepProjection.lean`).
- `scripts/verify_local_field_lq_slicing.py` — Deterministic zero-random-seed Python 3.10+ (`numpy`) dual-litmus suite (`C1`-`C31`, runtime about `1.4 s`).
- `scripts/verify_lean_audit.py` — Automated Lean static/live build, `118`-theorem `#print axioms`, all-`.tex` LaTeX, Markdown, and privacy audit script.
- `.github/workflows/ci.yml` — Dual-job Cloud CI workflow (Python audit + `C1`-`C31` numerics; fresh-runner Lean 4.36.0 build + `118` `#print axioms` checks).

## Quick Verification

```bash
# 1. Deterministic finite-ring dual-litmus controls C1-C31 (Python 3.10+ with numpy)
python scripts/verify_local_field_lq_slicing.py

# 2. Full static + live Lean 4.36.0 build and 118-theorem #print axioms audit
python scripts/verify_lean_audit.py
```

## Authorship & AI Transparency

Developed by Weibin Fu (`FWB1997`, ORCID `0009-0007-9713-4257`) with AI-assisted mathematical drafting, Lean 4.36.0 formalization, and deterministic numerical verification under human mathematical direction, audit protocol enforcement, and release stewardship. Machine verification of Tier 1 cores is provided by the Lean 4.36.0 kernel and automated GitHub Actions CI; Tier 2 analytic and limiting arguments are audited explicitly in Table 1 of each manuscript.

## License

Released under the [MIT License](LICENSE).
