# Ultrametric $L^q$-Dimension Formulas Without Tree Regularization, Local-Field Bernoulli Convolutions, and the $\mathbb{Z}_p^\times$-Odometer versus $\mathbb{F}_Q[[t]]^\times$ Frobenius-Collapse Slicing Dichotomy

**Author:** Weibin Fu (with AI-assisted mathematical drafting, Lean 4 formalization, and deterministic numerical verification under human mathematical direction and stewardship)

**MSC 2020:** 28A80, 11S80, 37A44, 11B30, 11K55, 68V20

---

## Abstract

We establish a sharp algebraic-ergodic dichotomy between characteristic $0$ ($K = \mathbb{Q}_p$) and characteristic $p$ ($K = \mathbb{F}_Q((t))$, $Q = p^f$) governing $L^q$-dimensions of self-similar measures, local-field Bernoulli convolutions, $L^q$-projections, and Furstenberg slicing. Over $\mathbb{Z}_p$, eliminating tree regularization entirely via an exact four-line Jensen-Gibbs $L^q$-telescoping inequality coupled directly to asymmetric Balog-Szemerédi-Gowers, zero-error multiscale entropy, a four-line $\mathbb{Z}/p^L\mathbb{Z}$ local Fourier spectral gap, and greedy disjoint interval covering yields an acyclic tree-free $L^q$-inverse theorem (Theorem 1.1(a)) and the exact $L^q$-dimension formula $D_q(\mu) = \min(1, \sigma_q)$ for all $q \in (1, \infty)$ under exponential separation (Theorem 1.1(b)). Combining this engine with a $p$-adic Erdős-Kahane theorem, Strassmann Newton-polygon separation, and exact $p$-adic martingale Hölder interpolation yields sharp $L^q(m_{\mathbb{Z}_p})$ densities whenever $\sigma_q > 1$ ($q \in [2, \infty)$) outside a parameter set of Hausdorff dimension $0$, contrasting sharply with $p$-adic Pisot singularities (Theorem 1.4).

In characteristic $p$, we prove an ultrametric $L^q$-PFR inverse theorem and exact constant-$1$ $L^q$ graded-filtration contraction (Theorem 1.2), and completely resolve finite-degree polynomial-digit measures over $\mathbb{F}_p[\lambda]_{\le B}^d$ (Proposition 1.3): without exact overlaps, linear-kernel pigeonhole and Hölder yield $D_q(\mu) = \sigma_q$ for all $q \in (1, \infty)$; whenever the single-digit Fourier mask satisfies $\psi_{\min} > 0$, a sharp $(B+1)$ Markov-Pivot $L^2$ subspace expansion forces $D_2(\mu) \le 1 - \log_Q(1 + (p-1)\psi_{\min}^{B+1})/((B+1)e) < 1$ for every $\lambda \in t\mathcal{O}_K \setminus \{0\}$.

Finally, because $|\mathbb{Q}_p^\times|_p = p^{\mathbb{Z}}$ has rank $1$, transversality of homogeneous contractions $\lambda_1 = p^a u_1, \lambda_2 = p^b u_2$ on $\mathbb{Z}_p$ is governed by the unit-group rotation $u = u_1^b / u_2^a \in \mathbb{Z}_p^\times$. When $\log_p(u) \neq 0$, $G = \overline{\langle u \rangle}$ is a compact open subgroup of $\mathbb{Z}_p^\times$ (Proposition 1.5), giving empty exceptional sets for $L^q$-projections across all $q \in (1, \infty)$ without separation assumptions (Theorem 1.6(b)) and uniform Furstenberg slicing $\dim_{\mathrm{H}}(A \cap (\theta B + x)) \le \overline{\dim}_{\mathrm{B}}(A \cap (\theta B + x)) \le \max(0, \dim_{\mathrm{H}}(A) + \dim_{\mathrm{H}}(B) - 1)$ for all $\theta \in \mathbb{Z}_p^\times$ and $x \in \mathbb{Z}_p$ (Theorem 1.7). In $\mathbb{F}_Q[[t]]^\times$, Frobenius collapse forces $\dim_{\mathrm{B}}(\overline{\Gamma}) = 0$ for every finitely generated $\Gamma \le \mathcal{O}_K^\times$, an explicit infinite-order non-root-of-unity counterexample $u = 1 + t^2$ with $A = B = \mathbb{F}_Q[[t^2]]$ refutes the characteristic-$0$ slicing criterion, and non-commutative upper-triangular shear-scaling recovers orbit dimension $1/v_t(u - 1)$ with exact $m$-step Haar mixing if and only if $v_t(u - 1) = 1$ (Proposition 1.8).

The finite-scale algebraic, combinatorial, Fourier, and information-theoretic cores are machine-verified in Lean 4.36.0 (`LocalFieldLqSlicing`, 8,329 lines across 7 files, 142 public theorems/lemmas, zero `sorry`, 57 substantive `#print axioms` checks strictly within `{propext, Classical.choice, Quot.sound}`), complemented by a deterministic zero-random-seed dual-litmus Python verification suite (C1-C10).

---

## 1. Main Theorems Overview

Let $K$ be a non-Archimedean local field with ring of integers $\mathcal{O}_K$, uniformizer $\pi$, residue field $\mathbb{F}_Q$ ($Q = p^f$), quotient rings $R_m := \mathcal{O}_K / \pi^m \mathcal{O}_K$, truncation maps $\rho_m : \mathcal{O}_K \to R_m$, and base-$Q$ Rényi $L^q$-entropy $H_q(\mu; \mathcal{D}_m) := \frac{1}{1-q} \log_Q \sum_{x \in R_m} \mu^{(m)}(x)^q$.

### Theorem 1.1 (Tree-Free $\mathbb{Z}_p$ $L^q$-Inverse Theorem and Exact $L^q$-Dimensions)
- **(a) Tree-Free Ultrametric $L^q$-Inverse Theorem:** For any prime $p \ge 2$, $q \in (1, \infty)$, integer divisor $e \ge 1$, and $\varepsilon \in (0, 1/4)$, there exists $L_{\min} = L_{\min}(p, e, \varepsilon) \ge 1$ such that for every integer $L_0 \ge L_{\min}$ with $e \mid L_0$, there exist $\delta = \delta(p, q, \varepsilon, L_0) > 0$ and $k_0 = k_0(p, q, \varepsilon, L_0) \ge 1$ (strictly forward acyclic parameter chain, zero tree regularization) such that whenever $k \ge k_0$ and $\|\mu * \nu\|_q^q \ge p^{-\delta k L_0} \|\mu\|_q^q$ on $\mathbb{Z}/p^{k L_0}\mathbb{Z}$, there exist factor-$2$ level sets $A_1 \subseteq \operatorname{supp}(\mu)$, $B_1 \subseteq \operatorname{supp}(\nu)$, a deterministic point $y^* \in B_1$, and scale set $S = S(y^*) \subseteq \{0, \dots, k - 1\}$ satisfying:
  1. $\|\mu|_{A_1}\|_q^q \ge p^{-\varepsilon k L_0} \|\mu\|_q^q$ and $\nu(B_1) \ge p^{-\varepsilon k L_0}$;
  2. $|S|/k \ge (\log_p |B_1|)/(k L_0) - 2\varepsilon \ge H_q(\nu; \mathcal{D}_{k L_0})/(k L_0) - (\frac{q}{q-1} + 2)\varepsilon$;
  3. $\frac{1}{k} \sum_{s \in S} \mathbb{E}_{x \sim u_{A_1}^{(s)}}[H_1(u_{A_1}^{x, s L_0, L_0})] \ge (|S|/k - 2\varepsilon) L_0$.
- **(b)(i) Four-Line Jensen-Gibbs $L^q$-Telescoping Lemma:** For any probability measure $\mu$ on $R_{k L_0}$, factor-$2$ level set $A_1$, and $S \subseteq \{0, \dots, k-1\}$, with $M_s := \max_x \|(\mu^x)^{(L_0)}\|_q^q$,
  $$\log_p(2^{-q} \|\mu|_{A_1}\|_q^q) \le \sum_{s \notin S} \log_p(M_s) - (q - 1) \sum_{s \in S} \mathbb{E}_{x \sim u_{A_1}^{(s)}}[H_1(u_{A_1}^{x, s L_0, L_0})].$$
- **(b)(ii) Exact $L^q$-Dimension Formula:** Every homogeneous self-similar measure $\mu$ on $\mathbb{Z}_p$ exponentially separated along an infinite subsequence satisfies $D_q(\mu) = \min(1, \sigma_q)$ for every $q \in (1, \infty)$.

### Theorem 1.2 (Characteristic-$p$ $L^q$-PFR Inverse Theorem & Graded Contraction)
Over $K = \mathbb{F}_Q((t))$, let $\lambda \in t \mathcal{O}_K \setminus \{0\}$ ($e = v_t(\lambda) \ge 1$), $L := \overline{\mathbb{F}_p(\lambda)} \cong \mathbb{F}_p((\lambda))$ ($f_L = 1$), $d := [K : L] = ef$, and $R_m := \mathcal{O}_K / \lambda^m \mathcal{O}_K \cong (\mathbb{F}_p^d)^m$ ($|R_m| = Q^{em} = p^{dm}$).
- **(a)** Any $L^q$-non-flattening pair $(\mu, \nu)$ on $R_m$ produces factor-$2$ level set $A$, $B \subseteq y_0 + H$, and an $\mathbb{F}_p$-subspace $H \le R_m$ with $H_1(u_A + U_H) - H_1(u_A) \le \varepsilon e m$ and $\|\mu * U_H\|_q^q \ge Q^{-O_q(\varepsilon) e m} \|\mu\|_q^q$ via bounded-torsion entropy PFR.
- **(b)** For every $q \in [1, \infty]$ and every $\mathbb{F}_p$-subspace $H \le R_{NK}$ with graded slices $H_j$, exact constant-$1$ contraction holds:
  $$H_q(\mu^{(NK)} * U_H) \ge \sum_{j=0}^{N-1} H_q(\mu^{(K)} * U_{H_j}), \qquad H_q(\mu^{(K)} * U_{H_0}) = \log_Q |H_0| + H_q(\pi_{H_0} \mu^{(K)}).$$

### Proposition 1.3 (Finite-Degree Polynomial-Digit Dichotomy over $\mathbb{F}_p[\lambda]_{\le B}^d$)
- **(i) No exact overlaps:** $r \le Q^e$ and $D_q(\mu) = \sigma_q$ for all $q \in (1, \infty)$ (three-line linear-kernel pigeonhole and Hölder proof; no $\psi_{\min} > 0$ or exponential separation required).
- **(ii) Sharp $(B+1)$ Markov-Pivot $L^2$ expansion and singularity ceiling:** Whenever $\psi_{\min} := \min_{\eta \in (\mathbb{F}_p^d)^{B+1}} |\widehat{\nu_1}(\eta)|^2 > 0$,
  $$H_2(\mu^{(m)} * U_H) - H_2(\mu^{(m)}) \ge \left\lceil \frac{\dim_{\mathbb{F}_p}(H)}{(B + 1) d} \right\rceil \log_Q\!\left(1 + (p - 1)\psi_{\min}^{B+1}\right),$$
  and taking $H = R_m$ forces $D_2(\mu) \le 1 - \frac{\log_Q(1 + (p-1)\psi_{\min}^{B+1})}{(B+1)e} < 1$ for every $\lambda \in t \mathcal{O}_K \setminus \{0\}$ paired with $\lambda$-polynomial digits $b_i \in \mathbb{F}_p[\lambda]_{\le B}^d$ (note that this does not apply to fixed $t$-polynomial digits such as $D = \{0, 1, t\}$ at generic $\lambda \in t \mathcal{O}_K^\times$, which instead satisfy $D_2(\mu_\lambda) = 1$ almost surely by Theorem 1.4(d)).

### Theorem 1.4 (Local-Field Bernoulli Convolutions)
- **(a)** $p$-Adic Erdős-Kahane: $\dim_{\mathrm{H}}\{\lambda \in p^e \mathbb{Z}_p^\times : \mu_{\lambda, D} \text{ lacks polynomial Fourier decay}\} = 0$ for any finite $D \subset \mathbb{Z}_p$ ($|D| \ge 2$).
- **(b)** Sharp $L^q$-density: For every $q \in [2, \infty)$ with $\sigma_q > 1$, $\mu_{\lambda, D} \in L^q(m_{\mathbb{Z}_p})$ outside a parameter set of $\dim_{\mathrm{H}} = 0$ (via Strassmann $N_0 = \lfloor s_{\max}/e \rfloor$ separation and $p$-adic martingale Hölder interpolation).
- **(c)** Sharp $p$-adic Pisot singularity: For $\lambda = p^e / a$ ($p \nmid a$, $1 \le |a| < p^e$) with non-vanishing Fourier factors, $\lim_{N \to \infty} |\widehat{\mu_{\lambda, D}}(\lambda^{-N})| = \prod_{k=1}^\infty |\widehat{\nu_1}((a/p^e)^k)| > 0$, forcing singularity even when $\sigma_q \gg 1$.
- **(d)** Characteristic-$p$ separable transversality: When $\sigma_2 > 1$ and $v_t(d - d') \in \{0, 1\}$ for all $d \neq d'$, $\mu_{\lambda, D} \in L^2(m_{\mathcal{O}_K})$ for Haar-a.e. $\lambda \in t \mathcal{O}_K^\times$ via a derivative-free ultrametric isometry proof.

### Proposition 1.5, Theorem 1.6, and Theorem 1.7 ($\mathbb{Z}_p^\times$-Odometer, $L^q$-Projections, and Furstenberg Slicing)
Let $\lambda_1 = p^a u_1$, $\lambda_2 = p^b u_2$ on $\mathbb{Z}_p$ with relative unit $u := u_1^b / u_2^a \in \mathbb{Z}_p^\times$.
- **Proposition 1.5:** $G := \overline{\langle u \rangle} \le \mathbb{Z}_p^\times$ is compact open iff $\log_p(u) \neq 0$, in which case $R_u(\theta) = \theta u^{-1}$ is uniquely ergodic on $\theta_0 G$ with Haar measure $m_{\theta_0 G}$. In any finite extension $K/\mathbb{Q}_p$ of degree $d \ge 2$, $\operatorname{rank}_{\mathbb{Z}_p}(U_1(\mathcal{O}_K)) = d \ge 2$ admits subfield traps $A = B = \mathbb{Z}_p \subset \mathcal{O}_K$.
- **Theorem 1.6:** If $\log_p(u) = 0$ and $\mu_A, \mu_B$ are exponentially separated, the exceptional slope set has $\dim_{\mathrm{P}} = 0$ uniformly across all $q \in (1, \infty)$. If $\log_p(u) \neq 0$, then for every $q \in (1, \infty)$ and every $\theta \in \mathbb{Z}_p^\times$ (with no separation assumption on $\mu_A, \mu_B$), $D_q(\mu_A * S_\theta \mu_B) = \min(1, D_q(\mu_A) + D_q(\mu_B))$.
- **Theorem 1.7:** Under $\log_p(u) \neq 0$, if $A, B \subset \mathbb{Z}_p$ are either (1) exponentially separated homogeneous self-similar sets or (2) arbitrary closed $T_{\lambda_1, \mathcal{R}_1}$- and $T_{\lambda_2, \mathcal{R}_2}$-invariant sets, then for every $\theta \in \mathbb{Z}_p^\times$ and every $x \in \mathbb{Z}_p$,
  $$\dim_{\mathrm{H}}(A \cap (\theta B + x)) \le \overline{\dim}_{\mathrm{B}}(A \cap (\theta B + x)) \le \max(0, \dim_{\mathrm{H}}(A) + \dim_{\mathrm{H}}(B) - 1).$$

### Proposition 1.8 (Characteristic-$p$ Frobenius Collapse & Non-Commutative Affine Orbit Dichotomy)
Over $K = \mathbb{F}_Q((t))$:
- **(a)** Every $r$-generator subgroup $\Gamma \le \mathcal{O}_K^\times$ satisfies $|\Gamma \bmod t^m| \le (Q - 1)(p^{\lceil \log_p m \rceil})^r < (Q - 1)(pm)^r$, hence $\dim_{\mathrm{B}}(\overline{\Gamma}) = 0$ (distinguishing universal mechanism collapse for all $u \in U_1$, including $u = 1 + t$, from explicit slicing counterexamples).
- **(b)** Explicit counterexample $A = B = \mathbb{F}_Q[[t^2]]$ with $\lambda_1 = t^2$, $\lambda_2 = t^2(1 + t^2)$, $u = (1 + t^2)^{-1}$ (infinite order, non-root-of-unity) gives $\dim_{\mathrm{H}}(A \cap (\theta B + x)) = 1/2 > 0$ and $D_q(m_{\mathcal{O}_F} * S_\theta m_{\mathcal{O}_F}) = 1/2 < 1$ for all $\theta \in \mathcal{O}_F^\times$ ($\dim_{\mathrm{H}} = 1/2$) and $x \in \mathcal{O}_F$.
- **(c)** Non-commutative shear-scaling $M_c(x, y) = (\lambda_1 x + \lambda_1 c y, \lambda_2 y)$ induces $\Phi_c(\theta) = u^{-1}\theta + c$ with exact $R_m$-rank $\lceil m / v_t(u - 1) \rceil$, orbit dimension $1 / v_t(u - 1)$, and exact $0$-TV $m$-step Haar mixing onto $R_m$ iff $v_t(u - 1) = 1$.

---

## 2. Lean 4.36.0 Verification Boundary (Table 1 Summary)

Full proofs of all theorems appear in `paper/main.tex` (2,618 lines, pure-ASCII AMS-LaTeX). The companion Lean 4.36.0 library `LocalFieldLqSlicing` totals **8,329 lines** across 7 files (**142** public theorems/lemmas, **60** public definitions, **57** substantive `#print axioms` checks, 0 errors, 0 warnings, 0 `sorry`):

| Lean Module | Lines | Theorems/Lemmas | Tier 1 Machine-Verified Core |
| :--- | ---: | ---: | :--- |
| `UltrametricRenyi.lean` | 1,692 | 32 | Constant-1 $L^q$ superadditivity ($q \in [1, \infty]$), subgroup quotient identity ($q > 1$), graded-filtration contraction ($q > 1$, taking `hfiber` as input), 4-line Jensen-Gibbs telescoping lemma |
| `ZModLocalFourierKVM.lean` | 1,639 | 20 | Dyadic level-set extraction, popular-sum energy, $\mathbb{Z}/p^L\mathbb{Z}$ local Fourier spectral gap & Parseval Haar gap, zero-error multiscale entropy, greedy interval covering, Fubini good-$y^*$ selection, abstract $y^*$-dependent Fubini-greedy scale selection |
| `CharpLqPFRAndPolyDigits.lean` | 1,298 | 15 | Live `teorth/pfr` `dist_of_X_U_H_le` bridge (symmetric Ruzsa bounds for $X, Y$) & $L^q$ level-set transfer for $\mu$, 3-line polynomial-digit fiber + Hölder bound, RREF pivot graph, $(B+1)$ block thinning, sharp Markov-Pivot $L^2$ expansion & singularity ceiling |
| `PadicErdosKahaneAndPisot.lean` | 1,299 | 26 | Exact $2 \times 2$ Hensel determinant & bijection, mod-$p^{Ej}$ linearization ($j \ge 2$), $\le 4$ good-block lifts wired directly into concrete `ZMod` bad-unit tree bound, full binomial-sum covering exponent bound, signed integer $p$-adic Pisot overlap pigeonhole ($a \in \mathbb{Z}, D \subset \mathbb{Z}$) & uniform-block Fourier tail bound, Strassmann tail truncation mod $p^{s_{\max}+1}$ |
| `PadicOdometerAndSlicing.lean` | 969 | 14 | Odd-$p$ & $2$-adic LTE unit orders, open-subgroup index bound, dynamical projection equivariance, finite-scale ultrametric Marstrand $L^2$ integral, $L^q$-norm to Furstenberg slice cardinality bound |
| `CharpFrobeniusAndAffine.lean` | 1,342 | 35 | Frobenius order $p^{\lceil \log_p m \rceil}$, general unit-group $r$-gen bound with exact $(Q-1)$ factor, explicit $u = 1 + t^2$ IFS invariance & full-slice/projection counterexample, exact $\lceil m / v_t(u - 1) \rceil$ affine rank & two-sided `iff` $m$-step Haar mixing dichotomy |
| `LocalFieldLqSlicing.lean` | 90 | 0 (57 axiom checks) | Root aggregator verifying all 57 substantive flagship theorems depend strictly on `{propext, Classical.choice, Quot.sound}` |

Tier 2 (paper-verified analytic / classical passages): Tao-Vu Asymmetric BSG (Thm. 2.35), KVM submodularity, continuous $m \to \infty$ and $q \to \infty$ limits, Oxtoby unique ergodicity, $p$-adic martingale Hölder interpolation, Weierstrass/Strassmann root-ball exclusion, Riemann-Lebesgue limit, characteristic-$p$ isometry integral, and Furstenberg $N$-step outer approximation.

---

## 3. Deterministic Dual-Litmus Numerics (C1-C10 Summary)

Executed via `python scripts/verify_local_field_lq_slicing.py` (Python 3.10+ and NumPy, zero random seeds, runtime `0.38 s`, `ALL_10_DUAL_LITMUS_CONTROLS_PASSED`):
- **C1:** $\mathbb{Z}_3$ $L^q$-superadditivity max defect `8.88e-16`; $\mathbb{F}_2$ graded contraction max defect `0.00`; quotient identity max error `1.78e-15`.
- **C2:** $\mathbb{Z}/2^8\mathbb{Z}$ carry mixing $H_2(\nu^{*k})/8: 0.5000 \to 1.000000$ vs $\mathbb{F}_2[t]/(t^8)$ subring trap locked at `0.5000` (15 unit Fourier peaks).
- **C3:** $\mathbb{F}_3[t]/(t^6)$ min 1D expansion `0.34367` ($\ge 0.04545$), min 3D `1.06905` ($\ge 0.09090$); $\mathbb{F}_2[t]/(t^{10})$ $D_2 = 0.980400 < 0.991149 < 1$; $\mathbb{F}_2[t]/(t^8)$ $\lambda = t^2$ ($e=2, d=2$): $H_2/(em) = 0.941464 \le 0.999423 < 1$.
- **C4:** `2,260/2,260` exact $2 \times 2$ Hensel determinants verified; non-Pisot $\lambda = 6, 2/3$ bounded $L^2$ & decaying Fourier tails vs Pisot $\lambda = 2, 4/3$ monotonic $L^2$ divergence & nonzero Riemann-Lebesgue limits (`0.0834`, `1.23e-06`).
- **C5:** Separable $D = \{0, 1, t\}$ bounded Haar mean `1.1787` vs Frobenius $D = \{0, 1, t^2\}$ mean `1.3404` and subfield trap $\lambda = t^2$ blowup `18.6898 > 16`.
- **C6:** `7/7` positive odometer orders/indices verified vs constant root-of-unity orders (`-1`: order `2`; $\mathbb{Z}_5$ Teichmüller: order `4`).
- **C7:** $\mathbb{Z}/3^7\mathbb{Z}$ odometer flattening across $q = 2, 3, 5$ (`0.9439, 0.9235, 0.8933`) and $\mathbb{Z}/5^6\mathbb{Z}$ (`0.7619, 0.7210`) vs resonant $u = \pm 1$ locked at `0.6094`.
- **C8:** $\mathbb{Z}/3^m\mathbb{Z}$ odometer max slice exponent drops `0.5262 -> 0.4943 -> 0.4660` ($m=5,6,7$) vs $u = -1$ locked at `0.6309` ($32, 64, 128$).
- **C9:** `51/51` exact Frobenius orders $p^{\lceil \log_p m \rceil}$ verified; $u = 1 + t^2$ subfield counterexample confirmed in $\mathbb{F}_2[t]/(t^8)$ and $\mathbb{F}_3[t]/(t^6)$ (all unit slopes in $\mathcal{O}_F^\times$ give slice dim `0.5000` and $D_q = 0.5000$).
- **C10:** `12/12` affine-orbit ranks match exact $\lceil m / v_t(u - 1) \rceil$; exact $0.00$ TV mixing in $m$ steps confirmed iff $v_t(u - 1) = 1$.
