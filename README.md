# Elliptic Solutions at Exponent Eight and the 384 Quartics on the Fermat Octic

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25307925-007ec6)](https://doi.org/10.5281/zenodo.25307925) [![ORCID](https://img.shields.io/badge/ORCID-0009--0005--8544--3373-A6CE39?logo=orcid&logoColor=white)](https://orcid.org/0009-0005-8544-3373) [![Palomar Verification](https://img.shields.io/badge/Palomar_Verification-con--ron_%2B_nanoda_%2B_Comparator_passed-2ea44f)](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49922124773)

**Author:** Grzegorz Roguski ([ORCID `0009-0005-8544-3373`](https://orcid.org/0009-0005-8544-3373) · `g.d.roguski@gmail.com`)  
**Paper:** [`paper/gundersen_8.pdf`](paper/gundersen_8.pdf) ([LaTeX source](paper/gundersen_8.tex)) · [Zenodo `v1.0.2` (`10.5281/zenodo.25308116`)](https://doi.org/10.5281/zenodo.25308116)  
**Lean 4 Formalization:** [`lean-standalone/`](lean-standalone/) (self-contained `Mathlib` `v4.35.0` package, **100% unconditional**, `0` `sorry` · [Palomar dual-kernel + `Comparator` run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49922124773) · [repo CI run](https://github.com/gdroguski/gundersen-8/actions/runs/49919604877)) · [`verification/`](verification/) (reproducible Python symbolic & character checks)

---

## Overview

In 2015–2017, Gary G. Gundersen ([*Comput. Methods Funct. Theory* **17** (2017), 195–209, Question 3.1](https://doi.org/10.1007/s40315-016-0178-9); preprint [`arXiv:1509.02225`](https://arxiv.org/abs/1509.02225), Question 3.3; see also [Hayman–Lingham, Update 2.26](https://arxiv.org/abs/1809.07200)) posed the open problem of whether the functional equation

$$f^n + g^n + h^n = 1$$

admits three nonconstant meromorphic solutions on the complex plane $\mathbb{C}$ for $n = 7$ or $n = 8$. Meromorphic solutions were known for $n \le 6$ and classically impossible for $n \ge 9$ by Cartan's second main theorem, while two subsequent preprints ([Ng–Yeung, `arXiv:1612.01290v2`](https://arxiv.org/abs/1612.01290v2) and [Li–Yi–Korhonen, `arXiv:2411.01509v6`](https://arxiv.org/abs/2411.01509v6)) claimed nonexistence at $n = 8$.

This repository contains the manuscript, standalone Lean 4 formal proof, and Python verification scripts **settling the $n = 8$ case affirmatively and unconditionally** (leaving $n = 7$ as the sole open meromorphic exponent):

1. **Affirmative elliptic solution at $n = 8$ (§1 & Appendix B):** For $\theta^4 = 2$ and $\eta^8 = -1$, the quadric pair $a^2 + b^2 = \theta cd$, $c^2 + d^2 = \theta ab$ cuts out a smooth connected elliptic space quartic $E_\theta$ of $j$-invariant $11090466/2401$ on the split Fermat octic $S : a^8 + b^8 = c^8 + d^8 \subset \mathbb{P}^3_{\mathbb{C}}$, parameterized explicitly on $y^2 = x^3 - 59x + 138$ via $x = \wp(z; 236, -552)$ and $y = \frac{1}{2}\wp'(z; 236, -552)$. Pulling back $(a/d, b/d, \eta c/d)$ yields nonconstant doubly periodic meromorphic functions on $\mathbb{C}$ satisfying $f^8 + g^8 + h^8 = 1$, attaining Cartan's sharp ceiling $n \le 8$.
2. **Complete classification of the $384$ elliptic quartics on $S_8$ and pole-degree gap (§§2–4 & Appendix A):** On any common torus, Wronskian rigidity and plane-section node bounds force equal reduced pole divisors of degree $D = 4$ or $D \ge 7$ (excluding both $D = 5$ and $D = 6$). Using a Galois-twisted Néron–Severi character average, we prove that $S(\mathbb{C})$ contains **exactly $384$ integral quartics of geometric genus one**, all smooth in a single coordinate-symmetry orbit, and that none has a point over $\mathbb{Q}^{\mathrm{ab}}$.
3. **General meromorphic solutions & Wronskian $2$-jet invariant (§5):** Every algebraically degenerate meromorphic solution factors through a torus via an entire function $u$ (and has image in the $384$ quartics whenever $\deg C \le 6$), while for *every* nonconstant meromorphic solution at $n = 8$—without assuming periodicity or algebraic degeneracy—the untwisted Wronskian $2$-jet $\Omega_8(\phi) = W(F_0^8, F_1^8, F_2^8)/(F_0 F_1 F_2 F_3)^6$ is a nonzero entire small function satisfying $T(r, \Omega_8) = S(r, \phi)$. Outside $Z(\Omega_8)$, where $N(r, 1/\Omega_8) = S(r, \phi)$, all zeros of $f, g, h$ are simple and disjoint, all poles are common simple poles, and $\phi(\mathbb{C})$ avoids all **$48$ Fermat coordinate vertices** $\lbrace X_i = X_j = 0 \rbrace \cap S$ (the preimages of the $6$ vertices of the four-line arrangement in $\mathbb{P}^2$). Section 5.3 also pinpoints the exact steps where the two prior nonexistence arguments fail.
4. **Unconditional Lean 4 formal proof on $\mathbb{C}$ (§6 & `lean-standalone/`):** Without assuming any external conjecture, period-lattice existence theorem, or uniformization axiom, [`lean-standalone/`](lean-standalone/) constructs global normal-form meromorphic functions $f, g, h : \mathbb{C} \to \mathbb{C}$ satisfying $f^8 + g^8 + h^8 = 1$ via analytic continuation of a rational duplication contraction on $y^2 = x^3 - 59x + 138$, verified by `leanchecker`, `Comparator`, `con-ron`, and `nanoda`.

---

## Summary of Main Results

**Every theorem in both the manuscript and the Lean 4 package is 100% unconditional.**

| Reference | Result | External Input | Lean 4 Status |
| :--- | :--- | :--- | :--- |
| **Theorem 1.1 & Appendix B** (§1, App. B) | **Affirmative solution to Gundersen's Question at $n = 8$:** Explicit nonconstant meromorphic functions $f, g, h$ on $\mathbb{C}$ satisfying $f^8 + g^8 + h^8 = 1$, via the smooth quadric intersection $E_\theta \subset S$ and $y^2 = x^3 - 59x + 138$. | **None (Unconditional)** | **Global meromorphic existence on $\mathbb{C}$** (`Gundersen8.meromorphic_eight`, `meromorphic_eight_regular_witness`), plus octic containment / Jacobian gradient certificate (`quadrics_and_gradients`) and Weierstrass affine certificate (`weierstrass_octic_and_distinct_points`; `0` `sorry`); projective complete-intersection, connectedness, genus, double periodicity, and linear independence of $f^8, g^8, h^8$ in manuscript (§1) |
| **Theorem 1.2** (§§2–4) | **Classification of minimal torus solutions:** Common pole count on a torus satisfies $D = 4$ or $D \ge 7$; $S(\mathbb{C})$ contains **exactly $384$** integral genus $1$ quartics, all smooth in one $\mathcal{G}$-orbit with $j = 11090466/2401$. | **None (Unconditional)** | Written geometry (§§2–4) + **Lean kernel check** of the 175-character forcing bound (`Octic.character_inequality`, `0` `sorry`) |
| **Corollary 4.1** (§4) | **Abelian point obstruction:** Any number field $K$ with a point on one of the $384$ quartics satisfies $2^{1/4} \in K(\mu_{16})$; hence none has a $\mathbb{Q}^{\mathrm{ab}}$-rational point. | **None (Unconditional)** | Manuscript (§4; extends $\mathbb{Q}$-case of `10.5281/zenodo.25206448`) |
| **Corollary 5.1 & Proposition 5.2** (§5) | **Meromorphic structure & $48$-vertex avoidance:** Algebraically degenerate solutions factor as $p \circ u$ ($u$ entire, order $2\deg u$ for polynomials); arbitrary meromorphic solutions have common simple poles and avoid all $48$ coordinate vertices $\lbrace X_i = X_j = 0 \rbrace \cap S$ outside $Z(\Omega_8)$, where $N(r, 1/\Omega_8) = S(r, \phi)$. | **None (Unconditional)** | Manuscript (§5) + SymPy evaluation $\Omega_8 = 28672\,\mathrm{i}\,\beta^4\eta^2$ (`verification/check_octic.py`) |
| **Theorem A.1** (Appendix A) | **Exclusion of degree six:** $S(\mathbb{C})$ contains no integral curve of degree $6$ and geometric genus $1$ (both double-sign and single-sign stabilizers excluded, including singular sextics). | **None (Unconditional)** | Written geometry (App. A) + **Lean kernel check** of all six character bounds `(D1)`, `(D2)`, `(S1)`–`(S4)` (`Octic.sextic_character_bounds`, `0` `sorry`) |

### The Construction in Five Lines

Choose $\theta^4 = 2$ and $\eta^8 = -1$, and intersect the two nonsingular quadrics

$$a^2 + b^2 = \theta cd, \qquad c^2 + d^2 = \theta ab.$$

By Newton's identity, both $a^8 + b^8$ and $c^8 + d^8$ equal $2a^4 b^4 - 4\theta^2 a^2 b^2 c^2 d^2 + 2c^4 d^4$, while the pencil $\det(Q_1 + uQ_2) = (4 - u^2\theta^2)(4u^2 - \theta^2)/16$ has four simple roots, cutting out a smooth nonplanar elliptic quartic $E_\theta \subset S$. Pulling back $(f, g, h) = (a/d, b/d, \eta c/d)$ along a universal cover $\mathbb{C} \to E_\theta$ (or explicitly via eq. (3) on $y^2 = x^3 - 59x + 138$) gives three nonconstant elliptic functions with $f^8 + g^8 + h^8 = 1$.

---

## Repository Layout

```text
gundersen-8/
├── paper/
│   ├── gundersen_8.pdf                 # Typeset manuscript (15 pages, with TOC & hyperlinks)
│   └── gundersen_8.tex                 # Self-contained AMS-LaTeX source
├── lean-standalone/                    # Self-contained Lean 4.35.0 + pure Mathlib package (Palomar-ready)
│   ├── lean-toolchain                  # leanprover/lean4:v4.35.0
│   ├── lakefile.toml                   # Lake configuration (Mathlib v4.35.0 only)
│   ├── lake-manifest.json              # Pinned canonical Mathlib revision (56a005855e)
│   ├── Challenge.lean                  # Four unconditional target statements (Mathlib vocabulary only)
│   ├── Solution.lean                   # Comparator-matched proof assembly (0 sorry)
│   ├── Octic.lean                      # Quadrics, Jacobian smoothness, Weierstrass model & character bounds
│   ├── Doubling.lean                   # Rational duplication map R(x) & multiplier -2 fixed point
│   ├── LocalCurve.lean                 # Holomorphic elliptic integral primitive & contraction R(g(-z/2)) = g(z)
│   ├── Continuation.lean               # Global meromorphic continuation on C via rescaled iterates
│   ├── CurveFunctions.lean             # Meromorphic identity propagation & nonconstancy test at x = -1
│   ├── Gundersen.lean                  # Global MeromorphicNFOn solution & simultaneous regular-point witness
│   ├── comparator.json                 # Comparator & nanoda configuration
│   ├── formalization.yaml              # Palomar formalization metadata (v0.4)
│   ├── audit_export.py                 # NDJSON export stream sanity auditor for con-ron
│   ├── verify.sh                       # Clean temp-dir build, leanchecker replay & con-ron driver
│   ├── compare-local.sh                # Local macOS Comparator + nanoda + con-ron verification script
│   ├── verified.txt                    # Recorded replay + con-ron verification transcript
│   ├── comparison.txt                  # Recorded Comparator + nanoda + con-ron comparison transcript
│   └── README.md                       # Detailed build, replay & Palomar verification guide
├── verification/                       # Standalone Python symbolic & character checks
│   ├── README.md                       # Guide to the three Python verification scripts
│   ├── check_octic.py                  # SymPy checks of quadrics, Weierstrass model, j, Omega_8 & duplication
│   ├── check_symmetries.py             # Pure stdlib check of 175 characters & 384-orbit stabilizer
│   └── check_six.py                    # Pure stdlib check of Appendix A bounds (D1), (D2), (S1)–(S4)
├── .github/workflows/
│   └── palomar-preflight.yml           # Sandboxed Palomar Mechanical Preflight workflow
├── CITATION.cff                        # Machine-readable citation metadata (CFF 1.2.0 + ORCID)
└── LICENSE                             # Apache License 2.0
```

---

## Key Lean Declarations

### 1. [`lean-standalone/Challenge.lean`](lean-standalone/Challenge.lean) & [`lean-standalone/Solution.lean`](lean-standalone/Solution.lean)
* `Gundersen8.meromorphic_eight` — Unconditional global complex-plane proof (`∃ f g h : ℂ → ℂ`) in `MeromorphicNFOn` normal form: for each finite value $a \in \mathbb{C}$, all three functions avoid $a$ outside a closed discrete set that may depend on $a$, and $f(z)^8 + g(z)^8 + h(z)^8 = 1$ holds both codiscretely and at every common analytic point.
* `Gundersen8.meromorphic_eight_regular_witness` — Supplies normal-form meromorphic solutions $f, g, h$ on $\mathbb{C}$ together with the existence of two common analytic points $z, w \in \mathbb{C}$ at which each of $f$, $g$, and $h$ changes value between the points ($f(z) \ne f(w)$, $g(z) \ne g(w)$, and $h(z) \ne h(w)$).
* `Gundersen8.quadrics_and_gradients` — Over any characteristic-zero field $K$ given $\theta \in K$ with $\theta^4 = 2$, proves octic containment ($a^8 + b^8 = c^8 + d^8$) and independence of the two quadric gradients at nonzero common zeros of $a^2 + b^2 = \theta cd$, $c^2 + d^2 = \theta ab$ (projective complete-intersection, connectedness, and genus arguments are established in §1 of the manuscript).
* `Gundersen8.weierstrass_octic_and_distinct_points` — Over any characteristic-zero field $K$ containing coefficients satisfying $i^2 = -1$, $\beta^8 = 2$, and $\eta^8 = -1$, proves the affine eighth-power identity on $y^2 = x^3 - 59x + 138$ wherever $U_2 \ne 0$ and exhibits two curve points in that chart between which each coordinate ratio changes value, before exponentiation.

### 2. [`lean-standalone/Gundersen.lean`](lean-standalone/Gundersen.lean) & [`lean-standalone/Octic.lean`](lean-standalone/Octic.lean)
* `Octic.Analytic.local_chart` & `Octic.Analytic.globalize` — Local holomorphic contraction $R(g(-z/2)) = g(z)$ and global meromorphic gluing on $\mathbb{C}$.
* `Octic.character_inequality` & `Octic.sextic_character_bounds` — Kernel-checked (`decide +kernel`) verification of Proposition 3.2 and all six Appendix A character inequalities across all $175$ primitive characters of $S_8$.

---

## Reproducing the Verification

### Standalone Lean 4.35.0 Package (`lean-standalone/`)
Requires [`elan`](https://github.com/leanprover/elan):
```bash
cd lean-standalone
lake exe cache get
lake build
```
Every theorem uses only the standard axioms `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`). See [`lean-standalone/README.md`](lean-standalone/README.md) for clean proof replay (`REPLAY=1 EXTERNAL=1 ./verify.sh`, transcript in [`verified.txt`](lean-standalone/verified.txt), `48,759` declarations verified by `con-ron`) and local multi-kernel comparison (`./compare-local.sh --trusted-local`, transcript in [`comparison.txt`](lean-standalone/comparison.txt)). Public sandboxed verification checking [`Challenge.lean`](lean-standalone/Challenge.lean) against [`Solution.lean`](lean-standalone/Solution.lean) with `Comparator` (`bubblewrap v0.12.0`) and the independent Lean kernels `con-ron` (`48,773` declarations) and `nanoda` (at commit `2a2e47c`) is available at:
* **Official Palomar mechanical verification run (at `2a2e47c`):** [`PalomarRegistry/PalomarSubmission` run `#49922124773`](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49922124773)
* **Repository preflight workflow run (at `2a2e47c`):** [`gdroguski/gundersen-8` run `#49919604877`](https://github.com/gdroguski/gundersen-8/actions/runs/49919604877)

### Compiling the Paper (`paper/`) & Running Python Checks (`verification/`)
```bash
tectonic -X compile paper/gundersen_8.tex
python3 -EB verification/check_octic.py
python3 -EB verification/check_symmetries.py
python3 -EB verification/check_six.py
```

---

## Citation

The BibTeX entry below cites the archived `v1.0.2` release ([`CITATION.cff`](CITATION.cff) also records the version-independent Concept DOI [`10.5281/zenodo.25307925`](https://doi.org/10.5281/zenodo.25307925)):

```bibtex
@misc{roguski2026gundersen8,
  author       = {Roguski, Grzegorz},
  title        = {Elliptic solutions at exponent eight and the 384 quartics on the {F}ermat octic},
  version      = {v1.0.2},
  year         = {2026},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25308116},
  url          = {https://doi.org/10.5281/zenodo.25308116}
}
```

---

## License & Attribution

Licensed under the [Apache License 2.0](LICENSE). This work was developed with substantial AI assistance from OpenAI Codex and Google Gemini in mathematical exploration, writing, formalization, and adversarial review; [`lean-standalone/formalization.yaml`](lean-standalone/formalization.yaml) records full provenance metadata, and independent specialist review is welcome.
