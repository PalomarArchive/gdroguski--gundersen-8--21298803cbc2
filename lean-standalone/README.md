# Lean 4 Verification of Gundersen's Problem at Exponent Eight

This directory contains a self-contained Lean `4.35.0` formalization on canonical `Mathlib` (`v4.35.0`, pinned commit `56a005855ea17e0b0958f73ec801ae140b0a1679`) accompanying the manuscript [`../paper/gundersen_8.pdf`](../paper/gundersen_8.pdf). **Every theorem in this package is 100% unconditional**, importing only `Mathlib` with zero external conjectures, period-lattice existence axioms, or uniformization hypotheses.

## Build

With [`elan`](https://github.com/leanprover/elan) installed:

```bash
lake exe cache get
lake build
```

The default targets are `Octic` (which builds all six core modules `Octic`, `Doubling`, `LocalCurve`, `Continuation`, `CurveFunctions`, and `Gundersen`) and `Solution`. To inspect both the specification and its proof side by side, run:

```bash
lake build Challenge Solution
```

The four intentional `sorry` placeholders in [`Challenge.lean`](Challenge.lean) produce four warnings; [`Solution.lean`](Solution.lean) does not import `Challenge` and compiles with zero `sorry`, zero `native_decide`, and only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

For a clean rebuild from source in a temporary directory independent of `.lake/build`, [`verify.sh`](verify.sh) compiles all modules with `-DwarningAsError=true`, replays them with `leanchecker` (`REPLAY=1`), and streams the exported proof closure through [`audit_export.py`](audit_export.py) to `con-ron --verified` (`EXTERNAL=1`):

```bash
REPLAY=1 ./verify.sh
REPLAY=1 EXTERNAL=1 ./verify.sh
```

See [`verified.txt`](verified.txt) for the local verification transcript (`leanchecker` replay across all seven modules plus `con-ron --verified` on `48,759` declarations).

## Architecture of the Six-Module Proof

1. **[`Octic.lean`](Octic.lean)** — Proves Newton's eighth-power identity, the quadric implication $a^2+b^2=\theta cd,\; c^2+d^2=\theta ab \implies a^8+b^8=c^8+d^8$ ($\theta^4=2$), linear independence of the two quadric gradients at every nonzero projective point in characteristic zero, the explicit Weierstrass cubic formulas on $y^2 = x^3 - 59x + 138$ and two separating curve points $(-1, 14)$ and $(13, 28\beta^4)$, plus kernel-checked proofs (`decide +kernel`) of both the Section 3 character bound $4A_\alpha + 3B_\alpha + 12F_\alpha \ge 3$ (`Octic.character_inequality`) and all six Appendix A character bounds `(D1)`, `(D2)`, `(S1)`–`(S4)` (`Octic.sextic_character_bounds`) across all $175$ primitive characters.
2. **[`Doubling.lean`](Doubling.lean)** — Constructs the rational abscissa duplication map $R(x) = x - D(x)/(4P(x))$ on $y^2 = P(x) = x^3 - 59x + 138$, proves the differential pullback identity $(R')^2 P = 4(P \circ R)$, and exhibits a noncritical finite fixed point $c_0 \notin \{6, -1\}$ of multiplier $R'(c_0) = -2$.
3. **[`LocalCurve.lean`](LocalCurve.lean)** — Constructs a local holomorphic square root $s$ of $P$ and elliptic integral primitive $L$ near $c_0$, proves $L(R(x)) = -2L(x)$, and inverts $L$ near $0$ to obtain an analytic germ $g$ satisfying $g(0)=c_0$, $(g')^2 = P \circ g$, and $R(g(-z/2)) = g(z)$.
4. **[`Continuation.lean`](Continuation.lean)** — Glues the rescaled iterates $R^{\circ j}(g((-2)^{-j} z))$ across expanding disks to produce a global meromorphic function $X : \mathbb{C} \to \mathbb{C}$ agreeing with $g$ near $0$.
5. **[`CurveFunctions.lean`](CurveFunctions.lean)** — Combines $X$ and $Y = X'$ with the meromorphic identity principle on $\mathbb{C}$ and a polynomial nonvanishing test at $x = -1$ via the local inverse $L$ to rule out constant germs.
6. **[`Gundersen.lean`](Gundersen.lean)** — Evaluates the coordinate ratios in the chart with denominator $U_0(X) = -8(X-6)(X+1)$, passes to `Mathlib` normal-form representatives (`MeromorphicNFOn ... univ`), and proves `Gundersen.meromorphic_eight` and `Gundersen.meromorphic_eight_regular_witness`.

## What the Four `Challenge.lean` Statements Mean

[`Challenge.lean`](Challenge.lean) states four unconditional theorems purely in standard Lean and `Mathlib` vocabulary (zero custom definitions), and [`Solution.lean`](Solution.lean) proves them under identical names in namespace `Gundersen8`:

| Declaration | Conclusion | External Hypotheses |
| :--- | :--- | :--- |
| `Gundersen8.meromorphic_eight` | Global normal-form meromorphic functions $f,g,h : \mathbb{C} \to \mathbb{C}$ avoiding every $a \in \mathbb{C}$ codiscretely and satisfying $f^8+g^8+h^8=1$ codiscretely and at every common analytic point | **None (Unconditional)** |
| `Gundersen8.meromorphic_eight_regular_witness` | Normal-form meromorphic functions $f,g,h : \mathbb{C} \to \mathbb{C}$ satisfying $f^8+g^8+h^8=1$ at every common analytic point together with two common analytic points $z, w \in \mathbb{C}$ where $f(z) \ne f(w)$, $g(z) \ne g(w)$, and $h(z) \ne h(w)$ | **None (Unconditional)** |
| `Gundersen8.quadrics_and_gradients` | Over any characteristic-zero field $K$, $a^2+b^2=\theta cd$ and $c^2+d^2=\theta ab$ ($\theta^4=2$) imply $a^8+b^8=c^8+d^8$ with linearly independent gradients at every nonzero projective point | **None (Unconditional)** |
| `Gundersen8.weierstrass_octic_and_distinct_points` | Over any characteristic-zero field $K$, the explicit polynomial ratios on $y^2 = x^3 - 59x + 138$ satisfy the affine octic equation wherever $U_2 \ne 0$ and take distinct values at two curve points | **None (Unconditional)** |

Double periodicity, linear independence of $f^8, g^8, h^8$, the geometric setup of the $384$-quartic classification and degree-six exclusion, and the Wronskian $2$-jet pole and coordinate-vertex bound are written mathematical proofs in [`../paper/gundersen_8.pdf`](../paper/gundersen_8.pdf).

## Comparator and Palomar Submission

| [Submission field](https://palomar-registry.org/how-to-submit) | Value |
| :--- | :--- |
| Repository | `gdroguski/gundersen-8` |
| Commit | Full 40-character SHA of the public revision containing these files |
| Project path | `lean-standalone` |
| Comparator configuration | [`lean-standalone/comparator.json`](comparator.json) |
| Formalization metadata | [`lean-standalone/formalization.yaml`](formalization.yaml) |
| License | [Root Apache 2.0 license](../LICENSE) |

The manual GitHub workflow [`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml) runs the pinned sandboxed `PalomarSubmission` pipeline (`Comparator` + `con-ron` + `nanoda`) on the selected GitHub commit ([repository preflight run `#49919604877`](https://github.com/gdroguski/gundersen-8/actions/runs/49919604877) and [official `PalomarRegistry/PalomarSubmission` verification run `#49922124773`](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49922124773) at commit `2a2e47c`: `Comparator`, `con-ron` on `48,773` declarations, and `nanoda`).

For a **trusted local checkout only** on macOS (where `Comparator`'s Linux `bubblewrap` sandbox is unavailable), [`compare-local.sh`](compare-local.sh) exports the four targets, audits the NDJSON proof stream, runs `con-ron --verified`, and runs `lake comparator` (`nanoda` + Lean default kernel):

```bash
./compare-local.sh --trusted-local
```

See [`comparison.txt`](comparison.txt) for the local multi-kernel comparison output (`con-ron --verified` on `48,773` declarations, `nanoda`, Lean's default kernel, and `Comparator`: `Your solution is okay!`). Hosted sandboxed Palomar verification requires running the GitHub workflow on the pushed commit.
