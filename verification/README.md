# Reproducing the Algebraic and Character Checks

Use Python 3.10 or later (with `sympy` installed for `check_octic.py`; the other two scripts use only the Python standard library). Run the following from the root of the repository:

```bash
python3 -EB verification/check_octic.py
python3 -EB verification/check_symmetries.py
python3 -EB verification/check_six.py
```

## What Each Script Verifies

- **[`check_octic.py`](check_octic.py)** (SymPy Gröbner & symbolic derivation checks):
  - Verifies over $\mathbb{Q}(i)[\beta, x, y]/(y^2 - (x^3 - 59x + 138),\; \beta^8 - 2)$ that both quadrics $a^2+b^2=\theta cd$ and $c^2+d^2=\theta ab$ ($\theta = -i\beta^2$) and the split octic identity $a^8+b^8=c^8+d^8$ hold identically on the Weierstrass model.
  - Checks both explicit curve points $(-1, 14)$ and $(13, 28\beta^4)$, nonvanishing of the denominator across all roots of $\beta^8 = 2$, the four simple degeneracies of the quadric pencil, the discriminant $\Delta = 2^{11}\cdot 7^4$, and $j(E_\theta) = 11090466/2401$.
  - Checks the plane-section Wronskian $448\alpha\beta u^6(\alpha u+\beta)^6$, the four projective symmetries and six distinct cross-ratios of $U^4 - 4U^2 V^2 + 2V^4$, the constant value $\Omega_8 = 28672\,i\,\beta^4\eta^2$ of the untwisted Wronskian $2$-jet (Section 5, Proposition 5.2), and the rational duplication differential identities of Appendix B.
- **[`check_symmetries.py`](check_symmetries.py)** (Python standard library only, exact `Fraction` arithmetic):
  - Enumerates all $175$ primitive algebraic characters of $\operatorname{NS}(S_8)_{\mathbb{C}}$ ($127$ in the line span and $48$ in the single exceptional orbit of $1456$), checks the Galois-twisted weighted inequality $4A_\alpha + 3B_\alpha + 12F_\alpha \ge 3$ of Proposition 3.2 on every character, and verifies the order-$4$ diagonal phase stabilizer and $3 \times 128 = 384$ curve count of Section 4.
- **[`check_six.py`](check_six.py)** (Python standard library only, exact `Fraction` arithmetic):
  - Verifies all six finite character eigenvalue tables and lower bounds `(D1)`, `(D2)`, `(S1)`, `(S2)`, `(S3)`, and `(S4)` used in Appendix A to exclude integral geometric-genus-$1$ curves of degree $6$ on $S_8$.

The finite character bounds of both [`check_symmetries.py`](check_symmetries.py) and [`check_six.py`](check_six.py) are also independently kernel-checked in Lean 4 inside [`lean-standalone/Octic.lean`](../lean-standalone/Octic.lean) (`Octic.character_inequality` and `Octic.sextic_character_bounds`). The Lean 4 build has no dependency on these Python scripts.
