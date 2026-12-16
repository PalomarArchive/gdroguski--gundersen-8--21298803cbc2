"""Independent symbolic algebra and Wronskian checks for the Fermat octic paper.

Requires Python 3.10+ and SymPy (`python3 -EB verification/check_octic.py`).
"""

import sympy as s

if not __debug__:
    raise SystemExit("Enable assertions when checking the formulas.")

x, y, b, t, u, eta = s.symbols("x y b t u eta")
I = s.I
R = x**3 - 59*x + 138
theta = -I*b**2
U0 = -8*(x-6)*(x+1)
U1 = -2*I*b**3*(x-6)*(x-13) - b**3*(x+1)*y
U2 = -2*b**3*(x-6)*(x-13) - I*b**3*(x+1)*y
U3 = b**4*(x-13)*y
ideal = s.groebner([y**2-R, b**8-2], y, b, x, domain=s.QQ_I)


def check_zero(expr):
    remainder = ideal.reduce(s.expand(expr))[1]
    if remainder != 0:
        raise ValueError(remainder)


check_zero(theta**4-2)
check_zero(U0**2 + U3**2 - theta*U1*U2)
check_zero(U1**2 + U2**2 - theta*U0*U3)
check_zero(U0**8 + U3**8 - U1**8 - U2**8)
print("Both quadrics and the octic identity hold on the Weierstrass model.")

# Verify the explicit Weierstrass formulas and both sample points (before
# multiplying the third coordinate by eta). Check nonvanishing for every b^8 = 2.
P, Q = (x-6)*(x+1), (x-13)*y
U, V = (x-6)*(x-13), (x+1)*y
check_zero(P*Q-U*V)
check_zero(Q**2-V**2+28*(x-6)*y**2)
check_zero(4*U**2-32*P**2+28*(x-6)*y**2)
for pt, vals in [({x: -1, y: 14}, (0, b, I)), ({x: 13, y: 28*b**4}, (-I*b, 0, -I))]:
    check_zero((y**2-R).subs(pt))
    assert s.gcd(s.Poly(U2.subs(pt), b, domain=s.QQ_I), s.Poly(b**8-2, b, domain=s.QQ_I)).degree() == 0
    for form, val in zip((U0, U3, U1), vals):
        check_zero((form-val*U2).subs(pt))
print("Both sample points and their three distinct coordinate values check out.")

# Diagonal blocks in the coordinate order (a, b, c, d).
M = s.diag(s.Matrix([[1, -u*t/2], [-u*t/2, 1]]),
           s.Matrix([[u, -t/2], [-t/2, u]]))
F = (4-u**2*t**2)*(4*u**2-t**2)
assert s.expand(16*M.det()-F) == 0
assert s.gcd(s.discriminant(F, u), t**4-2) == 1
assert s.gcd(s.Poly(F, u).LC(), t**4-2) == 1
print("The pencil has four simple degeneracies for every t with t^4=2.")

Delta = -16*(4*(-59)**3 + 27*138**2)
j = s.Rational(1728*4*(-59)**3, 4*(-59)**3 + 27*138**2)
assert Delta == 2**11*7**4 and j == s.Rational(11090466, 2401)
print("Delta =", Delta, "and j =", j)

# x-coordinates of the non-base zeros of U1 and U2 on opposite sheets.
quartic = x**4 + 12*x**3 - 138*x**2 + 1260*x - 4079
assert s.expand(4*(x-6)**2*(x-13)**2 + (x+1)**2*R - (x-6)*quartic) == 0
assert s.gcd(quartic, s.diff(quartic, x)) == 1
assert s.gcd(quartic, R*(x+1)*(x-13)) == 1
assert R.subs(x, -1) == 14**2 and R.subs(x, 13) == 2*28**2
print("The quartic for the residual zeros is separable and avoids the special x-values.")

# Plane projection Wronskian and the binary quartic in Section 4.
v, h, k = s.symbols("v h k")
cols = [u**8, s.Integer(1), (h*u+k)**8]
W = s.Matrix([[s.diff(col, u, n) for col in cols] for n in range(3)]).det()
assert s.expand(W-448*h*k*u**6*(h*u+k)**6) == 0


def binary(z, w):
    return z**4 - 4*z**2*w**2 + 2*w**4


for e in (-1, 1):
    assert s.expand(binary(u, e*v)-binary(u, v)) == 0
    change = s.cancel(t**4*(binary(t*v, e*u/t)-binary(u, v)))
    assert s.rem(change, t**4-2, t) == 0

q = 3-2*s.sqrt(2)
cross_ratios = [q, 1/q, 1-q, 1/(1-q), q/(q-1), (q-1)/q]
assert len({s.radsimp(s.expand(z)) for z in cross_ratios}) == 6
assert s.simplify((4-2*s.sqrt(2))/(4+2*s.sqrt(2))-q) == 0
print("The binary Wronskian, four root symmetries and six cross-ratios check out.")


# Verify the untwisted Wronskian 2-jet invariant Omega_8 (Section 5, Proposition 5.2)
# on the Weierstrass model: x = wp(z), y = wp'(z)/2 => x' = 2y, y' = 3x^2 - 59.
# In the notation of eq. (1.3): a = -8P = U0, b_coord = b^4 Q = U3,
# c_coord = U1, d_coord = U2, and (f, g, h) = (a/d_coord, b_coord/d_coord, eta*c_coord/d_coord)
# with eta^8 = -1, so Omega_8 = W(f^8, g^8, h^8) / (f g h)^6 = eta^2 W(a^8, b_coord^8, c_coord^8) / (a b_coord c_coord d_coord)^6.
def red_ell(expr):
    p_eb = s.Poly(s.expand(expr), y, b)
    out = s.Integer(0)
    for (py, pb), coeff in p_eb.terms():
        qy, ry = divmod(py, 2)
        qb, rb = divmod(pb, 8)
        out += coeff * (R**qy) * (y**ry) * (s.Integer(2)**qb) * (b**rb)
    return s.expand(out)


def deriv_z(expr):
    return red_ell(s.diff(expr, x) * (2*y) + s.diff(expr, y) * (3*x**2 - 59))


A8, B8, C8 = red_ell(U0**8), red_ell(U3**8), red_ell(U1**8)
A8_1, B8_1, C8_1 = deriv_z(A8), deriv_z(B8), deriv_z(C8)
A8_2, B8_2, C8_2 = deriv_z(A8_1), deriv_z(B8_1), deriv_z(C8_1)
den6 = red_ell((U0 * U3 * U1 * U2)**6)
for x_val in (0, 2):
    W_val = red_ell(s.Matrix([
        [A8.subs(x, x_val), B8.subs(x, x_val), C8.subs(x, x_val)],
        [A8_1.subs(x, x_val), B8_1.subs(x, x_val), C8_1.subs(x, x_val)],
        [A8_2.subs(x, x_val), B8_2.subs(x, x_val), C8_2.subs(x, x_val)],
    ]).det()).subs(x, x_val)
    d_val = den6.subs(x, x_val)
    assert d_val != 0
    assert s.expand(red_ell(W_val - 28672 * I * b**4 * d_val).subs(x, x_val)) == 0
print("The untwisted Wronskian 2-jet evaluates to Omega_8 = 28672 * i * beta^4 * eta^2.")

# Verify the rational duplication polynomial identities of Appendix B.
D_dup = 3*x**4 - 354*x**2 + 1656*x - 3481
R_dup = x - D_dup / (4*R)
dR_dup = -2 + D_dup * s.diff(R, x) / (4*R**2)
assert s.expand(s.diff(D_dup, x) - 12*R) == 0
assert s.simplify(s.diff(R_dup, x) - dR_dup) == 0
assert s.simplify(dR_dup**2 * R - 4 * R.subs(x, R_dup)) == 0
assert s.gcd(D_dup, R*(x-6)*(x+1)) == 1
print("The rational duplication identities of Appendix B check out.")
