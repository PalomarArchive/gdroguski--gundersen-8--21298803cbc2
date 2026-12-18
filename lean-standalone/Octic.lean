module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Algebraic and character certificates for the Fermat octic

The variables a,b,c,d are projective coordinates in the split model.
The two cubic-curve inputs used in `distinct_values` lie in the chart d ≠ 0.
The algebra below does not assume any analytic uniformization theorem.
The final sections check the finite character inequalities of Section 3
and Appendix A across all 175 primitive Néron–Severi characters of S_8.
-/

@[expose] public section

namespace Octic

variable {K : Type*} [Field K]

/-- Newton's identity in a convenient form. -/
theorem sum_eighth (a b : K) :
    a^8 + b^8 = (a^2 + b^2)^4 - 4 * (a^2 + b^2)^2 * (a*b)^2 + 2 * (a*b)^4 := by
  ring

/-- The two quadrics imply the equation of the split Fermat octic. -/
theorem quadrics (θ a b c d : K) (hθ : θ^4 = 2)
    (h₁ : a^2 + b^2 = θ * (c*d)) (h₂ : c^2 + d^2 = θ * (a*b)) :
    a^8 + b^8 = c^8 + d^8 := by
  rw [sum_eighth, sum_eighth c d, h₁, h₂, mul_pow θ (c*d) 4, mul_pow θ (a*b) 4, hθ]
  ring

theorem affine (η a b c d : K) (hη : η^8 = -1) (hd : d ≠ 0)
    (hs : a^8 + b^8 = c^8 + d^8) :
    (a/d)^8 + (b/d)^8 + (η*c/d)^8 = 1 := by
  rw [div_pow, div_pow, div_pow, mul_pow, hη]
  field_simp
  linear_combination hs

private theorem pair_zero (θ a b : K) (nt : θ ≠ 0)
    (hp : θ * (a*b) = 0) (hs : a^2 + b^2 = 0) : a = 0 ∧ b = 0 := by
  rcases mul_eq_zero.mp (mul_eq_zero.mp hp |>.resolve_left nt) with ha | hb
  · subst a
    simpa using hs
  · subst b
    simpa using hs

private theorem block (L M θ a b : K) (h : ¬ (a = 0 ∧ b = 0))
    (ha : 2*L*a = M*θ*b) (hb : 2*L*b = M*θ*a) :
    4*L^2 = M^2*θ^2 := by
  by_contra hn
  have hn' := sub_ne_zero.mpr hn
  have h₁ : (4*L^2 - M^2*θ^2)*a = 0 := by
    linear_combination 2*L*ha + M*θ*hb
  have h₂ : (4*L^2 - M^2*θ^2)*b = 0 := by
    linear_combination 2*L*hb + M*θ*ha
  exact h ⟨(mul_eq_zero.mp h₁).resolve_left hn', (mul_eq_zero.mp h₂).resolve_left hn'⟩

/-- Direct Jacobian test: over any characteristic-zero field containing `θ` with
`θ^4 = 2`, no nontrivial linear combination of the two quadric gradients
vanishes at a nonzero common zero. -/
theorem gradients_independent [CharZero K] (θ a b c d L M : K) (hθ : θ^4 = 2)
    (h₁ : a^2 + b^2 = θ * (c*d)) (h₂ : c^2 + d^2 = θ * (a*b))
    (hn : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0))
    (ha : 2*L*a = M*θ*b) (hb : 2*L*b = M*θ*a)
    (hc : 2*M*c = L*θ*d) (hd : 2*M*d = L*θ*c) :
    L = 0 ∧ M = 0 := by
  have nt : θ ≠ 0 := by
    intro ht
    rw [ht] at hθ
    norm_num at hθ
  have hab : ¬ (a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hn ⟨rfl, rfl, pair_zero θ c d nt (by simpa using h₁.symm) (by simpa using h₂)⟩
  have hcd : ¬ (c = 0 ∧ d = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hab (pair_zero θ a b nt (by simpa using h₂.symm) (by simpa using h₁))
  have p := block L M θ a b hab ha hb
  have q := block M L θ c d hcd hc hd
  have h : (14 : K) * L^2 = 0 := by
    linear_combination 4*p + θ^2*q + L^2*hθ
  have l : L = 0 := by simpa using h
  subst L
  simp at q
  exact ⟨rfl, q⟩

def U₀ (x : K) := -8 * (x - 6) * (x + 1)
def U₁ (i β x y : K) := -2*i*β^3*(x - 6)*(x - 13) - β^3*(x + 1)*y
def U₂ (i β x y : K) := -2*β^3*(x - 6)*(x - 13) - i*β^3*(x + 1)*y
def U₃ (β x y : K) := β^4*(x - 13)*y

/-- The affine Weierstrass equation implies both quadrics. -/
theorem model (i β x y : K) (hi : i^2 = -1) (hβ : β^8 = 2)
    (hxy : y^2 = x^3 - 59*x + 138) :
    (U₀ x)^2 + (U₃ β x y)^2 = (-i*β^2) * (U₁ i β x y * U₂ i β x y) ∧
    (U₁ i β x y)^2 + (U₂ i β x y)^2 = (-i*β^2) * (U₀ x * U₃ β x y) := by
  let A := (x - 6)*(x - 13)
  let B := (x + 1)*y
  have h : (-i*β^2) * (U₁ i β x y * U₂ i β x y) = β^8 * (4*A^2 + B^2) := by
    unfold U₁ U₂
    dsimp [A, B]
    linear_combination -β^8*(4*((x-6)*(x-13))^2 + ((x+1)*y)^2 +
      2*i*(x-6)*(x-13)*(x+1)*y)*hi
  constructor
  · rw [h]
    unfold U₀ U₃
    dsimp [A, B]
    rw [mul_pow (β^4*(x-13)) y, mul_pow (β^4) (x-13),
      ← pow_mul, show 4*2 = 8 by rfl, hβ, hxy, mul_pow (x + 1), hxy]
    ring
  · unfold U₁ U₂ U₀ U₃
    linear_combination β^6*(4*((x-6)*(x-13))^2 + ((x+1)*y)^2)*hi

theorem octic_model (i β x y : K) (hi : i^2 = -1) (hβ : β^8 = 2)
    (hxy : y^2 = x^3 - 59*x + 138) :
    (U₀ x)^8 + (U₃ β x y)^8 = (U₁ i β x y)^8 + (U₂ i β x y)^8 := by
  have ht : (-i*β^2)^4 = 2 := by
    rw [mul_pow, ← pow_mul, show 2*4 = 8 by rfl, hβ]
    linear_combination 2*(i^2-1)*hi
  obtain ⟨h₁,h₂⟩ := model i β x y hi hβ hxy
  exact quadrics _ _ _ _ _ ht h₁ h₂

/-- Over any field containing `i`, `β`, `η` with `i^2 = -1`, `β^8 = 2`, and
`η^8 = -1`, for `d = U₂ ≠ 0` the three coordinate ratios satisfy the affine
eighth-power identity. -/
theorem solution (i β η x y : K) (hi : i^2 = -1) (hβ : β^8 = 2) (hη : η^8 = -1)
    (hxy : y^2 = x^3 - 59*x + 138) (hd : U₂ i β x y ≠ 0) :
    (U₀ x / U₂ i β x y)^8 + (U₃ β x y / U₂ i β x y)^8 +
    (η * U₁ i β x y / U₂ i β x y)^8 = 1 :=
  affine _ _ _ _ _ hη hd (octic_model i β x y hi hβ hxy)

variable [CharZero K]

/-- Over any characteristic-zero field containing `i`, `β`, `η` with `i^2 = -1`,
`β^8 = 2`, and `η^8 = -1`, two curve points in the chart `U₂ ≠ 0` witness that
each of the three coordinate ratios changes value between the two points,
before exponentiation. -/
theorem distinct_values (i β η : K) (hi : i^2 = -1) (hβ : β^8 = 2) (hη : η^8 = -1) :
    ∃ x y u v : K,
      y^2 = x^3 - 59*x + 138 ∧ v^2 = u^3 - 59*u + 138 ∧
      U₂ i β x y ≠ 0 ∧ U₂ i β u v ≠ 0 ∧
      U₀ x / U₂ i β x y ≠ U₀ u / U₂ i β u v ∧
      U₃ β x y / U₂ i β x y ≠ U₃ β u v / U₂ i β u v ∧
      η * U₁ i β x y / U₂ i β x y ≠ η * U₁ i β u v / U₂ i β u v := by
  have ni : i ≠ 0 := by
    intro hz
    rw [hz] at hi
    norm_num at hi
  have nb : β ≠ 0 := by
    intro hz
    rw [hz] at hβ
    norm_num at hβ
  have ne : η ≠ 0 := by
    intro hz
    rw [hz] at hη
    norm_num at hη
  have np : U₂ i β (-1) 14 ≠ 0 := by
    unfold U₂
    norm_num [nb]
  have nq : U₂ i β 13 (28*β^4) ≠ 0 := by
    unfold U₂
    norm_num [ni, nb]
  refine ⟨-1, 14, 13, 28*β^4, by norm_num, ?_, np, nq, ?_, ?_, ?_⟩
  · rw [mul_pow, ← pow_mul, show 4*2 = 8 by rfl, hβ]
    norm_num
  · have h : U₀ (13 : K) ≠ 0 := by norm_num [U₀]
    simpa [show U₀ (-1 : K) = 0 by norm_num [U₀]] using
      (div_ne_zero h nq).symm
  · have h : U₃ β (-1) 14 ≠ 0 := by norm_num [U₃, nb]
    simpa [show U₃ β 13 (28*β^4) = 0 by norm_num [U₃]] using
      div_ne_zero h np
  · have hp : η * U₁ i β (-1) 14 / U₂ i β (-1) 14 = η*i := by
      apply (div_eq_iff np).mpr
      unfold U₁ U₂
      ring
    have hq : η * U₁ i β 13 (28*β^4) / U₂ i β 13 (28*β^4) = -(η*i) := by
      apply (div_eq_iff nq).mpr
      unfold U₁ U₂
      linear_combination -392*η*β^7*hi
    rw [hp, hq]
    intro he
    have hn : (2 : K) * (η*i) = 0 := by linear_combination he
    exact (mul_ne_zero (by norm_num) (mul_ne_zero ne ni)) hn

/-- The arithmetic contradiction for a smooth degree-four curve, given the
geometric upper bounds on intersections and the character lower bound. -/
theorem quartic_obstruction (A B F : ℚ) (ha : A ≤ 2 - 4)
    (hb : B ≤ 2) (hf : F ≤ 2) (hl : 3 * (4*4 + 2) ≤ 4*A + 3*B + 12*F) : False := by
  linarith


/-! ## The sign and quarter-turn average on primitive algebraic characters

A character of the octic is indexed by four entries in {1,...,7}.
The two sum tests imply the other odd-multiple tests by negation.
All weights below are integers. The inequality is doubled to remove the
denominators of the averages over the four indices and the six pairs.
-/

/-- Value of (-1)^n. -/
def signValue (n : ℕ) : ℤ := if n % 2 = 0 then 1 else -1

/-- Value of cos(π n / 2). -/
def quarterValue (n : ℕ) : ℤ := if n % 4 = 0 then 1 else if n % 4 = 2 then -1 else 0

/-- On tuples of sum 16, an opposite pair exists iff some entry pairs with a. -/
def galoisSign (a b c d : ℕ) : ℤ :=
  if a+b = 8 ∨ a+c = 8 ∨ a+d = 8 then 1 else -1

/-- Sum over the six unordered pairs, with complementary pairs retained. -/
def pairSum (f : ℕ → ℤ) (a b c d : ℕ) : ℤ :=
  f (a+b) + f (a+c) + f (a+d) + f (b+c) + f (b+d) + f (c+d)

/-- Twice the signed average 4A + 3B + 12F. -/
def weight (a b c d : ℕ) : ℤ :=
  2 * (signValue a + signValue b + signValue c + signValue d)
  + pairSum signValue a b c d + 4 * galoisSign a b c d * pairSum quarterValue a b c d

def tripleSum (a b c d : ℕ) : ℕ :=
  (3*a)%8 + (3*b)%8 + (3*c)%8 + (3*d)%8

def predictedWeight (a b c d : ℕ) : ℤ :=
  if a % 2 = 0 ∧ a%4 = b%4 ∧ a%4 = c%4 ∧ a%4 = d%4 then 38 else 6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem allWeights : ∀ a b c d : Fin 7,
    (a.val+1)+(b.val+1)+(c.val+1)+(d.val+1) = 16 →
    tripleSum (a.val+1) (b.val+1) (c.val+1) (d.val+1) = 16 →
    weight (a.val+1) (b.val+1) (c.val+1) (d.val+1) =
    predictedWeight (a.val+1) (b.val+1) (c.val+1) (d.val+1) := by
  decide +kernel

/-- Exact doubled weight of every primitive algebraic character.
This does not require the numerical ranks of the character spaces. -/
theorem character_weight (a b c d : ℕ)
    (ha : 1 ≤ a ∧ a ≤ 7) (hb : 1 ≤ b ∧ b ≤ 7)
    (hc : 1 ≤ c ∧ c ≤ 7) (hd : 1 ≤ d ∧ d ≤ 7)
    (hs : a + b + c + d = 16) (ht : tripleSum a b c d = 16) :
    weight a b c d = predictedWeight a b c d := by
  have H := allWeights ⟨a-1, by omega⟩ ⟨b-1, by omega⟩ ⟨c-1, by omega⟩ ⟨d-1, by omega⟩
  simp only [Nat.sub_add_cancel ha.1, Nat.sub_add_cancel hb.1,
    Nat.sub_add_cancel hc.1, Nat.sub_add_cancel hd.1] at H
  exact H hs ht

/-- Lower bound obtained after clearing denominators in the averages. -/
theorem character_inequality (a b c d : ℕ)
    (ha : 1 ≤ a ∧ a ≤ 7) (hb : 1 ≤ b ∧ b ≤ 7)
    (hc : 1 ≤ c ∧ c ≤ 7) (hd : 1 ≤ d ∧ d ≤ 7)
    (hs : a + b + c + d = 16) (ht : tripleSum a b c d = 16) :
    6 ≤ weight a b c d := by
  rw [character_weight a b c d ha hb hc hd hs ht]
  unfold predictedWeight
  split <;> norm_num

/-! ## Appendix A: The six finite character inequalities excluding degree six -/

/-- Average of an eighth root over odd multipliers {1,3,5,7}. -/
def oddAvg (n : ℕ) : ℤ := if n % 8 = 0 then 1 else if n % 8 = 4 then -1 else 0

/-- Dot product of a character with an exponent string. -/
def dot4 (a b c d u0 u1 u2 u3 : ℕ) : ℕ := a * u0 + b * u1 + c * u2 + d * u3

/-- Sum over the 8 permutations preserving the unordered partition {0,1} | {2,3}. -/
def pairSum8 (a b c d u0 u1 u2 u3 : ℕ) : ℤ :=
  oddAvg (dot4 a b c d u0 u1 u2 u3) + oddAvg (dot4 a b c d u0 u1 u3 u2) +
  oddAvg (dot4 a b c d u1 u0 u2 u3) + oddAvg (dot4 a b c d u1 u0 u3 u2) +
  oddAvg (dot4 a b c d u2 u3 u0 u1) + oddAvg (dot4 a b c d u2 u3 u1 u0) +
  oddAvg (dot4 a b c d u3 u2 u0 u1) + oddAvg (dot4 a b c d u3 u2 u1 u0)

/-- Sum over the 6 permutations fixing index 3. -/
def singleSum6 (a b c d u0 u1 u2 u3 : ℕ) : ℤ :=
  oddAvg (dot4 a b c d u0 u1 u2 u3) + oddAvg (dot4 a b c d u0 u2 u1 u3) +
  oddAvg (dot4 a b c d u1 u0 u2 u3) + oddAvg (dot4 a b c d u1 u2 u0 u3) +
  oddAvg (dot4 a b c d u2 u0 u1 u3) + oddAvg (dot4 a b c d u2 u1 u0 u3)

/-- Sum over the 2 permutations fixing indices 2 and 3. -/
def fixedSum2 (a b c d u0 u1 u2 u3 : ℕ) : ℤ :=
  oddAvg (dot4 a b c d u0 u1 u2 u3) + oddAvg (dot4 a b c d u1 u0 u2 u3)

/-- Combined predicate for the six cleared-denominator inequalities (D1), (D2), (S1)–(S4). -/
def sexticTestsHold (a b c d : ℕ) : Prop :=
  ((c + d) % 2 = 0 → galoisSign a b c d = 1 →
    40 ≤ 4 * pairSum8 a b c d 0 0 0 2 + 6 * pairSum8 a b c d 0 0 1 1 +
      2 * pairSum8 a b c d 0 0 1 5 + 2 * pairSum8 a b c d 0 0 2 2 +
      8 * pairSum8 a b c d 0 1 0 1 + 4 * pairSum8 a b c d 0 2 1 5 +
      3 * pairSum8 a b c d 0 4 0 4) ∧
  ((c + d) % 2 = 0 → galoisSign a b c d = signValue ((c + d) / 2) →
    24 ≤ 4 * pairSum8 a b c d 0 0 0 2 + 4 * pairSum8 a b c d 0 0 1 1 +
      3 * pairSum8 a b c d 0 0 2 2 + 4 * pairSum8 a b c d 0 2 3 7 +
      4 * pairSum8 a b c d 0 4 2 6) ∧
  (d % 2 = 0 → galoisSign a b c d = 1 →
    6 ≤ 3 * singleSum6 a b c d 0 0 1 1) ∧
  (d % 2 = 0 → galoisSign a b c d = signValue c →
    2 ≤ 2 * fixedSum2 a b c d 0 0 1 1 + 2 * fixedSum2 a b c d 0 2 4 2 +
      fixedSum2 a b c d 0 4 0 0) ∧
  (d % 2 = 0 →
    24 ≤ galoisSign a b c d * (2 * singleSum6 a b c d 0 0 0 0 +
      6 * singleSum6 a b c d 0 0 4 0 + 12 * singleSum6 a b c d 0 0 2 2)) ∧
  (d % 2 = 0 →
    galoisSign a b c d * singleSum6 a b c d 0 0 0 2 ≤
      8 * singleSum6 a b c d 0 0 0 1 + 5 * singleSum6 a b c d 0 0 0 2 +
      12 * singleSum6 a b c d 0 0 1 1 + 3 * singleSum6 a b c d 0 0 2 0 +
      6 * singleSum6 a b c d 0 0 2 1 +
      3 * galoisSign a b c d * singleSum6 a b c d 0 0 2 2)

instance (a b c d : ℕ) : Decidable (sexticTestsHold a b c d) := by
  unfold sexticTestsHold
  infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem allSexticTests : ∀ a b c d : Fin 7,
    (a.val+1)+(b.val+1)+(c.val+1)+(d.val+1) = 16 →
    tripleSum (a.val+1) (b.val+1) (c.val+1) (d.val+1) = 16 →
    sexticTestsHold (a.val+1) (b.val+1) (c.val+1) (d.val+1) := by
  decide +kernel

/-- Kernel-checked verification of all six Appendix A character inequalities
(D1), (D2), (S1)–(S4) across every primitive algebraic character of S_8. -/
theorem sextic_character_bounds (a b c d : ℕ)
    (ha : 1 ≤ a ∧ a ≤ 7) (hb : 1 ≤ b ∧ b ≤ 7)
    (hc : 1 ≤ c ∧ c ≤ 7) (hd : 1 ≤ d ∧ d ≤ 7)
    (hs : a + b + c + d = 16) (ht : tripleSum a b c d = 16) :
    sexticTestsHold a b c d := by
  have H := allSexticTests ⟨a-1, by omega⟩ ⟨b-1, by omega⟩ ⟨c-1, by omega⟩ ⟨d-1, by omega⟩
  simp only [Nat.sub_add_cancel ha.1, Nat.sub_add_cancel hb.1,
    Nat.sub_add_cancel hc.1, Nat.sub_add_cancel hd.1] at H
  exact H hs ht

end Octic

#print axioms Octic.quadrics
#print axioms Octic.gradients_independent
#print axioms Octic.model
#print axioms Octic.octic_model
#print axioms Octic.solution
#print axioms Octic.distinct_values
#print axioms Octic.quartic_obstruction
#print axioms Octic.character_weight
#print axioms Octic.character_inequality
#print axioms Octic.sextic_character_bounds
