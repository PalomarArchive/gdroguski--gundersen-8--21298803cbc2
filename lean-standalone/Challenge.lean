module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Gundersen's Meromorphic Fermat Problem at Exponent Eight

These four unconditional statements accompany Grzegorz Roguski's paper
*Elliptic solutions at exponent eight and the 384 quartics on the Fermat octic*.
All statements below use only standard Lean and Mathlib vocabulary, with zero
unproven conjectures, nonstandard axioms, or custom definitions:

1. `Gundersen8.meromorphic_eight` resolves the exponent-eight case of
   Gundersen's Question 3.3 (published as Question 3.1 in CMFT 17, 2017;
   preprint arXiv:1509.02225) affirmatively on the whole complex plane `ℂ`.
   All three functions are meromorphic in Mathlib's normal form on `univ`,
   for each finite value `a : ℂ` all three functions avoid `a` outside a
   closed discrete set that may depend on `a`, and
   `f z ^ 8 + g z ^ 8 + h z ^ 8 = 1` holds both codiscretely and pointwise at
   every common analytic point.
2. `Gundersen8.meromorphic_eight_regular_witness` establishes that there exist
   two common analytic points `z, w : ℂ` at which each of `f`, `g`, and `h`
   changes value between the points (`f z ≠ f w`, `g z ≠ g w`, and `h z ≠ h w`).
3. `Gundersen8.quadrics_and_gradients` certifies over any characteristic-zero
   field `K`, given `θ : K` with `θ^4 = 2`, octic containment
   (`a^8 + b^8 = c^8 + d^8`) for solutions of `a^2 + b^2 = θ c d`,
   `c^2 + d^2 = θ a b` and linear independence of the two quadric gradients at
   every nonzero common zero.
4. `Gundersen8.weierstrass_octic_and_distinct_points` certifies over any
   characteristic-zero field `K` containing coefficients `i, β, η` satisfying
   `i^2 = -1`, `β^8 = 2`, and `η^8 = -1` that the explicit polynomial
   coordinate ratios on the affine Weierstrass cubic `y^2 = x^3 - 59 x + 138`
   satisfy the affine eighth-power identity wherever `U₂` is nonzero, and that
   there exist two curve points in that chart between which each coordinate
   ratio changes value, before exponentiation.
-/

public section
set_option autoImplicit false

open Filter Set

/-- Affirmative resolution of Gundersen's Question 3.3 (published Question 3.1)
at exponent eight on the whole complex plane `ℂ`, in `Mathlib` meromorphic
normal form: for each finite value, all three functions avoid that value
outside a closed discrete set that may depend on the value, and
`f z ^ 8 + g z ^ 8 + h z ^ 8 = 1` holds both codiscretely and at every common
analytic point. -/
theorem Gundersen8.meromorphic_eight :
    ∃ f g h : ℂ → ℂ,
      Meromorphic f ∧ Meromorphic g ∧ Meromorphic h ∧
      MeromorphicNFOn f univ ∧ MeromorphicNFOn g univ ∧ MeromorphicNFOn h univ ∧
      (∀ a : ℂ, ∀ᶠ z in codiscrete ℂ, f z ≠ a ∧ g z ≠ a ∧ h z ≠ a) ∧
      (∀ᶠ z in codiscrete ℂ, f z ^ 8 + g z ^ 8 + h z ^ 8 = 1) ∧
      (∀ z : ℂ, AnalyticAt ℂ f z → AnalyticAt ℂ g z → AnalyticAt ℂ h z →
        f z ^ 8 + g z ^ 8 + h z ^ 8 = 1) := by
  sorry

/-- Pointwise regular-point formulation of `Gundersen8.meromorphic_eight`:
supplies normal-form meromorphic functions `f, g, h` on `ℂ` satisfying
`f z ^ 8 + g z ^ 8 + h z ^ 8 = 1` at every common analytic point together with
the existence of two common analytic points `z, w : ℂ` at which each of `f`,
`g`, and `h` changes value between the points (`f z ≠ f w`, `g z ≠ g w`, and
`h z ≠ h w`). -/
theorem Gundersen8.meromorphic_eight_regular_witness :
    ∃ f g h : ℂ → ℂ,
      Meromorphic f ∧ Meromorphic g ∧ Meromorphic h ∧
      MeromorphicNFOn f univ ∧ MeromorphicNFOn g univ ∧ MeromorphicNFOn h univ ∧
      (∀ z : ℂ, AnalyticAt ℂ f z → AnalyticAt ℂ g z → AnalyticAt ℂ h z →
        f z ^ 8 + g z ^ 8 + h z ^ 8 = 1) ∧
      ∃ z w : ℂ,
        AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z ∧ AnalyticAt ℂ h z ∧
        AnalyticAt ℂ f w ∧ AnalyticAt ℂ g w ∧ AnalyticAt ℂ h w ∧
        f z ≠ f w ∧ g z ≠ g w ∧ h z ≠ h w := by
  sorry

/-- Octic containment and Jacobian gradient-independence certificate for the
quadric equations `a^2 + b^2 = θ c d`, `c^2 + d^2 = θ a b` over any
characteristic-zero field `K` given `θ : K` with `θ^4 = 2`: every common zero
satisfies `a^8 + b^8 = c^8 + d^8`, and the two quadric gradients are linearly
independent at every nonzero common zero. -/
theorem Gundersen8.quadrics_and_gradients
    {K : Type*} [Field K] [CharZero K] (θ a b c d : K) (hθ : θ ^ 4 = 2)
    (h₁ : a ^ 2 + b ^ 2 = θ * (c * d)) (h₂ : c ^ 2 + d ^ 2 = θ * (a * b)) :
    a ^ 8 + b ^ 8 = c ^ 8 + d ^ 8 ∧
      (¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) →
        ∀ L M : K,
          2 * L * a = M * θ * b → 2 * L * b = M * θ * a →
          2 * M * c = L * θ * d → 2 * M * d = L * θ * c →
          L = 0 ∧ M = 0) := by
  sorry

/-- Over any characteristic-zero field `K` containing coefficients `i, β, η`
satisfying `i^2 = -1`, `β^8 = 2`, and `η^8 = -1`, the coordinate ratios on
`y^2 = x^3 - 59 x + 138` satisfy the affine eighth-power identity wherever
`U₂ x y ≠ 0`, and there exist two curve points in that chart between which
each coordinate ratio changes value, before exponentiation. -/
theorem Gundersen8.weierstrass_octic_and_distinct_points
    {K : Type*} [Field K] [CharZero K] (i β η : K)
    (hi : i ^ 2 = -1) (hβ : β ^ 8 = 2) (hη : η ^ 8 = -1) :
    let U₀ : K → K := fun x => -8 * (x - 6) * (x + 1)
    let U₁ : K → K → K := fun x y => -2 * i * β ^ 3 * (x - 6) * (x - 13) - β ^ 3 * (x + 1) * y
    let U₂ : K → K → K := fun x y => -2 * β ^ 3 * (x - 6) * (x - 13) - i * β ^ 3 * (x + 1) * y
    let U₃ : K → K → K := fun x y => β ^ 4 * (x - 13) * y
    (∀ x y : K, y ^ 2 = x ^ 3 - 59 * x + 138 → U₂ x y ≠ 0 →
      (U₀ x / U₂ x y) ^ 8 + (U₃ x y / U₂ x y) ^ 8 + (η * U₁ x y / U₂ x y) ^ 8 = 1) ∧
    (∃ x y u v : K,
      y ^ 2 = x ^ 3 - 59 * x + 138 ∧ v ^ 2 = u ^ 3 - 59 * u + 138 ∧
      U₂ x y ≠ 0 ∧ U₂ u v ≠ 0 ∧
      U₀ x / U₂ x y ≠ U₀ u / U₂ u v ∧
      U₃ x y / U₂ x y ≠ U₃ u v / U₂ u v ∧
      η * U₁ x y / U₂ x y ≠ η * U₁ u v / U₂ u v) := by
  sorry

end
