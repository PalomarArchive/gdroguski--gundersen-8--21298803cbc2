module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
The duplication map on the abscissa of y²=x³−59x+138. Its finite fixed
points have multiplier −2. The differential identity lets us linearize it
analytically without having to prescribe the invariants of a period lattice.
-/
@[expose] public section
noncomputable section
namespace Octic.Analytic
open Set Filter
open scoped Topology

def P (x : ℂ) : ℂ := x^3 - 59*x + 138
def D (x : ℂ) : ℂ := 3*x^4 - 354*x^2 + 1656*x - 3481
def R (x : ℂ) : ℂ := x - D x / (4*P x)
def dR (x : ℂ) : ℂ := -2 + D x * (3*x^2-59) / (4*(P x)^2)

theorem analyticP (x : ℂ) : AnalyticAt ℂ P x := by
  unfold P
  fun_prop

theorem analyticDR {x : ℂ} (hx : P x ≠ 0) : AnalyticAt ℂ dR x := by
  unfold dR D P at *
  fun_prop (disch := simp [hx])

theorem derivR {x : ℂ} (hx : P x ≠ 0) : HasDerivAt R (dR x) x := by
  have hp : HasDerivAt P (3*x^2-59) x := by
    unfold P
    convert (((hasDerivAt_id' x).pow 3).sub ((hasDerivAt_id' x).const_mul 59)).add_const 138 using 1
    ring
  have hd : HasDerivAt D (12*P x) x := by
    unfold D P
    convert (((((hasDerivAt_id' x).pow 4).const_mul 3).sub
      (((hasDerivAt_id' x).pow 2).const_mul 354)).add
        ((hasDerivAt_id' x).const_mul 1656)).sub_const 3481 using 1
    ring
  unfold R dR
  convert (hasDerivAt_id' x).sub (hd.div (hp.const_mul 4) (by exact mul_ne_zero (by norm_num) hx)) using 1
  field_simp
  ring

theorem pullback {x : ℂ} (hx : P x ≠ 0) : (dR x)^2 * P x = 4 * P (R x) := by
  rw [show P (R x) = R x ^ 3 - 59 * R x + 138 from rfl]
  unfold R dR
  field_simp
  unfold D P
  ring

open Polynomial in
theorem fixed_point : ∃ c : ℂ, P c ≠ 0 ∧ R c = c ∧ dR c = -2 ∧ c ≠ 6 ∧ c ≠ -1 := by
  let d : Polynomial ℂ := 3*X^4 - 354*X^2 + 1656*X - 3481
  have hd (x : ℂ) : d.eval x = D x := by simp [d, D]
  have h : d.degree ≠ 0 := by
    intro h0
    have e : d.eval 0 = d.eval 1 := by rw [eq_C_of_degree_eq_zero h0]; simp
    rw [hd, hd] at e
    norm_num [D] at e
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root d h
  have hD : D c = 0 := (hd c).symm.trans hc
  have hp : P c ≠ 0 := by
    intro hpc
    have hb : (3*c^2 - 236)*D c + (-9*c^3 + 1239*c - 3726)*P c = 307328 := by
      unfold D P
      ring
    rw [hpc,hD] at hb
    norm_num at hb
  refine ⟨c,hp,by simp [R,hD],by simp [dR,hD],?_,?_⟩
  · intro h6
    rw [h6] at hD
    norm_num [D] at hD
  · intro h1
    rw [h1] at hD
    norm_num [D] at hD

theorem meromorphicR {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z) :
    MeromorphicAt (fun w => R (f w)) z := by
  unfold R D P
  fun_prop

end Octic.Analytic
end

