module

public import LocalCurve
public import Continuation
public import Octic
public import Mathlib.Analysis.Meromorphic.IsolatedZeros

/-!
The germ on the cubic gives a global meromorphic solution. The identity
principle propagates identities as equalities off discrete sets. A nonzero
analytic germ in the abscissa cannot vanish identically after substitution,
since the abscissa has a local inverse.
-/

@[expose] public section
noncomputable section
namespace Octic.Analytic
open Set Filter
open scoped Topology

/-- The abscissa and its derivative give a nonconstant meromorphic
parametrization in a neighborhood of zero, extending to the whole plane. -/
theorem curve :
    ∃ (X Y L : ℂ → ℂ) (c : ℂ), Meromorphic X ∧ Meromorphic Y ∧
      AnalyticAt ℂ X 0 ∧ X 0 = c ∧ c ≠ 6 ∧ c ≠ -1 ∧
      L c = 0 ∧ ContinuousAt L c ∧ (∀ᶠ x in 𝓝 c, X (L x) = x) ∧
      (∀ᶠ z in 𝓝 0, Y z ^ 2 = P (X z)) := by
  obtain ⟨c,g,L,h6,h1,hg0,hL,ha,hl,hi,he,hr⟩ := local_chart
  obtain ⟨X,hX,eq⟩ := globalize ha hr
  have ht : Tendsto L (𝓝 c) (𝓝 0) := by simpa only [hL] using hl.tendsto
  refine ⟨X,deriv X,L,c,hX,hX.deriv,ha.congr eq.symm,eq.eq_of_nhds.trans hg0,
    h6,h1,hL,hl,?_,?_⟩
  · filter_upwards [ht.eventually eq, hi] with x hx hx' using hx.trans hx'
  · filter_upwards [eq,eq.deriv,he] with z h1 h2 h3
    rw [h2, h1, h3]

/-- A meromorphic identity on a germ determines the identity on the plane. -/
theorem propagate {f : ℂ → ℂ} (hf : Meromorphic f)
    (h0 : ∀ᶠ z in 𝓝 0, f z = 0) :
    ∀ᶠ z in codiscrete ℂ, f z = 0 := by
  rw [eventually_codiscrete_iff_forall_eventually_nhdsNE]
  intro z
  exact meromorphicOrderAt_eq_top_iff.mp
    (hf.meromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected
      isPreconnected_univ (mem_univ 0) (mem_univ z)
      (meromorphicOrderAt_eq_top_iff.mpr (h0.filter_mono nhdsWithin_le_nhds)))

/-- Failure to be constant even as a punctured germ implies discrete fibers. -/
theorem discrete_fibers {f : ℂ → ℂ} (hf : Meromorphic f)
    (h : ∀ k : ℂ, ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = k) (k : ℂ) :
    ∀ᶠ z in codiscrete ℂ, f z ≠ k := by
  have hm : Meromorphic (fun z => f z - k) := hf.sub (Meromorphic.const k)
  rw [eventually_codiscrete_iff_forall_eventually_nhdsNE]
  intro z
  have hn : meromorphicOrderAt (fun z => f z - k) 0 ≠ ⊤ := by
    intro ht
    apply h k
    exact (meromorphicOrderAt_eq_top_iff.mp ht).mono fun _ hz => sub_eq_zero.mp hz
  have h' := hm.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ 0) (mem_univ z) hn
  have hu := (hm z).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (mt meromorphicOrderAt_eq_top_iff.mpr h')
  filter_upwards [hu] with w hw using sub_ne_zero.mp hw

private lemma extend_germ {f : ℂ → ℂ} (hf : ContinuousAt f 0)
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0) : ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
  have h0 : f 0 = 0 := tendsto_nhds_unique_of_eventuallyEq
    (hf.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
    (show f =ᶠ[𝓝[≠] (0 : ℂ)] (fun _ => 0) from h)
  filter_upwards [eventually_nhdsWithin_iff.mp h] with z hz
  by_cases h' : z = 0
  · exact h' ▸ h0
  · exact hz h'

/-- The squared numerator at x=-1 detects nonconstancy without requiring a
global surjectivity theorem for the parametrization. -/
theorem ratio_nonconstant {X Y L : ℂ → ℂ} {c : ℂ}
    (ha : AnalyticAt ℂ X 0) (h0 : X 0 = c) (h6 : c ≠ 6) (h1 : c ≠ -1)
    (hl : L c = 0) (ht : ContinuousAt L c) (hi : ∀ᶠ x in 𝓝 c, X (L x) = x)
    (he : ∀ᶠ z in 𝓝 0, Y z ^ 2 = P (X z))
    (A B : ℂ → ℂ) (hA : ∀ x, AnalyticAt ℂ A x) (hB : ∀ x, AnalyticAt ℂ B x)
    (test : A (-1) ^ 2 ≠ (B (-1)) ^ 2 * P (-1)) (k : ℂ) :
    ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), (A (X z) + B (X z) * Y z) / U₀ (X z) = k := by
  let F : ℂ → ℂ := fun x => (k * U₀ x - A x)^2 - (B x)^2 * P x
  have hF (x : ℂ) : AnalyticAt ℂ F x := by
    have := hA x
    have := hB x
    unfold F U₀ P
    fun_prop
  have hn : U₀ (X 0) ≠ 0 := by
    rw [h0]
    unfold U₀
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h6))
      (by intro h; exact h1 (eq_neg_of_add_eq_zero_left h))
  have hd : ContinuousAt (fun z => U₀ (X z)) 0 := by
    have := ha.continuousAt
    unfold U₀
    fun_prop
  intro hk
  have hg : ∀ᶠ z in 𝓝 (0 : ℂ), F (X z) = 0 := by
    apply extend_germ ((hF _).comp ha).continuousAt
    filter_upwards [hk, (hd.eventually_ne hn).filter_mono nhdsWithin_le_nhds,
      he.filter_mono nhdsWithin_le_nhds] with z hz hw hP
    have hb : k * U₀ (X z) - A (X z) = B (X z) * Y z := by
      rw [← (div_eq_iff hw).mp hz]
      ring
    dsimp only [F, Function.comp_apply]
    rw [hb, mul_pow, hP, sub_self]
  have tend : Tendsto L (𝓝 c) (𝓝 0) := by simpa only [hl] using ht.tendsto
  have hh : F =ᶠ[𝓝 c] (fun _ => 0) := by
    filter_upwards [tend.eventually hg, hi] with x hx h'
    rwa [h'] at hx
  have hall := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (f := F) (g := fun _ => 0) (fun x _ => hF x) (fun _ _ => analyticAt_const)
    isPreconnected_univ (mem_univ c) hh
  have heq : F (-1) = 0 := hall (mem_univ (-1 : ℂ))
  apply test
  simpa [F,U₀] using sub_eq_zero.mp heq

end Octic.Analytic
end

