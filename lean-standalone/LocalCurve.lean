module

public import Doubling
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
A direct construction of a local parametrization normalized by the invariant
differential. The local parameter conjugates duplication to z ↦ −2z.
-/
@[expose] public section
noncomputable section
namespace Octic.Analytic
open Set Filter Metric
open scoped Topology

private theorem local_inv {f : ℂ → ℂ} {a : ℂ} (ha : AnalyticAt ℂ f a)
    (hn : deriv f a ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (f a) ∧ g (f a) = a ∧
      (∀ᶠ z in 𝓝 (f a), f (g z) = z) ∧ (∀ᶠ x in 𝓝 a, g (f x) = x) := by
  have hl := ha.hasStrictDerivAt.eventually_left_inverse hn
  exact ⟨_, ha.analyticAt_localInverse hn, hl.self_of_nhds,
     ha.hasStrictDerivAt.eventually_right_inverse hn, hl⟩

private theorem local_sqrt {c : ℂ} (hc : P c ≠ 0) :
    ∃ s : ℂ → ℂ, AnalyticAt ℂ s c ∧ s c ≠ 0 ∧ ∀ᶠ x in 𝓝 c, s x ^ 2 = P x := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (P c) (by decide : 0 < 2)
  have bn : b ≠ 0 := by intro h; exact hc (by rw [← hb, h]; norm_num)
  have hd : deriv (fun z : ℂ => z ^ 2) b ≠ 0 := by
    change deriv ((fun x : ℂ => x) ^ 2) b ≠ 0
    rw [((hasDerivAt_id' b).pow 2).deriv]
    simp [bn]
  obtain ⟨g, hg, hg0, hgr, _⟩ := local_inv (by fun_prop) hd
  change AnalyticAt ℂ g (b ^ 2) at hg
  change g (b ^ 2) = b at hg0
  change ∀ᶠ z in 𝓝 (b ^ 2), g z ^ 2 = z at hgr
  rw [hb] at hg hg0 hgr
  exact ⟨g ∘ P, hg.comp (analyticP c), by rw [Function.comp_apply, hg0]; exact bn,
    (analyticP c).continuousAt.eventually hgr⟩

private theorem primitive {s : ℂ → ℂ} {c : ℂ}
    (hs : AnalyticAt ℂ s c) (hn : s c ≠ 0) :
    ∃ L : ℂ → ℂ, L c = 0 ∧ AnalyticAt ℂ L c ∧
      ∀ᶠ x in 𝓝 c, HasDerivAt L (s x)⁻¹ x := by
  have ha : AnalyticAt ℂ (fun x => (s x)⁻¹) c := by fun_prop
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    (Complex.analyticAt_iff_eventually_differentiableAt.mp ha)
  have hd : DifferentiableOn ℂ (fun x => (s x)⁻¹) (ball c r) :=
    fun x hx => (h (mem_ball.mp hx)).differentiableWithinAt
  obtain ⟨L,hL,hL'⟩ := hd.isExactOn_ball.with_val_at c 0
  have hh : ∀ᶠ x in 𝓝 c, HasDerivAt L (s x)⁻¹ x :=
    (eventually_mem_set.mpr (ball_mem_nhds c hr)).mono hL'
  exact ⟨L,hL,Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (hh.mono fun _ hx => hx.differentiableAt),hh⟩

private theorem linear_coord {c : ℂ} (hc : P c ≠ 0) (fix : R c = c) (mult : dR c = -2)
    {s : ℂ → ℂ} (hs : AnalyticAt ℂ s c) (hn : s c ≠ 0)
    (hsq : ∀ᶠ x in 𝓝 c, s x ^ 2 = P x) {L : ℂ → ℂ} (hL : L c = 0)
    (hL' : ∀ᶠ x in 𝓝 c, HasDerivAt L (s x)⁻¹ x) :
    ∀ᶠ x in 𝓝 c, L (R x) = -2 * L x := by
  have tend : Tendsto R (𝓝 c) (𝓝 c) := by
    simpa only [fix] using ((derivR hc).continuousAt.tendsto)
  have hv : ∀ᶠ x in 𝓝 c, dR x * s x - 2 * s (R x) ≠ 0 := by
    have hsR : ContinuousAt (fun x => s (R x)) c := by
      change Tendsto _ _ (𝓝 (s (R c)))
      rw [fix]
      exact hs.continuousAt.tendsto.comp tend
    have ha : ContinuousAt (fun x => dR x * s x - 2 * s (R x)) c :=
      ((analyticDR hc).continuousAt.mul hs.continuousAt).sub
        (continuousAt_const.mul hsR)
    apply ha.eventually_ne
    dsimp
    rw [fix, mult]
    intro hh
    apply hn
    linear_combination -hh / 4
  have he : ∀ᶠ x in 𝓝 c, ∃ d : ℂ, HasDerivAt (fun t => L (R t)) d x ∧
      HasDerivAt (fun t => -2 * L t) d x := by
    filter_upwards [hv, hsq, tend.eventually hsq, hL', tend.eventually hL',
      (analyticP c).continuousAt.eventually_ne hc, hs.continuousAt.eventually_ne hn,
      tend.eventually (hs.continuousAt.eventually_ne hn)] with x hx h1 h2 h3 h4 hp h5 h6
    have hsx : dR x * s x + 2 * s (R x) = 0 := by
      apply (mul_eq_zero.mp (show (dR x * s x - 2 * s (R x)) *
        (dR x * s x + 2 * s (R x)) = 0 from ?_)).resolve_left hx
      rw [mul_comm, ← sq_sub_sq, mul_pow, mul_pow, h1, h2, pullback hp]
      ring
    have hh : (s (R x))⁻¹ * dR x = -2 * (s x)⁻¹ := by
      field_simp
      linear_combination hsx
    refine ⟨-2 * (s x)⁻¹, ?_, h3.const_mul (-2)⟩
    rw [← hh]
    exact h4.comp x (derivR hp)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp he
  have ds (x) (hx : x ∈ ball c r) := h (mem_ball.mp hx)
  have ha := isOpen_ball.eqOn_of_deriv_eq (convex_ball c r).isPreconnected
    (f := fun t => L (R t)) (g := fun t => -2 * L t) (𝕜 := ℂ)
    (fun x hx => (ds x hx).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun x hx => (ds x hx).choose_spec.2.differentiableAt.differentiableWithinAt)
    (fun x hx => (ds x hx).choose_spec.1.deriv.trans (ds x hx).choose_spec.2.deriv.symm)
    (mem_ball_self hr) (by simp [fix,hL])
  filter_upwards [ball_mem_nhds c hr] with x hx using ha hx

/-- A noncritical local solution, with an explicit local inverse and
a contraction functional equation. -/
theorem local_chart :
    ∃ (c : ℂ) (g L : ℂ → ℂ), c ≠ 6 ∧ c ≠ -1 ∧ g 0 = c ∧ L c = 0 ∧
      AnalyticAt ℂ g 0 ∧ ContinuousAt L c ∧ (∀ᶠ x in 𝓝 c, g (L x) = x) ∧
      (∀ᶠ z in 𝓝 0, deriv g z ^ 2 = P (g z)) ∧
      (∀ᶠ z in 𝓝 0, R (g ((-2 : ℂ)⁻¹ * z)) = g z) := by
  obtain ⟨c,hc,fix,mult,h6,h1⟩ := fixed_point
  obtain ⟨s,hs,hn,hsq⟩ := local_sqrt hc
  obtain ⟨L,hL,hLa,hL'⟩ := primitive hs hn
  have conjR := linear_coord hc fix mult hs hn hsq hL hL'
  obtain ⟨g,hg,hg0,hgr,hgl⟩ := local_inv hLa (by
    rw [hL'.self_of_nhds.deriv]
    exact inv_ne_zero hn)
  rw [hL] at hg hg0 hgr
  have tg : Tendsto g (𝓝 0) (𝓝 c) := hg0 ▸ hg.continuousAt.tendsto
  refine ⟨c,g,L,h6,h1,hg0,hL,hg,hLa.continuousAt,hgl,?_,?_⟩
  · filter_upwards [hg.eventually_analyticAt, tg.eventually hsq, tg.eventually hL',
      tg.eventually (hs.continuousAt.eventually_ne hn), eventually_eventually_nhds.mpr hgr]
      with z hga hsqz hDz hnz hi
    have d := HasDerivAt.of_local_left_inverse hga.continuousAt hDz (inv_ne_zero hnz) hi
    rwa [d.deriv, inv_inv]
  · have tr : Tendsto R (𝓝 c) (𝓝 c) := by
      simpa only [fix] using ((derivR hc).continuousAt.tendsto)
    have sc : Tendsto (fun z : ℂ => (-2 : ℂ)⁻¹ * z) (𝓝 0) (𝓝 0) := by
      have ho : ContinuousAt (fun z : ℂ => (-2 : ℂ)⁻¹ * z) 0 := by fun_prop
      simpa only [mul_zero] using ho.tendsto
    filter_upwards [sc.eventually (tg.eventually (tr.eventually hgl)),
      sc.eventually (tg.eventually conjR), sc.eventually hgr] with z h f u
    rw [← h, f, u, mul_inv_cancel_left₀ (by norm_num : (-2 : ℂ) ≠ 0)]

end Octic.Analytic
end

