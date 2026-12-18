module

public import CurveFunctions
public import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Gundersen's Question 3.3, exponent eight

The proof takes place on the complex plane. Equalities of meromorphic functions
are expressed off a closed discrete exceptional set. Nonconstancy is required
even after changing representatives there. The final statements also supply
normal representatives, pointwise equality at every common analytic point, and
the existence of two common analytic points at which each of `f`, `g`, and `h`
changes value between the points.
-/
@[expose] public section
noncomputable section
namespace Octic.Analytic
open Filter Set
open scoped Topology

theorem raw_solution :
    ∃ f g h : ℂ → ℂ, Meromorphic f ∧ Meromorphic g ∧ Meromorphic h ∧
      (∀ a : ℂ, ∀ᶠ z in codiscrete ℂ, f z ≠ a ∧ g z ≠ a ∧ h z ≠ a) ∧
      (∀ᶠ z in codiscrete ℂ, f z ^ 8 + g z ^ 8 + h z ^ 8 = 1) := by
  obtain ⟨X,Y,L,c,hX,hY,ha,h0,h6,h1,hl,ht,hi,he⟩ := curve
  obtain ⟨β,hβ⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) (by decide : 0 < 8)
  obtain ⟨η,hη⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (by decide : 0 < 8)
  have bn : β ≠ 0 := by intro hh; rw [hh] at hβ; norm_num at hβ
  have en : η ≠ 0 := by intro hh; rw [hh] at hη; norm_num at hη
  let f := fun z => U₁ Complex.I β (X z) (Y z) / U₀ (X z)
  let g := fun z => U₂ Complex.I β (X z) (Y z) / U₀ (X z)
  let h := fun z => η * U₃ β (X z) (Y z) / U₀ (X z)
  have mf : Meromorphic f := by
    intro z
    have := hX z
    have := hY z
    unfold f U₁ U₀
    fun_prop
  have mg : Meromorphic g := by
    intro z
    have := hX z
    have := hY z
    unfold g U₂ U₀
    fun_prop
  have mh : Meromorphic h := by
    intro z
    have := hX z
    have := hY z
    unfold h U₃ U₀
    fun_prop
  refine ⟨f,g,h,mf,mg,mh,?_,?_⟩
  · intro a
    have fn : ∀ k : ℂ, ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = k := by
      intro k hk
      apply (ratio_nonconstant ha h0 h6 h1 hl ht hi he
          (fun x => -2*Complex.I*β^3*(x-6)*(x-13))
          (fun x => -(β^3*(x+1))) (by intro x; fun_prop) (by intro x; fun_prop)
          (by norm_num [P,bn,Complex.I_ne_zero]) k)
      filter_upwards [hk] with z hz
      rw [← hz]
      dsimp [f,U₁]
      ring
    have gn : ∀ k : ℂ, ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z = k := by
      intro k hk
      apply (ratio_nonconstant ha h0 h6 h1 hl ht hi he
          (fun x => -2*β^3*(x-6)*(x-13))
          (fun x => -(Complex.I*β^3*(x+1))) (by intro x; fun_prop) (by intro x; fun_prop)
          (by norm_num [P,bn]) k)
      filter_upwards [hk] with z hz
      rw [← hz]
      dsimp [g,U₂]
      ring
    have hn : ∀ k : ℂ, ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), h z = k := by
      intro k hk
      apply (ratio_nonconstant ha h0 h6 h1 hl ht hi he
          (fun _ => 0) (fun x => η*(β^4*(x-13))) (by intro x; fun_prop) (by intro x; fun_prop)
          (by norm_num [P,bn,en]) k)
      filter_upwards [hk] with z hz
      rw [← hz]
      dsimp [h,U₃]
      ring
    exact (discrete_fibers mf fn a).and
      ((discrete_fibers mg gn a).and (discrete_fibers mh hn a))
  · have hm : Meromorphic (fun z => f z ^ 8 + g z ^ 8 + h z ^ 8 - 1) :=
      by
        intro z
        have := mf z
        have := mg z
        have := mh z
        fun_prop
    have hn : U₀ (X 0) ≠ 0 := by
      rw [h0]
      unfold U₀
      exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h6))
        (by intro hz; exact h1 (eq_neg_of_add_eq_zero_left hz))
    have hd : ContinuousAt (fun z => U₀ (X z)) 0 := by
      have := ha.continuousAt
      unfold U₀
      fun_prop
    refine (propagate hm ?_).mono fun _ hz => sub_eq_zero.mp hz
    filter_upwards [he, hd.eventually_ne hn] with z hz hnz
    have eq := octic_model Complex.I β (X z) (Y z) Complex.I_sq hβ hz
    have alt : U₁ Complex.I β (X z) (Y z) ^ 8 + U₂ Complex.I β (X z) (Y z) ^ 8 =
        U₃ β (X z) (Y z) ^ 8 + U₀ (X z) ^ 8 := eq.symm.trans (add_comm _ _)
    exact sub_eq_zero.mpr (affine _ _ _ _ _ hη hnz alt)

private theorem regular_value {f g h : ℂ → ℂ}
    (eq : ∀ᶠ z in codiscrete ℂ, f z ^ 8 + g z ^ 8 + h z ^ 8 = 1)
    (z : ℂ) (fa : AnalyticAt ℂ f z) (ga : AnalyticAt ℂ g z) (ha : AnalyticAt ℂ h z) :
    f z ^ 8 + g z ^ 8 + h z ^ 8 = 1 := by
  have hc : ContinuousAt (fun w => f w ^ 8 + g w ^ 8 + h w ^ 8) z :=
    ((fa.continuousAt.pow 8).add (ga.continuousAt.pow 8)).add (ha.continuousAt.pow 8)
  exact tendsto_nhds_unique_of_eventuallyEq
    (hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z))
    tendsto_const_nhds (eq.filter_mono (nhdsNE_le_codiscrete z))

end Octic.Analytic

open Filter Set
open scoped Topology

/-- Gundersen's Question 3.3, the exponent-eight case (arXiv:1509.02225).
All three functions are meromorphic in normal form on the whole complex plane.
For each finite value, all three functions avoid that value outside a closed
discrete set that may depend on the value. In particular no function is constant
even after changing its values at poles. The equation holds both codiscretely
and at every common analytic point. -/
theorem Gundersen.meromorphic_eight :
    ∃ f g h : ℂ → ℂ,
      Meromorphic f ∧ Meromorphic g ∧ Meromorphic h ∧
      MeromorphicNFOn f univ ∧ MeromorphicNFOn g univ ∧ MeromorphicNFOn h univ ∧
      (∀ a : ℂ, ∀ᶠ z in codiscrete ℂ, f z ≠ a ∧ g z ≠ a ∧ h z ≠ a) ∧
      (∀ᶠ z in codiscrete ℂ, f z ^ 8 + g z ^ 8 + h z ^ 8 = 1) ∧
      (∀ z : ℂ, AnalyticAt ℂ f z → AnalyticAt ℂ g z → AnalyticAt ℂ h z →
        f z ^ 8 + g z ^ 8 + h z ^ 8 = 1) := by
  obtain ⟨f,g,h,mf,mg,mh,nc,eq⟩ := Octic.Analytic.raw_solution
  let F := toMeromorphicNFOn f univ
  let G := toMeromorphicNFOn g univ
  let H := toMeromorphicNFOn h univ
  have nf : MeromorphicNFOn F univ := meromorphicNFOn_toMeromorphicNFOn f univ
  have ng : MeromorphicNFOn G univ := meromorphicNFOn_toMeromorphicNFOn g univ
  have nh : MeromorphicNFOn H univ := meromorphicNFOn_toMeromorphicNFOn h univ
  have ef : f =ᶠ[codiscrete ℂ] F := toMeromorphicNFOn_eqOn_codiscrete mf.meromorphicOn
  have eg : g =ᶠ[codiscrete ℂ] G := toMeromorphicNFOn_eqOn_codiscrete mg.meromorphicOn
  have eh : h =ᶠ[codiscrete ℂ] H := toMeromorphicNFOn_eqOn_codiscrete mh.meromorphicOn
  have eq' : ∀ᶠ z in codiscrete ℂ, F z ^ 8 + G z ^ 8 + H z ^ 8 = 1 := by
    filter_upwards [ef,eg,eh,eq] with z hf hg hh hx
    rwa [← hf, ← hg, ← hh]
  refine ⟨F,G,H,meromorphicOn_univ.mp nf.meromorphicOn,meromorphicOn_univ.mp ng.meromorphicOn,
    meromorphicOn_univ.mp nh.meromorphicOn,nf,ng,nh,?_,eq',Octic.Analytic.regular_value eq'⟩
  intro a
  filter_upwards [ef,eg,eh,nc a] with z hf hg hh hx
  rwa [← hf, ← hg, ← hh]

/-- Pointwise regular-point consequence of `Gundersen.meromorphic_eight`:
exhibits three normal-form meromorphic functions on `ℂ` satisfying
`f z ^ 8 + g z ^ 8 + h z ^ 8 = 1` at every common analytic point together
with the existence of two common analytic points `z, w : ℂ` at which each of
`f`, `g`, and `h` changes value between the points. -/
theorem Gundersen.meromorphic_eight_regular_witness :
    ∃ f g h : ℂ → ℂ,
      Meromorphic f ∧ Meromorphic g ∧ Meromorphic h ∧
      MeromorphicNFOn f univ ∧ MeromorphicNFOn g univ ∧ MeromorphicNFOn h univ ∧
      (∀ z : ℂ, AnalyticAt ℂ f z → AnalyticAt ℂ g z → AnalyticAt ℂ h z →
        f z ^ 8 + g z ^ 8 + h z ^ 8 = 1) ∧
      ∃ z w : ℂ,
        AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z ∧ AnalyticAt ℂ h z ∧
        AnalyticAt ℂ f w ∧ AnalyticAt ℂ g w ∧ AnalyticAt ℂ h w ∧
        f z ≠ f w ∧ g z ≠ g w ∧ h z ≠ h w := by
  obtain ⟨f,g,h,mf,mg,mh,nf,ng,nh,hc,_,he⟩ := Gundersen.meromorphic_eight
  have good := (mf 0).eventually_analyticAt.and
    ((mg 0).eventually_analyticAt.and (mh 0).eventually_analyticAt)
  obtain ⟨w,fa,ga,ha⟩ := good.exists
  have H (a : ℂ) := (hc a).filter_mono (nhdsNE_le_codiscrete (0 : ℂ))
  obtain ⟨z,⟨fz,gz,hz⟩,⟨f',_,_⟩,⟨_,g',_⟩,_,_,h'⟩ :=
    (good.and ((H (f w)).and ((H (g w)).and (H (h w))))).exists
  exact ⟨f,g,h,mf,mg,mh,nf,ng,nh,he,z,w,fz,gz,hz,fa,ga,ha,f',g',h'⟩

#print axioms Gundersen.meromorphic_eight
#print axioms Gundersen.meromorphic_eight_regular_witness

end
