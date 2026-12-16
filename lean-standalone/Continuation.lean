module

public import Doubling

/-!
Glue a local germ satisfying a duplication law by iterating the rational
map. On any fixed disc the iterates eventually agree as actual functions.
-/
@[expose] public section
noncomputable section
namespace Octic.Analytic
open Set Filter Metric
open scoped Topology

private theorem iterate_meromorphic (n : ℕ) {f : ℂ → ℂ} {z : ℂ} (h : MeromorphicAt f z) :
    MeromorphicAt (fun w => R^[n] (f w)) z := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact meromorphicR ih

theorem globalize {g : ℂ → ℂ} (ha : AnalyticAt ℂ g 0)
    (h : ∀ᶠ z in 𝓝 0, R (g ((-2 : ℂ)⁻¹ * z)) = g z) :
    ∃ X : ℂ → ℂ, Meromorphic X ∧ X =ᶠ[𝓝 0] g := by
  obtain ⟨r, hr, hg⟩ := Metric.eventually_nhds_iff.mp
    (ha.eventually_analyticAt.and h)
  let u := (-2 : ℂ)⁻¹
  have hu : ‖u‖ < 1 := by norm_num [u, norm_inv]
  let F : ℕ → ℂ → ℂ := fun n z => R^[n] (g (u^n * z))
  have small (z : ℂ) : ∃ n : ℕ, ‖u^n * z‖ < r := by
    have hh : Tendsto (fun n : ℕ => u^n * z) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hu).mul_const z
    exact (hh.norm.eventually (gt_mem_nhds (by simpa using hr : ‖(0 : ℂ)‖ < r))).exists
  have step (z : ℂ) (n : ℕ) (hn : ‖u^n * z‖ < r) :
      F (n+1) z = F n z ∧ ‖u^(n+1) * z‖ < r := by
    have he := (hg (show dist (u^n * z) 0 < r by simpa using hn)).2
    constructor
    · simp only [F, Function.iterate_succ_apply, pow_succ', mul_assoc]
      exact congrArg (R^[n]) he
    · rw [pow_succ', mul_assoc, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hu.le) hn
  have stable (z : ℂ) (n : ℕ) (hn : ‖u^n * z‖ < r) (m : ℕ) (hm : n ≤ m) :
      F m z = F n z ∧ ‖u^m * z‖ < r := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨rfl,hn⟩
    | succ m _ ih =>
      have q := step z m ih.2
      exact ⟨q.1.trans ih.1,q.2⟩
  choose N hN using small
  let X := fun z => F (N z) z
  have eqn (z : ℂ) (n : ℕ) (hn : ‖u^n * z‖ < r) : X z = F n z := by
    rcases le_total n (N z) with hle | hle
    · exact (stable z n hn _ hle).1
    · exact (stable z _ (hN z) n hle).1.symm
  refine ⟨X,?_,?_⟩
  · intro z
    let n := N z
    have hn : ‖u^n * z‖ < r := hN z
    have ha' := (hg (show dist (u^n * z) 0 < r by simpa using hn)).1
    have hg' : AnalyticAt ℂ (fun w => g (u^n * w)) z := ha'.comp
      (show AnalyticAt ℂ (fun w => u^n * w) z by fun_prop)
    apply (iterate_meromorphic n hg'.meromorphicAt).congr
    have ht : ContinuousAt (fun w : ℂ => ‖u^n * w‖) z := by fun_prop
    refine EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
    filter_upwards [ht.eventually (gt_mem_nhds hn)] with w hw using (eqn w n hw).symm
  · filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
    have h0 := eqn z 0 (by simpa [mem_ball] using hz)
    simpa [F] using h0

end Octic.Analytic
end

