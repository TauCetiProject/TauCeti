/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Bayes.HamiltonianFlow
import TauCeti.Analysis.ODE.OneStep.Consistency

/-!
# Convergence of the leapfrog method

If the field `(q, p) ↦ (p, -g q)` of Hamilton's equations is Lipschitz, then `n` leapfrog steps with
step size `t / n` converge to its flow for time `t`, from every state of a real Banach space
(`LipschitzWith.tendsto_iterate_leapfrogStep`). The leapfrog method is a consistent one-step method
with a Lipschitz increment function, which gives the case `0 ≤ t`; the momentum flip reverses the
time.

## References

* N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the Hamiltonian Monte Carlo
  method*, Acta Numerica 27 (2018).
-/

public section

open Filter Topology
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → E} {K : ℝ≥0}

/-- The increment function of the leapfrog method. -/
private noncomputable def leapfrogIncrement (g : E → E) (z : E × E) (s : ℝ) : E × E :=
  (z.2 - (s / 2) • g z.1, -(2⁻¹ : ℝ) • (g z.1 + g (z.1 + s • (z.2 - (s / 2) • g z.1))))

private theorem leapfrogStep_eq_add_smul (g : E → E) (h : ℝ) (z : E × E) :
    leapfrogStep g h z = z + h • leapfrogIncrement g z h := by
  ext
  · simp [leapfrogStep_apply, leapfrogIncrement]
  · simp only [leapfrogStep_apply, leapfrogIncrement, Prod.snd_add, Prod.smul_snd]
    module

private theorem exists_lipschitzWith_leapfrogIncrement (hg : LipschitzWith K g) :
    ∃ L : ℝ≥0, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → LipschitzWith L fun z ↦ leapfrogIncrement g z s := by
  -- The position after the drift is Lipschitz in the state, with a constant for all steps `≤ 1`.
  have hsmul {c : ℝ} (hc : |c| ≤ 1) {A : ℝ≥0} {f : E × E → E} (hf : LipschitzWith A f) :
      LipschitzWith A fun z ↦ c • f z :=
    ((lipschitzWith_smul c).comp hf).weaken <|
      mul_le_of_le_one_left (zero_le) (NNReal.coe_le_coe.1 (by simpa using hc))
  have h₁ : LipschitzWith K fun z : E × E ↦ g z.1 := by
    simpa [Function.comp_def] using hg.comp LipschitzWith.prod_fst
  have hsub {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
      LipschitzWith (1 + K) fun z : E × E ↦ z.2 - (s / 2) • g z.1 :=
    LipschitzWith.prod_snd.sub (hsmul (by rw [abs_of_nonneg] <;> linarith) h₁)
  refine ⟨max (1 + K) (K + K * (1 + (1 + K))), fun s hs hs1 ↦ (hsub hs hs1).prodMk ?_⟩
  refine hsmul (by norm_num [abs_of_pos]) (h₁.add (hg.comp ?_))
  exact LipschitzWith.prod_fst.add (hsmul (by rwa [abs_of_nonneg hs]) (hsub hs hs1))

variable [CompleteSpace E]

private theorem tendsto_iterate_leapfrogStep_of_nonneg
    (hv : LipschitzWith K (separableHamiltonianField g)) {t : ℝ} (ht : 0 ≤ t) (z : E × E) :
    Tendsto (fun n : ℕ ↦ (leapfrogStep g (t / n))^[n] z) atTop
      (𝓝 (ODE.globalSolution (separableHamiltonianField g) hv z t)) := by
  have hg : LipschitzWith K g := hv.of_separableHamiltonianField
  have hgc : Continuous g := hg.continuous
  obtain ⟨L, hL⟩ := exists_lipschitzWith_leapfrogIncrement hg
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := exists_forall_norm_sub_oneStepSeq_le_of_consistent
    (f := fun _ ↦ separableHamiltonianField g) (Φ := fun _ ↦ leapfrogIncrement g)
    (y := ODE.globalSolution _ hv z) (a := 0) (b := t) one_pos
    ((ODE.isIntegralCurve_globalSolution _ hv z).isIntegralCurveOn _)
    (by unfold leapfrogIncrement; fun_prop)
    (fun _ u ↦ by ext <;> simp [leapfrogIncrement, ← two_smul ℝ]) (fun _ ↦ hL) (half_pos hε)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat t).eventually (ge_mem_nhds hδ)] with n hn hstep
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnode : meshNode 0 (fun _ ↦ t / n) n = t := by
    rw [meshNode_const, zero_add, mul_div_cancel₀ _ hn0]
  have hseq (k : ℕ) : oneStepSeq (fun _ ↦ leapfrogIncrement g) 0 (fun _ ↦ t / n) z k =
      (leapfrogStep g (t / n))^[k] z := by
    induction k with
    | zero => simp
    | succ k ih => rw [oneStepSeq_succ, ih, Function.iterate_succ_apply', leapfrogStep_eq_add_smul]
  have := h (fun _ ↦ t / n) n (fun _ _ ↦ ⟨by positivity, hstep⟩) hnode.le n le_rfl
  rw [hnode, ODE.globalSolution_zero, hseq] at this
  rw [dist_comm, dist_eq_norm]
  linarith

/-- **The leapfrog method converges to the flow of Hamilton's equations.** If the field
`(q, p) ↦ (p, -g q)` is Lipschitz, then `n` leapfrog steps with step size `t / n` converge to the
flow for time `t`, from every state and for every real `t`. -/
theorem _root_.LipschitzWith.tendsto_iterate_leapfrogStep
    (hv : LipschitzWith K (separableHamiltonianField g)) (t : ℝ) (z : E × E) :
    Tendsto (fun n : ℕ ↦ (leapfrogStep g (t / n))^[n] z) atTop
      (𝓝 (ODE.globalSolution (separableHamiltonianField g) hv z t)) := by
  rcases le_total 0 t with ht | ht
  · exact tendsto_iterate_leapfrogStep_of_nonneg hv ht z
  · -- Reverse the time: the momentum flip conjugates the step and the flow to their inverses.
    have hflip : Continuous (momentumFlip (E := E)) := by
      rw [funext momentumFlip_apply]
      fun_prop
    have h := (hflip.tendsto _).comp
      (tendsto_iterate_leapfrogStep_of_nonneg hv (neg_nonneg.2 ht) (momentumFlip z))
    rw [globalSolution_separableHamiltonianField_momentumFlip, neg_neg,
      momentumFlip_momentumFlip] at h
    refine h.congr fun n ↦ ?_
    rw [Function.comp_apply, momentumFlip_iterate_leapfrogStep, momentumFlip_momentumFlip, neg_div,
      neg_neg]

end TauCeti
