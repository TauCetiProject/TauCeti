/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import Mathlib.Analysis.Normed.Group.Ultra

import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Limits of controlled cocycle primitives

For an action with continuous scalar maps on a complete ultrametric additive group, bounded
corrections tending to zero can be summed without increasing their common norm bound. If the
coboundaries of the partial sums converge pointwise to a cochain, their sum is its exact primitive.

`summable_and_d0_tsum_eq_and_norm_le` certifies summability, exactness and the bound on the sum.
It needs neither a topology on the acting type nor compactness.

`exists_controlled_corrections` constructs geometrically controlled corrections from a one-step
approximation estimate. `exists_d0_eq_and_norm_le_of_approx_preimage_norm_le` turns a uniformly
contracting one-step estimate into an exact bounded primitive.
`subsingleton_H1_of_approx_preimage_norm_le` gives the resulting vanishing criterion when the
acting monoid is compact.

This is the completeness argument used in Tate's calculation of continuous first cohomology.
It applies to successive corrections of a cocycle; independently chosen primitives of
approximating cochains need not form a Cauchy sequence.

## References

* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §14.3,
  Lemma 14.3.1 and Proposition 14.3.2.
* `ContinuousLinearMap.exists_preimage_norm_le` in `Mathlib.Analysis.Normed.Operator.Banach`
  is the Banach-space analogue of the successive-residual iteration and correction sum.
-/

public section

open Filter Topology

namespace TauCeti.ContCohomology

section Limits

variable {G E : Type*} [NormedAddCommGroup E] [DistribSMul G E] [IsUltrametricDist E]

/-- Bounded corrections tending to zero in complete ultrametric coefficients are summable.
If their partial coboundaries converge pointwise to `f`, the sum has coboundary `f` and norm
at most their common bound `B`. Only continuity of each scalar map is required. -/
theorem summable_and_d0_tsum_eq_and_norm_le [CompleteSpace E] [ContinuousConstSMul G E]
    {f : G → E} {u : ℕ → E} {B : ℝ} (hu₀ : Tendsto u atTop (𝓝 0))
    (hu : ∀ n, ‖u n‖ ≤ B)
    (hf : ∀ g, Tendsto (fun n ↦ d0 G E (∑ k ∈ Finset.range n, u k) g) atTop (𝓝 (f g))) :
    Summable u ∧ d0 G E (∑' n, u n) = f ∧ ‖∑' n, u n‖ ≤ B := by
  have hB : 0 ≤ B := (norm_nonneg (u 0)).trans (hu 0)
  have hsum : Summable u :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (by simpa only [Nat.cofinite_eq_atTop] using hu₀)
  refine ⟨hsum, ?_, IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hB hu⟩
  funext g
  have hd : Tendsto (fun n ↦ d0 G E (∑ k ∈ Finset.range n, u k) g)
      atTop (𝓝 (d0 G E (∑' n, u n) g)) := by
    simpa only [d0_apply] using
      (hsum.hasSum.tendsto_sum_nat.const_smul g).sub hsum.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hd (hf g)

end Limits

section Approximation

variable {G E : Type*} [SeminormedAddCommGroup E]
  [Mul G] [Nonempty G] [TopologicalSpace G] [DistribSMul G E] [IsScalarTower G G E]

/-- A one-step estimate with primitive bound `C * R` and residual bound `R * q` constructs
corrections whose norms are bounded by `(C * B) * q^n` and whose partial-sum residuals are
bounded uniformly by `B * q^n`, for a cocycle initially bounded by `B`.
Only continuity of each orbit is required, and the coefficients may be seminormed. -/
theorem exists_controlled_corrections (hcont : ∀ b : E, Continuous (fun g : G ↦ g • b))
    {f : G → E} (hf : f ∈ Z1 G E) {q C B : ℝ} (hfB : ∀ g, ‖f g‖ ≤ B)
    (happrox : ∀ (c : G → E), c ∈ Z1 G E → ∀ R : ℝ, 0 ≤ R → (∀ g, ‖c g‖ ≤ R) →
      ∃ u : E, ‖u‖ ≤ C * R ∧ ∀ g, ‖c g - d0 G E u g‖ ≤ R * q) :
    ∃ u : ℕ → E, (∀ n, ‖u n‖ ≤ (C * B) * q ^ n) ∧
      ∀ n g, ‖f g - d0 G E (∑ k ∈ Finset.range n, u k) g‖ ≤ B * q ^ n := by
  classical
  obtain ⟨v, -, hres⟩ := happrox 0 (zero_mem _) 1 zero_le_one (by simp)
  have hq : 0 ≤ q := by
    simpa using (norm_nonneg _).trans (hres (Classical.arbitrary G))
  have hB : 0 ≤ B := (norm_nonneg (f (Classical.arbitrary G))).trans (hfB _)
  let P (n : ℕ) (b : E) := ∀ g, ‖f g - d0 G E b g‖ ≤ B * q ^ n
  have hstep (n : ℕ) (b : E) (hb : P n b) :
      ∃ b', P (n + 1) b' ∧ ‖b' - b‖ ≤ (C * B) * q ^ n := by
    have hbZ : d0 G E b ∈ Z1 G E :=
      mem_Z1_iff.mpr ⟨((hcont b).sub continuous_const).congr (fun g ↦ (d0_apply b g).symm),
        d1_apply_eq_zero_iff.mp (d1_comp_d0_apply b)⟩
    have hc := (Z1 G E).sub_mem hf hbZ
    obtain ⟨u, hu, hr⟩ := happrox (f - d0 G E b) hc (B * q ^ n)
      (mul_nonneg hB (pow_nonneg hq n)) hb
    refine ⟨b + u, fun g ↦ ?_, ?_⟩
    · have hres : f - d0 G E (b + u) = (f - d0 G E b) - d0 G E u := by
        rw [map_add]
        abel
      rw [← Pi.sub_apply, hres, pow_succ, ← mul_assoc]
      simpa only [Pi.sub_apply] using hr g
    · simpa only [add_sub_cancel_left, mul_assoc] using hu
  choose next hnext using hstep
  let step (n : ℕ) (b : {b : E // P n b}) : {b : E // P (n + 1) b} :=
    ⟨next n b b.property, (hnext n b b.property).1⟩
  have hstart : P 0 0 := by simpa [P] using hfB
  let s : (n : ℕ) → {b : E // P n b} :=
    Nat.rec (motive := fun n ↦ {b : E // P n b}) ⟨0, hstart⟩ step
  have hs (n : ℕ) : s (n + 1) = step n (s n) := rfl
  let u (n : ℕ) : E := (s (n + 1)).val - (s n).val
  have hsum (n : ℕ) : ∑ k ∈ Finset.range n, u k = (s n).val := by
    simpa [u, s] using (Finset.sum_range_sub (fun k ↦ (s k).val) n)
  refine ⟨u, fun n ↦ ?_, fun n g ↦ ?_⟩
  · dsimp only [u]
    rw [hs]
    exact (hnext n (s n).val (s n).property).2
  · rw [hsum]
    exact (s n).property g

end Approximation

section ExactApproximation

variable {G E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
  [Mul G] [Nonempty G] [TopologicalSpace G] [DistribSMul G E] [IsScalarTower G G E]

/-- A uniform one-step estimate with primitive bound `C * R` and residual bound `R * q`, for
fixed `q < 1`, gives an exact primitive of norm at most `C * B` for any continuous cocycle
bounded by `B`. Completeness and the ultrametric inequality preserve the primitive bound.
The action need only have continuous orbits and continuous scalar maps. -/
theorem exists_d0_eq_and_norm_le_of_approx_preimage_norm_le [CompleteSpace E]
    [ContinuousConstSMul G E] (hcont : ∀ b : E, Continuous (fun g : G ↦ g • b))
    {q C : ℝ} (hq : q < 1)
    (happrox : ∀ (c : G → E), c ∈ Z1 G E → ∀ R : ℝ, 0 ≤ R → (∀ g, ‖c g‖ ≤ R) →
      ∃ u : E, ‖u‖ ≤ C * R ∧ ∀ g, ‖c g - d0 G E u g‖ ≤ R * q)
    {f : G → E} (hf : f ∈ Z1 G E) {B : ℝ} (hfB : ∀ g, ‖f g‖ ≤ B) :
    ∃ b : E, d0 G E b = f ∧ ‖b‖ ≤ C * B := by
  obtain ⟨v, -, hres⟩ := happrox 0 (zero_mem _) 1 zero_le_one (by simp)
  have hq₀ : 0 ≤ q := by simpa using (norm_nonneg _).trans (hres (Classical.arbitrary G))
  obtain ⟨u, hu, hr⟩ := exists_controlled_corrections hcont hf hfB happrox
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq
  have hu₀ : Tendsto u atTop (𝓝 0) :=
    squeeze_zero_norm hu (by simpa using hpow.const_mul (C * B))
  have hCB : 0 ≤ C * B := by simpa using (norm_nonneg (u 0)).trans (hu 0)
  have hub (n : ℕ) : ‖u n‖ ≤ C * B :=
    (hu n).trans (mul_le_of_le_one_right hCB (pow_le_one₀ hq₀ hq.le))
  have hf_lim (g : G) :
      Tendsto (fun n ↦ d0 G E (∑ k ∈ Finset.range n, u k) g) atTop (𝓝 (f g)) := by
    have hres := squeeze_zero_norm (fun n ↦ hr n g) (by simpa using hpow.const_mul B)
    simpa using (tendsto_const_nhds (x := f g)).sub hres
  obtain ⟨-, heq, hnorm⟩ := summable_and_d0_tsum_eq_and_norm_le hu₀ hub hf_lim
  exact ⟨∑' n, u n, heq, hnorm⟩

end ExactApproximation

section Vanishing

variable {G E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
  [Monoid G] [TopologicalSpace G] [DistribMulAction G E] [ContinuousSMul G E]

/-- On a compact monoid acting continuously on complete ultrametric coefficients, a uniform
one-step estimate with primitive bound `C * R` that shrinks residual bounds by a fixed factor
`q < 1` forces first continuous cohomology to vanish. Compactness bounds every continuous
cocycle. -/
theorem subsingleton_H1_of_approx_preimage_norm_le [CompleteSpace E] [CompactSpace G]
    {q C : ℝ} (hq : q < 1)
    (happrox : ∀ (c : G → E), c ∈ Z1 G E → ∀ R : ℝ, 0 ≤ R → (∀ g, ‖c g‖ ≤ R) →
      ∃ u : E, ‖u‖ ≤ C * R ∧ ∀ g, ‖c g - d0 G E u g‖ ≤ R * q) :
    Subsingleton (H1 G E) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x using QuotientAddGroup.induction_on with
  | _ f =>
    let c : C(G, E) := ⟨f.val, (mem_Z1_iff.mp f.property).1⟩
    have hfB : ∀ g, ‖f.val g‖ ≤ ‖c‖ := by
      simpa only [c, ContinuousMap.coe_mk] using c.norm_coe_le_norm
    obtain ⟨b, hb, -⟩ :=
      exists_d0_eq_and_norm_le_of_approx_preimage_norm_le
        (fun b ↦ continuous_id.smul continuous_const) hq happrox f.property hfB
    rw [H1pi_eq_zero_iff, ← hb]
    exact d0_mem_B1 b

end Vanishing

end TauCeti.ContCohomology
