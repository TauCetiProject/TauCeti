/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import Mathlib.Analysis.Normed.Group.Ultra

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Limits of controlled cocycle primitives

For a norm-nonincreasing action on a complete ultrametric additive group, geometrically shrinking
corrections can be summed without increasing their common norm bound. If the residuals of the
partial primitives tend uniformly to zero, their sum is an exact primitive.

`exists_d0_eq_of_controlled_corrections` performs this passage to the limit with explicit
geometric bounds on both the increments and the residuals. It does not require a topology on
the acting group or compactness: all bounds are uniform in the group variable.

`exists_d0_eq_of_approx` constructs the corrections by successive residuals from a one-step
approximation estimate. `subsingleton_H1_of_approx` gives the resulting vanishing criterion
when the acting monoid is compact.

This is the completeness argument used in Tate's calculation of continuous first cohomology.
It applies to successive corrections of a cocycle; independently chosen primitives of
approximating cochains need not form a Cauchy sequence.

## References

* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §14.3,
  Lemma 14.3.1 and Proposition 14.3.2.
-/

public section

open Filter Topology

namespace TauCeti.ContCohomology

section UniformConvergence

variable {G E : Type*} [SeminormedAddCommGroup E] [DistribSMul G E]
  [IsUltrametricDist E]

/-- For a norm-nonincreasing action on ultrametric coefficients, convergence of primitives gives
uniform convergence of their coboundaries. -/
theorem tendstoUniformly_d0 {ι : Type*} {l : Filter ι} {b : ι → E} {x : E}
    (hnorm : ∀ (g : G) (y : E), ‖g • y‖ ≤ ‖y‖) (hb : Tendsto b l (𝓝 x)) :
    TendstoUniformly (fun i ↦ d0 G E (b i)) (d0 G E x) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hb).eventually_lt_const hε] with i hi
  intro g
  rw [dist_comm, dist_eq_norm, ← Pi.sub_apply, ← map_sub, d0_apply, sub_eq_add_neg]
  have hle := IsUltrametricDist.norm_add_le_max (g • (b i - x)) (-(b i - x))
  exact (hle.trans (max_le (hnorm g _) (norm_neg _).le)).trans_lt hi

end UniformConvergence

section Limits

variable {G E : Type*} [NormedAddCommGroup E] [DistribSMul G E] [IsUltrametricDist E]

/-- Geometrically shrinking corrections with geometrically shrinking residuals sum to an exact
primitive. The norm bound has no geometric-series loss: if every increment has norm at most
`B * q^n`, the resulting primitive has norm at most `B`. The residual radius `R` may differ
from the increment radius `B`. -/
theorem exists_d0_eq_of_controlled_corrections [CompleteSpace E]
    (hnorm : ∀ (g : G) (y : E), ‖g • y‖ ≤ ‖y‖)
    {f : G → E} {u : ℕ → E} {q B R : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hu : ∀ n, ‖u n‖ ≤ B * q ^ n)
    (hr : ∀ n g, ‖f g - d0 G E (∑ k ∈ Finset.range n, u k) g‖ ≤ R * q ^ n) :
    ∃ b : E, d0 G E b = f ∧ ‖b‖ ≤ B := by
  have hB : 0 ≤ B := by simpa using (norm_nonneg (u 0)).trans (hu 0)
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁
  have hsum : Summable u :=
    ((summable_geometric_of_lt_one hq₀ hq₁).mul_left B).of_norm_bounded hu
  refine ⟨∑' n, u n, ?_, IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hB ?_⟩
  · have hd := tendstoUniformly_d0 hnorm hsum.hasSum.tendsto_sum_nat
    funext g
    have hres : Tendsto (fun n ↦ f g - d0 G E (∑ k ∈ Finset.range n, u k) g)
        atTop (𝓝 0) := squeeze_zero_norm (fun n ↦ hr n g)
      (by simpa using hq.const_mul R)
    have heq := tendsto_nhds_unique ((tendsto_const_nhds.sub (hd.tendsto_at g))) hres
    exact (sub_eq_zero.mp heq).symm
  · intro n
    exact (hu n).trans (mul_le_of_le_one_right hB (pow_le_one₀ hq₀ hq₁.le))

end Limits

section Approximation

variable {G E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
  [Monoid G] [TopologicalSpace G] [DistribMulAction G E] [ContinuousSMul G E]

private theorem exists_controlled_corrections {f : G → E} (hf : f ∈ Z1 G E)
    {q C B : ℝ} (hq : 0 ≤ q) (hB : 0 ≤ B) (hfB : ∀ g, ‖f g‖ ≤ B)
    (happrox : ∀ (c : G → E), c ∈ Z1 G E → ∀ R : ℝ, 0 ≤ R → (∀ g, ‖c g‖ ≤ R) →
      ∃ u : E, ‖u‖ ≤ C * R ∧ ∀ g, ‖c g - d0 G E u g‖ ≤ R * q) :
    ∃ u : ℕ → E, (∀ n, ‖u n‖ ≤ (C * B) * q ^ n) ∧
      ∀ n g, ‖f g - d0 G E (∑ k ∈ Finset.range n, u k) g‖ ≤ B * q ^ n := by
  classical
  let P (n : ℕ) (b : E) := ∀ g, ‖f g - d0 G E b g‖ ≤ B * q ^ n
  have hstep (n : ℕ) (b : E) (hb : P n b) :
      ∃ b', P (n + 1) b' ∧ ‖b' - b‖ ≤ (C * B) * q ^ n := by
    have hc := (Z1 G E).sub_mem hf (B1_le_Z1 G E (d0_mem_B1 b))
    obtain ⟨u, hu, hr⟩ := happrox (f - d0 G E b) hc (B * q ^ n)
      (mul_nonneg hB (pow_nonneg hq n)) hb
    refine ⟨b + u, fun g ↦ ?_, ?_⟩
    · simpa only [P, map_add, Pi.add_apply, Pi.sub_apply, sub_add_eq_sub_sub,
        pow_succ, mul_assoc] using hr g
    · simpa only [add_sub_cancel_left, mul_assoc] using hu
  choose next hnext using hstep
  let step (n : ℕ) (b : {b : E // P n b}) : {b : E // P (n + 1) b} :=
    ⟨next n b b.property, (hnext n b b.property).1⟩
  have hstart : P 0 0 := by simpa [P] using hfB
  let s : (n : ℕ) → {b : E // P n b} :=
    Nat.rec (motive := fun n ↦ {b : E // P n b}) ⟨0, hstart⟩ step
  let u (n : ℕ) : E := (s (n + 1)).val - (s n).val
  have hsum (n : ℕ) : ∑ k ∈ Finset.range n, u k = (s n).val := by
    induction n with
    | zero => simp [s]
    | succ n ih => rw [Finset.sum_range_succ, ih]; simp [u]
  refine ⟨u, fun n ↦ ?_, fun n g ↦ ?_⟩
  · exact (hnext n (s n).val (s n).property).2
  · rw [hsum]
    exact (s n).property g

/-- A uniform one-step approximate-primitive estimate on bounded continuous cocycles gives exact
primitives with the same norm bound. Each residual is corrected before the next approximation;
completeness and the ultrametric inequality remove the residual without increasing the bound.
The hypothesis is the estimate on cocycles, not on arbitrary cochains. -/
theorem exists_d0_eq_of_approx [CompleteSpace E]
    (hnorm : ∀ (g : G) (y : E), ‖g • y‖ ≤ ‖y‖)
    {q C : ℝ} (hq : q < 1)
    (happrox : ∀ (c : G → E), c ∈ Z1 G E → ∀ R : ℝ, 0 ≤ R → (∀ g, ‖c g‖ ≤ R) →
      ∃ u : E, ‖u‖ ≤ C * R ∧ ∀ g, ‖c g - d0 G E u g‖ ≤ R * q)
    {f : G → E} (hf : f ∈ Z1 G E) {B : ℝ} (hfB : ∀ g, ‖f g‖ ≤ B) :
    ∃ b : E, d0 G E b = f ∧ ‖b‖ ≤ C * B := by
  obtain ⟨v, -, hres⟩ := happrox 0 (zero_mem _) 1 zero_le_one (by simp)
  have hq₀ : 0 ≤ q := by simpa using (norm_nonneg _).trans (hres 1)
  have hB : 0 ≤ B := (norm_nonneg (f 1)).trans (hfB 1)
  obtain ⟨u, hu, hr⟩ := exists_controlled_corrections hf hq₀ hB hfB happrox
  exact exists_d0_eq_of_controlled_corrections hnorm hq₀ hq hu hr

/-- On a compact monoid, a uniform approximate-primitive estimate for continuous cocycles in
complete ultrametric coefficients forces first continuous cohomology to vanish. Compactness
ensures that every continuous cocycle is bounded. -/
theorem subsingleton_H1_of_approx [CompleteSpace E] [CompactSpace G]
    (hnorm : ∀ (g : G) (y : E), ‖g • y‖ ≤ ‖y‖)
    {q C : ℝ} (hq : q < 1)
    (happrox : ∀ (c : G → E), c ∈ Z1 G E → ∀ R : ℝ, 0 ≤ R → (∀ g, ‖c g‖ ≤ R) →
      ∃ u : E, ‖u‖ ≤ C * R ∧ ∀ g, ‖c g - d0 G E u g‖ ≤ R * q) :
    Subsingleton (H1 G E) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x using QuotientAddGroup.induction_on with
  | _ f =>
    let c : C(G, E) := ⟨f.val, (mem_Z1_iff.mp f.property).1⟩
    obtain ⟨b, hb, -⟩ := exists_d0_eq_of_approx hnorm hq happrox f.property c.norm_coe_le_norm
    rw [H1pi_eq_zero_iff, ← hb]
    exact d0_mem_B1 b

end Approximation

end TauCeti.ContCohomology
