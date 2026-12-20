/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import TauCeti.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Tactic.NormNum.Inv
import TauCeti.Data.Finset.PairwiseDisjoint

/-!
# Subseries and signed-series criteria for unconditional summability

In a uniform additive commutative group, finite partial sums are Cauchy exactly when every
subseries has Cauchy partial sums in its original order
(`TauCeti.cauchySeq_finset_iff_forall_cauchySeq_subseries`). With completeness, this gives the
corresponding summability criterion (`TauCeti.summable_iff_forall_summable_conditional_subseries`).
The converse selects finite blocks outside a fixed neighbourhood of zero, in successive intervals;
their union is a subseries with non-Cauchy partial sums.

With a real module structure and continuous scalar multiplication by constants, the Cauchy
criterion also has a signed-series version
(`TauCeti.cauchySeq_finset_iff_forall_cauchySeq_signed`), without completeness. With completeness,
unconditional summability is equivalent to conditional summability of every signed series
(`TauCeti.summable_iff_forall_summable_conditional_signed`). Averaging a signed series with the
original series recovers the corresponding subseries. Complex spaces use restriction of scalars.

These are the subseries and signed-series tests in Hytönen, van Neerven, Veraar and Weis,
*Analysis in Banach Spaces I*, §4.1, pp. 269–272.
-/

public section

namespace TauCeti

section Subseries

open Filter Finset
open scoped Topology Uniformity

variable {E : Type*} [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E] {x : ℕ → E}

/-- Finite partial sums are Cauchy if and only if every subseries has Cauchy partial sums in
the original order. This criterion does not require the ambient space to be complete. -/
theorem cauchySeq_finset_iff_forall_cauchySeq_subseries :
    (CauchySeq fun s : Finset ℕ ↦ ∑ i ∈ s, x i) ↔
      ∀ a : ℕ → Bool, CauchySeq fun n ↦ ∑ i ∈ range n, if a i then x i else 0 := by
  classical
  constructor
  · intro hx a
    have htail := cauchySeq_finset_iff_sum_vanishing.1 hx
    have hc : CauchySeq fun s : Finset ℕ ↦ ∑ i ∈ s, if a i then x i else 0 := by
      refine cauchySeq_finset_iff_sum_vanishing.2 fun V hV ↦ ?_
      obtain ⟨s, hs⟩ := htail V hV
      refine ⟨s, fun t ht ↦ ?_⟩
      rw [← sum_filter]
      exact hs _ (ht.mono_left (filter_subset _ _))
    exact hc.comp_tendsto tendsto_finset_range
  · intro h
    by_contra hx
    rw [cauchySeq_finset_iff_sum_vanishing] at hx
    push Not at hx
    obtain ⟨V, hV, hblocks⟩ := hx
    obtain ⟨n, hn, t, ht, hout⟩ := exists_strictMono_blocks_of_forall_exists_disjoint hblocks
    have hdisj : Pairwise (Function.onFun Disjoint fun k ↦ Ico (n k) (n (k + 1))) := by
      intro j k hjk
      simpa only [Function.onFun, ← Finset.disjoint_coe, coe_Ico, Order.succ_eq_add_one] using
        hn.monotone.pairwise_disjoint_on_Ico_succ hjk
    let a (i : ℕ) : Bool := decide (∃ k, i ∈ t k)
    have heq (k : ℕ) :
        ∑ i ∈ Ico (n k) (n (k + 1)), (if a i then x i else 0) = ∑ i ∈ t k, x i := by
      simp only [a, decide_eq_true_eq, ← sum_filter,
        filter_exists_mem_eq_of_pairwise_disjoint hdisj ht k]
    have hUV : {p : E × E | p.2 - p.1 ∈ V} ∈ 𝓤 E := by
      rw [uniformity_eq_comap_nhds_zero]
      exact preimage_mem_comap hV
    obtain ⟨N, hN⟩ := cauchySeq_iff.1 (h a) _ hUV
    have hlarge : N ≤ n N := hn.id_le N
    have hmem := hN (n N) hlarge (n (N + 1))
      (hlarge.trans (hn.monotone (Nat.le_succ N)))
    simp only [Set.mem_ofPred_eq] at hmem
    rw [← sum_Ico_eq_sub _ (hn.monotone (Nat.le_succ N)), heq] at hmem
    exact hout N hmem

/-- Unconditional summability is equivalent to conditional summability of every subseries
in the original order in a complete uniform additive commutative group. -/
theorem summable_iff_forall_summable_conditional_subseries [CompleteSpace E] :
    Summable x ↔ ∀ a : ℕ → Bool,
      Summable (fun i ↦ if a i then x i else 0) (SummationFilter.conditional ℕ) := by
  simp only [summable_conditional_nat_iff]
  rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_forall_cauchySeq_subseries]
  exact forall_congr' fun a ↦ ⟨cauchySeq_tendsto_of_complete,
    fun ⟨_, hz⟩ ↦ hz.cauchySeq⟩

end Subseries

open Filter Finset

/-- Finite partial sums are Cauchy if and only if every signed series has Cauchy partial sums
in the original order in a uniform additive commutative group with a real module structure and
continuous scalar multiplication by constants. No completeness assumption is needed. -/
theorem cauchySeq_finset_iff_forall_cauchySeq_signed {E : Type*} [AddCommGroup E]
    [UniformSpace E] [IsUniformAddGroup E] [Module ℝ E] [ContinuousConstSMul ℝ E]
    {x : ℕ → E} :
    (CauchySeq fun s : Finset ℕ ↦ ∑ i ∈ s, x i) ↔
      ∀ a : ℕ → Bool, CauchySeq fun n ↦ ∑ i ∈ range n, if a i then x i else -x i := by
  classical
  constructor
  · intro hx a
    have hu := cauchySeq_finset_iff_forall_cauchySeq_subseries.1 hx a
    have hv := cauchySeq_finset_iff_forall_cauchySeq_subseries.1 hx (fun i ↦ !(a i))
    convert uniformContinuous_sub.comp_cauchySeq (hu.prodMk hv) using 1
    ext n
    simp only [Function.comp_apply]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    cases a i <;> simp
  · intro h
    have hu := h (fun _ ↦ true)
    simp only [↓reduceIte] at hu
    apply cauchySeq_finset_iff_forall_cauchySeq_subseries.2
    intro a
    have hsmul := uniformContinuous_of_continuousAt_zero
      (DistribSMul.toAddMonoidHom E (1 / 2 : ℝ)) (continuous_const_smul _).continuousAt
    have hsum := hsmul.comp_cauchySeq
      (uniformContinuous_add.comp_cauchySeq (hu.prodMk (h a)))
    convert hsum using 1
    ext n
    simp only [Function.comp_apply, DistribSMul.toAddMonoidHom_apply]
    rw [← sum_add_distrib, smul_sum]
    apply sum_congr rfl
    intro i _
    cases a i <;> norm_num [← add_smul]

/-- In a complete uniform additive commutative group with a real module structure and continuous
scalar multiplication by constants, unconditional summability is equivalent to conditional
summability of every signed series in the original order. Complex spaces use restriction of
scalars. -/
theorem summable_iff_forall_summable_conditional_signed {E : Type*} [AddCommGroup E]
    [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E] [Module ℝ E]
    [ContinuousConstSMul ℝ E] {x : ℕ → E} :
    Summable x ↔ ∀ a : ℕ → Bool,
      Summable (fun i ↦ if a i then x i else -x i) (SummationFilter.conditional ℕ) := by
  simp only [summable_conditional_nat_iff]
  rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_forall_cauchySeq_signed]
  exact forall_congr' fun a ↦ ⟨cauchySeq_tendsto_of_complete,
    fun ⟨_, hz⟩ ↦ hz.cauchySeq⟩

end TauCeti
