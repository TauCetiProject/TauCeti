/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Basic.Denumerable
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Filter.AtTopBot.Finset
import TauCeti.Data.List.Enumeration

/-!
# Rearrangements and unconditional summability

A family indexed by a countably infinite type in a topological additive commutative group is
unconditionally summable if and only if every enumeration has convergent partial sums.
The limits need not be assumed equal: their existence already implies unconditional summability.

Neither criterion requires completeness. If the finite-tail criterion fails, we
construct an enumeration by appending a finite block with a large subsum, followed by the
next still-missing term of a fixed enumeration. The large blocks prevent the rearranged partial
sums from being Cauchy, while inserting the missing terms ensures surjectivity.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Section 4.1, pp. 269–272.
-/

public section

open Filter Finset
open scoped Topology

namespace TauCeti

variable {ι E : Type*}

private theorem exists_bad_extension [AddCommMonoid E] {f : ι → E} {V : Set E} (hV : 0 ∈ V)
    (hbad : ∀ s : Finset ι, ∃ t, Disjoint t s ∧ (∑ i ∈ t, f i) ∉ V)
    (n : ι) (l : List ι) (hl : l.Nodup) :
    ∃ L : List ι, L.Nodup ∧ n ∈ L ∧ l.length < L.length ∧
      ∃ t : List ι, l ++ t <+: L ∧ (t.map f).sum ∉ V := by
  classical
  obtain ⟨s, hs, hout⟩ := hbad l.toFinset
  let t := s.toList
  have ht : t.Nodup := s.nodup_toList
  have hsum : (t.map f).sum = ∑ i ∈ s, f i := by
    rw [← List.sum_toFinset f ht]
    simp [t]
  have hlen : 0 < t.length := by
    by_contra h
    have ht0 : t = [] := List.length_eq_zero_iff.1 (by omega)
    apply hout
    rw [← hsum, ht0]
    simpa using hV
  have hlt : (l ++ t).Nodup := List.nodup_append.2 ⟨hl, ht, by
    intro a ha b hb hab
    subst b
    exact Finset.disjoint_left.1 hs (by simpa [t] using hb) (by simpa using ha)⟩
  by_cases hn : n ∈ l ++ t
  · exact ⟨l ++ t, hlt, hn, by simpa using hlen, t, List.prefix_rfl, hsum ▸ hout⟩
  · refine ⟨(l ++ t) ++ [n], ?_, by simp, by simp, t, ?_, hsum ▸ hout⟩
    · simpa using hlt.append (by simp : [n].Nodup) (by simpa using hn)
    · exact List.prefix_append _ _

section Uniform

variable [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E] {f : ι → E}

private theorem exists_bad_prefix_lists (a : ℕ → ι)
    (hf : ¬ CauchySeq fun s : Finset ι ↦ ∑ i ∈ s, f i) :
    ∃ V ∈ 𝓝 (0 : E), ∃ l : ℕ → List ι, (∀ n, (l n).Nodup) ∧
      (∀ n, l n <+: l (n + 1)) ∧ (∀ n, n ≤ (l n).length) ∧
      (∀ n, a n ∈ l (n + 1)) ∧
      ∀ n, ∃ t : List ι, l n ++ t <+: l (n + 1) ∧ (t.map f).sum ∉ V := by
  classical
  rw [cauchySeq_finset_iff_sum_vanishing] at hf
  push Not at hf
  obtain ⟨V, hV, hbad⟩ := hf
  have step (n : ℕ) (l : {l : List ι // l.Nodup}) :
      ∃ L : {l : List ι // l.Nodup}, a n ∈ L.val ∧ l.val.length < L.val.length ∧
        ∃ t : List ι, l.val ++ t <+: L.val ∧ (t.map f).sum ∉ V := by
    obtain ⟨L, hL, hn, hlen, ht⟩ :=
      exists_bad_extension (mem_of_mem_nhds hV) hbad (a n) l.val l.property
    exact ⟨⟨L, hL⟩, hn, hlen, ht⟩
  choose next hnext using step
  let l : ℕ → {l : List ι // l.Nodup} := Nat.rec ⟨[], by simp⟩ next
  have hl (n : ℕ) : l (n + 1) = next n (l n) := (rfl)
  have hlen (n : ℕ) : n ≤ (l n).val.length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => rw [hl]; exact Nat.succ_le_of_lt (ih.trans_lt (hnext n (l n)).2.1)
  refine ⟨V, hV, fun n ↦ (l n).val, fun n ↦ (l n).property, ?_, hlen, ?_, ?_⟩
  · intro n
    obtain ⟨t, ht, -⟩ := (hnext n (l n)).2.2
    exact (List.prefix_append _ _).trans (hl n ▸ ht)
  · intro n
    simpa only [hl] using (hnext n (l n)).1
  · intro n
    simpa only [hl] using (hnext n (l n)).2.2

/-- Failure of unconditional Cauchy convergence can be witnessed by a single enumeration whose
ordinary partial sums are not Cauchy. No completeness assumption is needed. -/
theorem exists_equiv_not_cauchySeq_sum_range_of_not_cauchySeq_finset
    [Countable ι]
    (hf : ¬ CauchySeq fun s : Finset ι ↦ ∑ i ∈ s, f i) :
    ∃ e : ℕ ≃ ι, ¬ CauchySeq fun n ↦ ∑ i ∈ range n, f (e i) := by
  classical
  have : Infinite ι := not_finite_iff_infinite.1 fun hι ↦ by
    let := Fintype.ofFinite ι
    exact hf (hasSum_fintype f).cauchySeq
  let a : ℕ ≃ ι := Classical.choice inferInstance
  obtain ⟨V, hV, l, hn, hp, hlen, hc, hbad⟩ := exists_bad_prefix_lists a hf
  obtain ⟨e, he⟩ := TauCeti.List.exists_equiv_of_prefix l hp hn
    (fun k ↦ ⟨k + 1, (Nat.lt_succ_self k).trans_le (hlen _)⟩) (fun i ↦ by
      obtain ⟨n, rfl⟩ := a.surjective i
      exact ⟨n + 1, hc n⟩)
  have hsum (n : ℕ) (L : List ι) (hL : L <+: l n) :
      ∑ i ∈ range L.length, f (e i) = (L.map f).sum := by
    have heL : List.ofFn (fun i : Fin L.length ↦ e i) = L := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.length_ofFn] at hi
      simpa using (he n i (hi.trans_le hL.length_le)).trans (hL.getElem hi).symm
    simpa only [List.map_ofFn, List.sum_ofFn, Finset.sum_range, Function.comp_def] using
      congrArg (fun L : List ι ↦ (L.map f).sum) heL
  refine ⟨e, fun h ↦ ?_⟩
  have hU : {p : E × E | p.2 - p.1 ∈ V} ∈ uniformity E := by
    rw [uniformity_eq_comap_nhds_zero]
    exact preimage_mem_comap hV
  obtain ⟨N, hN⟩ := cauchySeq_iff.1 h _ hU
  obtain ⟨t, ht, hout⟩ := hbad N
  have hstart : l N <+: l (N + 1) := hp N
  have hclose := hN (l N).length (hlen N) (l N ++ t).length
    ((hlen N).trans (by simp))
  apply hout
  simpa only [Set.mem_ofPred_eq, hsum _ _ ht, hsum _ _ hstart, List.map_append,
    List.sum_append, add_sub_cancel_left] using hclose

/-- A countable family is unconditionally Cauchy exactly when every enumeration's sums
are Cauchy. -/
theorem cauchySeq_finset_iff_forall_equiv_cauchySeq_sum_range [Countable ι] :
    (CauchySeq fun s : Finset ι ↦ ∑ i ∈ s, f i) ↔
      ∀ e : ℕ ≃ ι, CauchySeq fun n ↦ ∑ i ∈ range n, f (e i) := by
  constructor
  · intro hf e
    classical
    have ht : Tendsto (Finset.image e) atTop atTop :=
      tendsto_finset_image_atTop_atTop (i := e.symm) (j := e) e.right_inv
    have he := hf.comp_tendsto ht
    have heq : (fun s : Finset ℕ ↦ ∑ i ∈ s.image e, f i) =
        (fun s : Finset ℕ ↦ ∑ i ∈ s, f (e i)) := by
      funext s
      exact Finset.sum_image e.injective.injOn
    rw [Function.comp_def, heq] at he
    exact he.comp_tendsto tendsto_finset_range
  · contrapose!
    exact exists_equiv_not_cauchySeq_sum_range_of_not_cauchySeq_finset

end Uniform

variable [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] {f : ι → E}

/-- Unconditional summability of a countable family is equivalent to convergence of
every enumeration's partial sums, without assuming equality of the limits or completeness. -/
theorem summable_iff_forall_equiv_tendsto_sum_range [Countable ι] :
    Summable f ↔ ∀ e : ℕ ≃ ι, ∃ a : E,
      Tendsto (fun n ↦ ∑ i ∈ range n, f (e i)) atTop (𝓝 a) := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  constructor
  · intro hf e
    exact ⟨_, (e.summable_iff.2 hf).hasSum.tendsto_sum_nat⟩
  · intro h
    classical
    obtain hι | hι := finite_or_infinite ι
    · let := Fintype.ofFinite ι
      exact (hasSum_fintype f).summable
    let e : ℕ ≃ ι := Classical.choice inferInstance
    obtain ⟨a, ha⟩ := h e
    have he : HasSum (f ∘ e) a := by
      have hc' := (cauchySeq_finset_iff_forall_equiv_cauchySeq_sum_range (f := f ∘ e)).2
        (fun d : Equiv.Perm ℕ ↦ by
          simpa only [Function.comp_def, Equiv.trans_apply] using
            (h (d.trans e)).choose_spec.cauchySeq)
      exact tendsto_nhds_of_cauchySeq_of_subseq hc' tendsto_finset_range ha
    exact (e.hasSum_iff.1 he).summable

/-- A countably infinite family has sum `a` exactly when every enumeration's partial sums
converge to `a`. This requires neither completeness nor a separation assumption. -/
theorem hasSum_iff_forall_equiv_tendsto_sum_range [Countable ι] [Infinite ι] {a : E} :
    HasSum f a ↔ ∀ e : ℕ ≃ ι,
      Tendsto (fun n ↦ ∑ i ∈ range n, f (e i)) atTop (𝓝 a) := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  constructor
  · intro hf e
    exact (e.hasSum_iff.2 hf).tendsto_sum_nat
  · intro h
    let e : ℕ ≃ ι := Classical.choice inferInstance
    have hf := summable_iff_forall_equiv_tendsto_sum_range.2 (fun d ↦ ⟨a, h d⟩)
    exact e.hasSum_iff.1 (tendsto_nhds_of_cauchySeq_of_subseq
      (e.summable_iff.2 hf).hasSum.cauchySeq tendsto_finset_range (h e))

end TauCeti
