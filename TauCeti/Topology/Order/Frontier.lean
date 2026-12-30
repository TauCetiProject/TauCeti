/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.WithBot
public import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Data.Finset.Max
import TauCeti.Topology.Frontier

/-!
# Subsets of a linear order with finite frontier

In a linear order `R` with closed order topology, a finite union of points and open intervals with
endpoints in `R ∪ {-∞}` and `R ∪ {+∞}` has finite topological frontier
(`Finset.finite_frontier_setOf_mem_or_exists_lt_lt`), because the frontier of an open interval lies
among its finite endpoints and the frontier of a point lies in the singleton itself.

Conversely, in a densely ordered conditionally complete linear order `R` equipped with the order
topology, every subset `s : Set R` with finite topological frontier is a finite union of points and
open intervals with endpoints in `R ∪ {-∞}` and `R ∪ {+∞}`
(`TauCeti.finite_frontier_iff_exists_finset_Ioo`): every gap between consecutive frontier points is
an open order-connected set avoiding `frontier s`, hence contained in `s` or disjoint from `s`.
The finite-endpoint partition argument adapts `TauCeti.isSemialgebraic_fin_one_iff` in
`TauCeti/Geometry/RealAlgebraic/Semialgebraic/OMinimal.lean`.

## Main results

* `Finset.finite_frontier_setOf_mem_or_exists_lt_lt`: a finite union of points and open intervals
  has finite frontier.
* `TauCeti.finite_frontier_iff_exists_finset_Ioo`: in a densely ordered conditionally complete
  linear order, a subset has finite frontier if and only if it is a finite union of points and open
  intervals.
-/

public section

open Set

namespace TauCeti

/-- The frontier of an open interval with endpoints in `WithBot R` and `WithTop R` is finite. -/
private theorem finite_frontier_openInterval {R : Type*} [LinearOrder R] [TopologicalSpace R]
    [OrderClosedTopology R] (p : WithBot R × WithTop R) :
    (frontier {x : R | p.1 < (x : WithBot R) ∧ (x : WithTop R) < p.2}).Finite := by
  have hl : (frontier {x : R | p.1 < (x : WithBot R)}).Finite := by
    cases p.1 with
    | bot => simp
    | coe a =>
      have heq : {x : R | (a : WithBot R) < (x : WithBot R)} = {x : R | a < x} := by ext; simp
      rw [heq]
      refine (finite_singleton a).subset <|
        (frontier_lt_subset_eq continuous_const continuous_id).trans ?_
      intro x hx
      exact hx.symm
  have hu : (frontier {x : R | (x : WithTop R) < p.2}).Finite := by
    cases p.2 with
    | top => simp
    | coe b =>
      have heq : {x : R | (x : WithTop R) < (b : WithTop R)} = {x : R | x < b} := by ext; simp
      rw [heq]
      exact (finite_singleton b).subset (frontier_lt_subset_eq continuous_id continuous_const)
  have heq : {x : R | p.1 < (x : WithBot R) ∧ (x : WithTop R) < p.2} =
      {x : R | p.1 < (x : WithBot R)} ∩ {x : R | (x : WithTop R) < p.2} := rfl
  rw [heq]
  exact (hl.union hu).subset <|
    (frontier_inter_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right)

/-- A finite union of points and open intervals with endpoints in `R ∪ {-∞}` and `R ∪ {+∞}` has
finite topological frontier in any linear order with closed order topology. -/
theorem _root_.Finset.finite_frontier_setOf_mem_or_exists_lt_lt {R : Type*} [LinearOrder R]
    [TopologicalSpace R] [OrderClosedTopology R] (F : Finset R)
    (J : Finset (WithBot R × WithTop R)) :
    (frontier {x : R | x ∈ F ∨ ∃ p ∈ J, p.1 < (x : WithBot R) ∧ (x : WithTop R) < p.2}).Finite := by
  have hJ : (frontier (⋃ p ∈ J, {x : R | p.1 < (x : WithBot R) ∧ (x : WithTop R) < p.2})).Finite :=
    (J.finite_toSet.biUnion fun p _ => finite_frontier_openInterval p).subset
      (J.frontier_biUnion_subset _)
  have hF : (frontier (F : Set R)).Finite := F.finite_toSet.subset F.isClosed.frontier_subset
  have heq : {x : R | x ∈ F ∨ ∃ p ∈ J, p.1 < (x : WithBot R) ∧ (x : WithTop R) < p.2} =
      (F : Set R) ∪ ⋃ p ∈ J, {x : R | p.1 < (x : WithBot R) ∧ (x : WithTop R) < p.2} := by
    ext x; simp only [mem_ofPred_eq, mem_union, Finset.mem_coe, mem_iUnion, exists_prop]
  rw [heq]
  exact (hF.union hJ).subset <|
    (frontier_union_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right)

/-- In a densely ordered conditionally complete linear order with the order topology, a subset has
finite topological frontier if and only if it is a finite union of points and open intervals with
endpoints in `R ∪ {-∞}` and `R ∪ {+∞}`. The finite-endpoint partition adapts
`TauCeti.isSemialgebraic_fin_one_iff`. -/
theorem finite_frontier_iff_exists_finset_Ioo {R : Type*} [ConditionallyCompleteLinearOrder R]
    [DenselyOrdered R] [TopologicalSpace R] [OrderTopology R] {s : Set R} :
    (frontier s).Finite ↔ ∃ (F : Finset R) (J : Finset (WithBot R × WithTop R)),
      s = {x : R | x ∈ F ∨ ∃ p ∈ J, p.1 < (x : WithBot R) ∧ (x : WithTop R) < p.2} := by
  classical
  refine ⟨fun hfin => ?_, fun ⟨F, J, hs⟩ => hs ▸ F.finite_frontier_setOf_mem_or_exists_lt_lt J⟩
  let Z : Finset R := hfin.toFinset
  let F : Finset R := Z.filter (· ∈ s)
  let J : Finset (WithBot R × WithTop R) :=
    ((insert ⊥ (Z.image (↑))) ×ˢ (insert ⊤ (Z.image (↑)))).filter fun p =>
      ∀ t : R, p.1 < (t : WithBot R) → (t : WithTop R) < p.2 → t ∈ s
  refine ⟨F, J, ?_⟩
  ext x
  simp only [mem_ofPred_eq, F, J, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · intro hxs
    by_cases hxZ : x ∈ Z
    · exact Or.inl ⟨hxZ, hxs⟩
    obtain ⟨a, ha, b, hb, hax, hxb, hab⟩ := Finset.exists_lt_lt_forall_notMem_uIcc hxZ
    let I : Set R := {u : R | a < (u : WithBot R) ∧ (u : WithTop R) < b}
    have hIord : I.OrdConnected := ⟨fun u hu v hv w hw =>
      ⟨hu.1.trans_le (WithBot.coe_le_coe.2 hw.1), (WithTop.coe_le_coe.2 hw.2).trans_lt hv.2⟩⟩
    have hIdisj : Disjoint I (frontier s) := disjoint_left.2 fun u hu huf =>
      hab u hu.1 hu.2 u (hfin.mem_toFinset.2 huf) right_mem_uIcc
    have hIsub : I ⊆ s :=
      hIord.isPreconnected.subset_of_disjoint_frontier hIdisj ⟨x, ⟨hax, hxb⟩, hxs⟩
    exact Or.inr ⟨a, b, ⟨⟨ha, hb⟩, fun t hat htb => hIsub ⟨hat, htb⟩⟩, hax, hxb⟩
  · rintro (⟨-, hxs⟩ | ⟨a, b, ⟨-, hsub⟩, hax, hxb⟩)
    · exact hxs
    · exact hsub x hax hxb

end TauCeti
