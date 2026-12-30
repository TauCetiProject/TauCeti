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

In a densely ordered conditionally complete linear order `R` equipped with the order topology, a
subset `s : Set R` has finite topological frontier exactly when it is a finite union of points and
open intervals with endpoints in `R ∪ {-∞}` and `R ∪ {+∞}`
(`TauCeti.finite_frontier_iff_exists_finset_Ioo`).

One direction holds in every linear order with the order topology: a finite union of points and
open intervals has finite frontier (`TauCeti.finite_frontier_setOf_mem_or_exists_lt_lt`), because
the frontier of an interval lies among its finite endpoints and the frontier of a point lies in the
singleton itself. Conversely, if `frontier s` is finite, every gap between consecutive frontier
points is an open order-connected set avoiding `frontier s`, hence contained in `s` or disjoint
from `s`.

## Main results

* `TauCeti.finite_frontier_setOf_mem_or_exists_lt_lt`: a finite union of points and open intervals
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
    [OrderTopology R] (p : WithBot R × WithTop R) :
    (frontier {x : R | p.1 < (x : WithBot R) ∧ (x : WithTop R) < p.2}).Finite := by
  rcases p with ⟨a, b⟩
  cases a with
  | bot =>
    cases b with
    | top =>
      have : {x : R | (⊥ : WithBot R) < (x : WithBot R) ∧ (x : WithTop R) < (⊤ : WithTop R)} =
          univ := by ext x; simp
      rw [this, frontier_univ]
      exact finite_empty
    | coe b =>
      have : {x : R | (⊥ : WithBot R) < (x : WithBot R) ∧ (x : WithTop R) < (b : WithTop R)} =
          Iio b := by ext x; simp
      rw [this]
      refine (finite_singleton b).subset fun x hx => ?_
      have hcl : x ∈ Iic b := closure_minimal Iio_subset_Iic_self isClosed_Iic hx.1
      have hni : x ∉ Iio b := fun h => hx.2 (isOpen_Iio.subset_interior_iff.2 Subset.rfl h)
      exact mem_singleton_iff.2 (hcl.antisymm (not_lt.1 hni))
  | coe a =>
    cases b with
    | top =>
      have : {x : R | (a : WithBot R) < (x : WithBot R) ∧ (x : WithTop R) < (⊤ : WithTop R)} =
          Ioi a := by ext x; simp
      rw [this]
      refine (finite_singleton a).subset fun x hx => ?_
      have hcl : x ∈ Ici a := closure_minimal Ioi_subset_Ici_self isClosed_Ici hx.1
      have hni : x ∉ Ioi a := fun h => hx.2 (isOpen_Ioi.subset_interior_iff.2 Subset.rfl h)
      exact mem_singleton_iff.2 ((not_lt.1 hni).antisymm hcl)
    | coe b =>
      have : {x : R | (a : WithBot R) < (x : WithBot R) ∧ (x : WithTop R) < (b : WithTop R)} =
          Ioo a b := by ext x; simp
      rw [this]
      refine ((finite_singleton b).insert a).subset fun x hx => ?_
      have hcl : x ∈ Icc a b := closure_minimal Ioo_subset_Icc_self isClosed_Icc hx.1
      have hni : x ∉ Ioo a b := fun h => hx.2 (isOpen_Ioo.subset_interior_iff.2 Subset.rfl h)
      rcases hcl.1.eq_or_lt with rfl | hax
      · exact Or.inl rfl
      · exact Or.inr (hcl.2.antisymm (not_lt.1 fun hxb => hni ⟨hax, hxb⟩))

/-- A finite union of points and open intervals with endpoints in `R ∪ {-∞}` and `R ∪ {+∞}` has
finite topological frontier in the order topology. -/
theorem finite_frontier_setOf_mem_or_exists_lt_lt {R : Type*} [LinearOrder R] [TopologicalSpace R]
    [OrderTopology R] (F : Finset R) (J : Finset (WithBot R × WithTop R)) :
    (frontier {x : R | x ∈ F ∨ ∃ p ∈ J, p.1 < (x : WithBot R) ∧ (x : WithTop R) < p.2}).Finite := by
  have hsub (s t : Set R) : frontier (s ∪ t) ⊆ frontier s ∪ frontier t :=
    (frontier_union_subset s t).trans (union_subset_union inter_subset_left inter_subset_right)
  have hJ : (frontier (⋃ p ∈ J, {x : R | p.1 < (x : WithBot R) ∧ (x : WithTop R) < p.2})).Finite :=
    by
    classical
    induction J using Finset.induction with
    | empty => simp
    | insert p J _ ih =>
      rw [Finset.set_biUnion_insert]
      exact ((finite_frontier_openInterval p).union ih).subset (hsub _ _)
  have hF : (frontier (F : Set R)).Finite := F.finite_toSet.subset F.isClosed.frontier_subset
  have heq : {x : R | x ∈ F ∨ ∃ p ∈ J, p.1 < (x : WithBot R) ∧ (x : WithTop R) < p.2} =
      (F : Set R) ∪ ⋃ p ∈ J, {x : R | p.1 < (x : WithBot R) ∧ (x : WithTop R) < p.2} := by
    ext x; simp only [mem_ofPred_eq, mem_union, Finset.mem_coe, mem_iUnion, exists_prop]
  rw [heq]
  exact (hF.union hJ).subset (hsub _ _)

/-- In a densely ordered conditionally complete linear order with the order topology, a subset has
finite topological frontier if and only if it is a finite union of points and open intervals with
endpoints in `R ∪ {-∞}` and `R ∪ {+∞}`. -/
theorem finite_frontier_iff_exists_finset_Ioo {R : Type*} [ConditionallyCompleteLinearOrder R]
    [DenselyOrdered R] [TopologicalSpace R] [OrderTopology R] {s : Set R} :
    (frontier s).Finite ↔ ∃ (F : Finset R) (J : Finset (WithBot R × WithTop R)),
      s = {x : R | x ∈ F ∨ ∃ p ∈ J, p.1 < (x : WithBot R) ∧ (x : WithTop R) < p.2} := by
  classical
  refine ⟨fun hfin => ?_, fun ⟨F, J, hs⟩ => hs ▸ finite_frontier_setOf_mem_or_exists_lt_lt F J⟩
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
