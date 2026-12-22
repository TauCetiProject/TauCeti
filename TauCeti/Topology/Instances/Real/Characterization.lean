/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Topology.UnitInterval
public import TauCeti.Order.LinearContinuum
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Order.Compact

/-!
# Cantor's characterisation of the unit interval and of the real line

A subset `D` of a linear order is *order-dense* when every interval `(a, b)` with `a < b` contains
an element of `D`. This file identifies the unit interval and the real line among linear orders
and among ordered spaces.

* *The interval.* A nontrivial linear order in which every set has a least upper bound and which
  has a countable order-dense subset is order isomorphic to `Set.Icc (0 : ℝ) 1`
  (`TauCeti.nonempty_orderIso_Icc_of_isLUB`, and `TauCeti.nonempty_orderIso_Icc` for a complete
  linear order).
* *The line.* A nonempty linear order without least or greatest element in which every nonempty
  set that is bounded above has a least upper bound, and which has a countable order-dense
  subset, is order isomorphic to `ℝ` (`TauCeti.nonempty_orderIso_real_of_isLUB`, and
  `TauCeti.nonempty_orderIso_real` for a conditionally complete linear order).
* *Topological forms.* With the order topology these order isomorphisms are homeomorphisms
  (`TauCeti.nonempty_homeomorph_unitInterval`, `TauCeti.nonempty_homeomorph_real`). For a densely
  ordered space the countable order-dense subset may be replaced by separability
  (`TauCeti.nonempty_homeomorph_unitInterval_of_separableSpace`,
  `TauCeti.nonempty_homeomorph_real_of_separableSpace`), since a dense subset of a densely ordered
  space with its order topology is order-dense.
* *The arc among ordered spaces.* A nontrivial linear order with its order topology that is
  compact, connected and separable is homeomorphic to the unit interval
  (`TauCeti.nonempty_homeomorph_unitInterval_of_compactSpace`). Compactness gives every set a least
  upper bound, connectedness makes the order dense, and a countable dense set is then
  order-dense.

Each is a case of Cantor's isomorphism theorems for complete linear orders
(`TauCeti.nonempty_orderIso_of_isLUB_of_countable`) and for conditionally complete linear orders
(`TauCeti.nonempty_orderIso_of_isLUB_of_bddAbove_of_countable`), with the rationals as the countable
order-dense subset of `Set.Icc (0 : ℝ) 1` and of `ℝ`.

Every hypothesis is needed. The rationals of `[0, 1]` lack suprema; `[0, 1] ∪ [2, 3]` has a
countable subset meeting every nonempty open interval but none that is order-dense, because
`(1, 2)` is empty; the lexicographically ordered square `[0, 1] × [0, 1]` is compact and connected,
but its uncountably many disjoint intervals `((x, 0), (x, 1))` prevent separability.

## References

* G. Cantor, *Beiträge zur Begründung der transfiniten Mengenlehre*, Math. Ann. 46 (1895),
  481–512, §11 (the order type of the linear continuum, theorem on p. 511).
* J. G. Hocking, G. S. Young, *Topology*, Addison-Wesley, 1961, Chapter 2 (the arc as an ordered
  continuum).
-/

public section

open Set Topology

namespace TauCeti

variable {α : Type*}

/-- The rational numbers are order-dense in `ℝ`. -/
private theorem forall_lt_exists_mem_range_ratCast :
    ∀ a b : ℝ, a < b → ∃ d ∈ range ((↑) : ℚ → ℝ), a < d ∧ d < b := fun _ _ hab ↦
  let ⟨q, hq⟩ := exists_rat_btwn hab
  ⟨q, mem_range_self q, hq⟩

/-- The rational points of `Set.Icc (0 : ℝ) 1` are order-dense in it. -/
private theorem forall_lt_exists_mem_preimage_range_ratCast :
    ∀ a b : Icc (0 : ℝ) 1, a < b →
      ∃ d ∈ ((↑) : Icc (0 : ℝ) 1 → ℝ) ⁻¹' range ((↑) : ℚ → ℝ), a < d ∧ d < b := fun a b hab ↦
  let ⟨q, haq, hqb⟩ := exists_rat_btwn (Subtype.coe_lt_coe.2 hab)
  ⟨⟨q, a.property.1.trans haq.le, hqb.le.trans b.property.2⟩, mem_range_self q,
    Subtype.coe_lt_coe.1 haq, Subtype.coe_lt_coe.1 hqb⟩

/-- A dense subset of a densely ordered space with an order-closed topology is order-dense. -/
private theorem forall_lt_exists_mem_of_dense [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [DenselyOrdered α] {D : Set α} (hD : Dense D) :
    ∀ a b : α, a < b → ∃ d ∈ D, a < d ∧ d < b := fun _ _ hab ↦
  let ⟨d, hd, hd'⟩ := hD.exists_between hab
  ⟨d, hd, mem_Ioo.1 hd'⟩

/-! ### The interval -/

section Interval

/-- **Cantor's characterisation of the interval.** A nontrivial linear order in which every set
has a least upper bound and which has a countable order-dense subset is order isomorphic to
`[0, 1]`. -/
theorem nonempty_orderIso_Icc_of_isLUB [LinearOrder α] [Nontrivial α]
    (hsup : ∀ s : Set α, ∃ a, IsLUB s a) {D : Set α} (hD : D.Countable)
    (hdense : ∀ a b : α, a < b → ∃ d ∈ D, a < d ∧ d < b) :
    Nonempty (α ≃o Icc (0 : ℝ) 1) :=
  nonempty_orderIso_of_isLUB_of_countable hsup (fun _ ↦ exists_isLUB_of_compactSpace) hD hdense
    ((countable_range _).preimage Subtype.val_injective)
    forall_lt_exists_mem_preimage_range_ratCast

/-- **Cantor's characterisation of the interval** for a complete linear order: a nontrivial
complete linear order with a countable order-dense subset is order isomorphic to `[0, 1]`. -/
theorem nonempty_orderIso_Icc [CompleteLinearOrder α] [Nontrivial α] {D : Set α}
    (hD : D.Countable) (hdense : ∀ a b : α, a < b → ∃ d ∈ D, a < d ∧ d < b) :
    Nonempty (α ≃o Icc (0 : ℝ) 1) :=
  nonempty_orderIso_Icc_of_isLUB (fun s ↦ ⟨sSup s, isLUB_sSup s⟩) hD hdense

variable [TopologicalSpace α]

/-- A nontrivial complete linear order with a countable order-dense subset is, with its order
topology, homeomorphic to the unit interval. -/
theorem nonempty_homeomorph_unitInterval [CompleteLinearOrder α] [Nontrivial α] [OrderTopology α]
    {D : Set α} (hD : D.Countable) (hdense : ∀ a b : α, a < b → ∃ d ∈ D, a < d ∧ d < b) :
    Nonempty (α ≃ₜ unitInterval) :=
  let ⟨e⟩ := nonempty_orderIso_Icc hD hdense
  ⟨e.toHomeomorph⟩

/-- A nontrivial, densely ordered, complete linear order that is separable for its order topology
is homeomorphic to the unit interval. -/
theorem nonempty_homeomorph_unitInterval_of_separableSpace [CompleteLinearOrder α] [Nontrivial α]
    [DenselyOrdered α] [OrderTopology α] [TopologicalSpace.SeparableSpace α] :
    Nonempty (α ≃ₜ unitInterval) :=
  let ⟨_, hD, hDd⟩ := TopologicalSpace.exists_countable_dense α
  nonempty_homeomorph_unitInterval hD (forall_lt_exists_mem_of_dense hDd)

/-- **The arc among ordered spaces.** A nontrivial linear order with its order topology that is
compact, connected and separable is homeomorphic to the unit interval. Preconnectedness suffices,
since the space is nonempty. -/
theorem nonempty_homeomorph_unitInterval_of_compactSpace [LinearOrder α] [Nontrivial α]
    [OrderTopology α] [CompactSpace α] [PreconnectedSpace α] [TopologicalSpace.SeparableSpace α] :
    Nonempty (α ≃ₜ unitInterval) := by
  have := denselyOrdered_of_preconnectedSpace (X := α)
  obtain ⟨_, hD, hDd⟩ := TopologicalSpace.exists_countable_dense α
  obtain ⟨e⟩ := nonempty_orderIso_Icc_of_isLUB (fun _ ↦ exists_isLUB_of_compactSpace) hD
    (forall_lt_exists_mem_of_dense hDd)
  exact ⟨e.toHomeomorph⟩

end Interval

/-! ### The line -/

section Line

/-- **Cantor's characterisation of the line.** A nonempty linear order without least or greatest
element in which every nonempty set that is bounded above has a least upper bound, and which has
a countable order-dense subset, is order isomorphic to `ℝ`. -/
theorem nonempty_orderIso_real_of_isLUB [LinearOrder α] [Nonempty α] [NoMinOrder α]
    [NoMaxOrder α] (hsup : ∀ s : Set α, s.Nonempty → BddAbove s → ∃ a, IsLUB s a) {D : Set α}
    (hD : D.Countable) (hdense : ∀ a b : α, a < b → ∃ d ∈ D, a < d ∧ d < b) :
    Nonempty (α ≃o ℝ) :=
  nonempty_orderIso_of_isLUB_of_bddAbove_of_countable hsup
    (fun s hs hb ↦ ⟨sSup s, isLUB_csSup hs hb⟩) hD hdense (countable_range _)
    forall_lt_exists_mem_range_ratCast

/-- **Cantor's characterisation of the line** for a conditionally complete linear order: a
conditionally complete linear order without least or greatest element, with a countable
order-dense subset, is order isomorphic to `ℝ`. Such an order is nonempty, since it contains
`sSup ∅`. -/
theorem nonempty_orderIso_real [ConditionallyCompleteLinearOrder α] [NoMinOrder α]
    [NoMaxOrder α] {D : Set α} (hD : D.Countable)
    (hdense : ∀ a b : α, a < b → ∃ d ∈ D, a < d ∧ d < b) :
    Nonempty (α ≃o ℝ) :=
  have : Nonempty α := ⟨sSup ∅⟩
  nonempty_orderIso_real_of_isLUB (fun s hs hb ↦ ⟨sSup s, isLUB_csSup hs hb⟩) hD hdense

variable [TopologicalSpace α]

/-- A conditionally complete linear order without least or greatest element, with a countable
order-dense subset, is, with its order topology, homeomorphic to `ℝ`. -/
theorem nonempty_homeomorph_real [ConditionallyCompleteLinearOrder α] [NoMinOrder α]
    [NoMaxOrder α] [OrderTopology α] {D : Set α} (hD : D.Countable)
    (hdense : ∀ a b : α, a < b → ∃ d ∈ D, a < d ∧ d < b) :
    Nonempty (α ≃ₜ ℝ) :=
  let ⟨e⟩ := nonempty_orderIso_real hD hdense
  ⟨e.toHomeomorph⟩

/-- A densely ordered, conditionally complete linear order without least or greatest element
that is separable for its order topology is homeomorphic to `ℝ`. -/
theorem nonempty_homeomorph_real_of_separableSpace [ConditionallyCompleteLinearOrder α]
    [NoMinOrder α] [NoMaxOrder α] [DenselyOrdered α] [OrderTopology α]
    [TopologicalSpace.SeparableSpace α] : Nonempty (α ≃ₜ ℝ) :=
  let ⟨_, hD, hDd⟩ := TopologicalSpace.exists_countable_dense α
  nonempty_homeomorph_real hD (forall_lt_exists_mem_of_dense hDd)

end Line

end TauCeti
