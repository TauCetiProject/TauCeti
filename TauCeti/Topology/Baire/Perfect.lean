/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Perfect
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Topology.Perfect

/-!
# Countable sets in Baire spaces: meagreness and isolated points

In a `T₁` space a point that is not isolated is a closed set with empty interior, so it is nowhere
dense. Hence in a perfect `T₁` space every countable set is meagre, being a countable union of
nowhere dense singletons. In a nonempty perfect Baire space a comeagre set is not meagre, so it is
uncountable.

These facts are how Baire category arguments on Cantor space `ℕ → Bool` and on other perfect
Polish spaces produce uncountably many points: a property holding on a comeagre set holds at
uncountably many points, and a countable exceptional set is negligible. For example, an
equivalence relation whose classes are countable has meagre classes.

In particular a nonempty perfect compact Hausdorff space is uncountable, so a nonempty countable
compact subset of a Hausdorff space has an isolated point.

## Main results

* `TauCeti.isNowhereDense_singleton`: in a `T₁` space, a non-isolated point is nowhere dense.
* `Set.Countable.isMeagre`: in a perfect `T₁` space, every countable set is meagre.
* `TauCeti.not_countable_of_mem_residual`: in a nonempty perfect `T₁` Baire space, every comeagre
  set is uncountable; `TauCeti.uncountable_of_perfectSpace`: so is the space itself.
* `IsCompact.exists_not_accPt`: a nonempty countable compact subset of a Hausdorff space has a point
  at which it does not accumulate.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995, Section 8 (meagre sets and the Baire category theorem).
-/

public section

open Set Topology

variable {X : Type*} [TopologicalSpace X] [T1Space X]

namespace TauCeti

/-- In a `T₁` space, a point that is not isolated is a nowhere dense set. -/
theorem isNowhereDense_singleton (x : X) [(𝓝[≠] x).NeBot] : IsNowhereDense ({x} : Set X) :=
  isClosed_singleton.isNowhereDense_iff.2 (interior_singleton x)

end TauCeti

/-- **Countable sets are meagre in a perfect `T₁` space.** -/
theorem Set.Countable.isMeagre [PerfectSpace X] {s : Set X} (hs : s.Countable) : IsMeagre s := by
  simpa using isMeagre_biUnion hs fun x _ => (TauCeti.isNowhereDense_singleton x).isMeagre

namespace TauCeti

/-- **Comeagre sets are uncountable** in a nonempty perfect `T₁` Baire space. -/
theorem not_countable_of_mem_residual [PerfectSpace X] [BaireSpace X] [Nonempty X] {s : Set X}
    (hs : s ∈ residual X) : ¬s.Countable :=
  fun h => not_isMeagre_of_mem_residual hs h.isMeagre

variable (X) in
/-- A nonempty perfect `T₁` Baire space is uncountable. -/
theorem uncountable_of_perfectSpace [PerfectSpace X] [BaireSpace X] [Nonempty X] : Uncountable X :=
  not_countable_iff.1 fun _ => not_countable_of_mem_residual (X := X) Filter.univ_mem countable_univ

end TauCeti

omit [T1Space X] in
/-- **A countable compact set has an isolated point.** A nonempty countable compact subset of a
Hausdorff space contains a point that is not an accumulation point of it. -/
theorem IsCompact.exists_not_accPt [T2Space X] {K : Set X} (hK : IsCompact K) (hc : K.Countable)
    (hne : K.Nonempty) : ∃ x ∈ K, ¬AccPt x (Filter.principal K) := by
  by_contra! h
  have := isCompact_iff_compactSpace.1 hK
  have := hne.to_subtype
  have : PerfectSpace K := Topology.IsEmbedding.subtypeVal.preperfect_range.1 (by
    rwa [Subtype.range_coe])
  exact (TauCeti.uncountable_of_perfectSpace K).not_countable hc.to_subtype
