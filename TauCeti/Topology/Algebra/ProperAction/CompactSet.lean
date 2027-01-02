/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Maps.Proper.LocallyCompact

/-!
# Proper actions on products of a closed set and a compact set

Let a group `G` act properly on a space `X`. Then `(g, x) ↦ g • x` is a proper map on `s × t` when
`s ⊆ G` is closed and `t ⊆ X` is compact. So if moreover `s` is weakly locally compact and `s • t`
is all of `X`, then `X` is weakly locally compact.

## Main results

* `IsClosed.isProperMap_smul_of_isCompact`, with its additive form
  `IsClosed.isProperMap_vadd_of_isCompact`: for a proper action, `s × t → X`, `(g, x) ↦ g • x`, is
  proper for `s` closed and `t` compact.
* `IsClosed.weaklyLocallyCompactSpace_of_smul_eq_univ`, with its additive form
  `IsClosed.weaklyLocallyCompactSpace_of_vadd_eq_univ`: a space `X = s • t` with a proper action is
  weakly locally compact if `s` is closed and weakly locally compact and `t` is compact.
-/

public section

open Set
open scoped Pointwise

variable {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X] [TopologicalSpace X]
  [ProperSMul G X] {s : Set G} {t : Set X}

/-- **A proper action is a proper map on a closed set times a compact set**: if `G` acts properly on
`X`, the map `s × t → X`, `(g, x) ↦ g • x`, is proper for `s ⊆ G` closed and `t ⊆ X` compact. -/
@[to_additive /-- **A proper additive action is a proper map on a closed set times a compact set**:
if `G` acts properly on `X`, the map `s × t → X`, `(g, x) ↦ g +ᵥ x`, is proper for `s ⊆ G` closed
and `t ⊆ X` compact. -/]
theorem IsClosed.isProperMap_smul_of_isCompact (hs : IsClosed s) (ht : IsCompact t) :
    IsProperMap fun x : s × t ↦ (x.1 : G) • (x.2 : X) := by
  have : CompactSpace t := isCompact_iff_compactSpace.mp ht
  exact (isProperMap_fst_of_compactSpace.comp
    (ProperSMul.isProperMap_smul_pair_set (G := G) (X := X) (t := t))).comp
    (hs.isProperMap_subtypeVal.prodMap isProperMap_id)

/-- If `G` acts properly on `X` and `X = s • t` with `s ⊆ G` closed and weakly locally compact and
`t ⊆ X` compact, then `X` is weakly locally compact. -/
@[to_additive /-- If an additive group `G` acts properly on `X` and `X = s +ᵥ t` with `s ⊆ G` closed
and weakly locally compact and `t ⊆ X` compact, then `X` is weakly locally compact. -/]
theorem IsClosed.weaklyLocallyCompactSpace_of_smul_eq_univ [WeaklyLocallyCompactSpace s]
    (hs : IsClosed s) (ht : IsCompact t) (hst : s • t = univ) : WeaklyLocallyCompactSpace X := by
  have : CompactSpace t := isCompact_iff_compactSpace.mp ht
  refine (hs.isProperMap_smul_of_isCompact ht).weaklyLocallyCompactSpace_of_surjective fun y ↦ ?_
  obtain ⟨g, hg, x, hx, h⟩ := mem_smul.mp (hst ▸ mem_univ y)
  exact ⟨(⟨g, hg⟩, ⟨x, hx⟩), h⟩
