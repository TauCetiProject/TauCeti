/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import TauCeti.Topology.Algebra.PointTopology.Basic
import TauCeti.Topology.Algebra.PointTopology.Localization

/-!
# Points of a smooth algebra factor through standard smooth localizations

A smooth algebra `B` over `A` is covered by principal localizations that are standard smooth over
`A` (Mathlib's `Algebra.Smooth.exists_span_eq_top_isStandardSmooth`). A point of `B` with values in
a field therefore extends to one of these localizations, `B[1/g]`. Over a topological field the
points of `B[1/g]` are an open subspace of the points of `B`, so a local statement about the points
of a smooth algebra reduces to standard smooth algebras.
-/

public section

open Topology
open scoped TauCeti.PointTopology

namespace TauCeti.PointTopology

/-- Every point `x` of a smooth `A`-algebra `B`, with values in a topological field, is the
restriction of a point of a localization `B[1/g]` that is standard smooth over `A`, and the points
of `B[1/g]` are openly embedded in the points of `B`. -/
theorem exists_isStandardSmooth_isOpenEmbedding_localization {k K A B : Type*} [CommRing k]
    [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K] [T1Space K] [Algebra k K]
    [CommRing A] [CommRing B] [Algebra k B] [Algebra A B] [Algebra.Smooth A B] (x : B →ₐ[k] K) :
    ∃ g : B, Algebra.IsStandardSmooth A (Localization.Away g) ∧
      IsOpenEmbedding (fun y : Localization.Away g →ₐ[k] K ↦
        y.comp (IsScalarTower.toAlgHom k B (Localization.Away g))) ∧
      ∃ y : Localization.Away g →ₐ[k] K,
        y.comp (IsScalarTower.toAlgHom k B (Localization.Away g)) = x := by
  obtain ⟨s, hs, hst⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth A B
  obtain ⟨g, hg, hxg⟩ : ∃ g ∈ s, x g ≠ 0 := by
    by_contra! h
    have hle : Ideal.span s ≤ RingHom.ker (x : B →+* K) := Ideal.span_le.2 h
    exact RingHom.ker_ne_top (x : B →+* K) (top_le_iff.1 (hs ▸ hle))
  refine ⟨g, hst g hg, isOpenEmbedding_localization g Units.isEmbedding_val₀ ?_, ?_⟩
  · simpa only [isUnit_iff_ne_zero] using isOpen_ne
  · rw [← Set.mem_range, IsLocalization.Away.range_comp_toAlgHom g]
    exact isUnit_iff_ne_zero.2 hxg

end TauCeti.PointTopology
