/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Topology.Compactness.Compact

/-!
# Compact subsets of the source of a partial equivalence

A continuous inverse on the target pulls compact coordinate bounds back into the source.
-/

public section

open Set

namespace PartialEquiv

/-- If `W` lies in the source and maps into a compact subset `K` of the target, a continuous
inverse on the target gives a compact subset of the source containing `W`. -/
theorem exists_isCompact_between_source_of_mapsTo {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : PartialEquiv X Y) {K : Set Y} {W : Set X}
    (hK : IsCompact K) (hKt : K ⊆ e.target) (hW : W ⊆ e.source) (hWK : MapsTo e W K)
    (hsymm : ContinuousOn e.symm e.target) :
    ∃ L : Set X, IsCompact L ∧ W ⊆ L ∧ L ⊆ e.source := by
  refine ⟨e.symm '' K, hK.image_of_continuousOn (hsymm.mono hKt), ?_, ?_⟩
  · exact fun x hx ↦ ⟨e x, hWK hx, e.left_inv (hW hx)⟩
  · exact image_subset_iff.2 fun _ hy ↦ e.map_target (hKt hy)

end PartialEquiv
