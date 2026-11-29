/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

import Mathlib.Topology.Algebra.Valued.ValuedField

/-!
# `GL_n` of the valuation subring of a valued field

Let `K` be a field with a valuation `v` and valuation subring `𝒪`, carrying the valuation
topology. The subgroup `GL_n(𝒪)` of `GL_n(K)`, the image of `Matrix.GeneralLinearGroup.map`
along `𝒪 ⊆ K`, is open, and it is compact when `𝒪` is compact. For the ring of integers of a
nonarchimedean local field it is the maximal compact subgroup that defines the spherical Hecke
algebra.

## Main results

* `Valued.isOpenEmbedding_generalLinearGroup_map_valuationSubring`: `GL_n(𝒪) → GL_n(K)` is an
  open embedding.
* `Valued.isOpen_range_generalLinearGroup_map_valuationSubring`: `GL_n(𝒪)` is open in `GL_n(K)`.
* `Valued.isCompact_range_generalLinearGroup_map_valuationSubring`: `GL_n(𝒪)` is compact when `𝒪`
  is.
-/

public section

open Matrix Topology

namespace Valued

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
  (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The inclusion `GL_n(𝒪) → GL_n(K)` is an open embedding, as `𝒪` is open in `K`. -/
theorem isOpenEmbedding_generalLinearGroup_map_valuationSubring :
    IsOpenEmbedding
      (GeneralLinearGroup.map (n := ι) (Valued.v (R := K)).valuationSubring.subtype) :=
  IsOpenEmbedding.generalLinearGroup_map (isOpen_valuationSubring K).isOpenEmbedding_subtypeVal

/-- `GL_n(𝒪)` is open in `GL_n(K)`. -/
theorem isOpen_range_generalLinearGroup_map_valuationSubring :
    IsOpen (Set.range (GeneralLinearGroup.map (n := ι)
      (Valued.v (R := K)).valuationSubring.subtype)) :=
  (isOpenEmbedding_generalLinearGroup_map_valuationSubring ι).isOpen_range

/-- `GL_n(𝒪)` is compact in `GL_n(K)` when `𝒪` is compact. -/
theorem isCompact_range_generalLinearGroup_map_valuationSubring
    [CompactSpace (Valued.v (R := K)).valuationSubring] :
    IsCompact (Set.range (GeneralLinearGroup.map (n := ι)
      (Valued.v (R := K)).valuationSubring.subtype)) :=
  have : IsTopologicalRing (Valued.v (R := K)).valuationSubring :=
    Subring.instIsTopologicalRing (Valued.v (R := K)).valuationSubring.toSubring
  have : CompactSpace (Matrix ι ι (Valued.v (R := K)).valuationSubring) := Pi.compactSpace
  have : CompactSpace (GL ι (Valued.v (R := K)).valuationSubring) :=
    Units.isClosedEmbedding_embedProduct.compactSpace
  isCompact_range (isOpenEmbedding_generalLinearGroup_map_valuationSubring ι).continuous

end Valued
