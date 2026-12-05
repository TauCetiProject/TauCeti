/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic

import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Topology of parahoric subgroups of `GL_m`

Let `K` be a valued field with valuation `v : Valuation K Γ₀` and valuation subring `𝒪`, and let
`m` be a finite index type. This file deduces the openness and compactness of the parahoric
subgroup `TauCeti.parahoricSubgroup τ (maximalIdeal 𝒪)` inside `GL_m(K)` from the general
residue-preimage results in `TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring`.

## Main results

* `TauCeti.isOpen_map_parahoricSubgroup`: `parahoricSubgroup τ (maximalIdeal 𝒪)` is open in
  `GL_m(K)`.
* `TauCeti.isCompact_map_parahoricSubgroup`: when `𝒪` is compact,
  `parahoricSubgroup τ (maximalIdeal 𝒪)` is compact in `GL_m(K)`.

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic PBC),
`src/Lib/LocalGL/Iwahori/ParahoricStructure.lean` (`CompactSpace (blockParahoric b)`).
-/

public section

namespace TauCeti

open Matrix

variable {K Γ₀ m α : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
  [Fintype m] [DecidableEq m] [LinearOrder α]

/-- Every parahoric subgroup `parahoricSubgroup τ (maximalIdeal 𝒪)` is open in `GL_m(K)`. -/
theorem isOpen_map_parahoricSubgroup (τ : m → α) :
    IsOpen (((parahoricSubgroup τ
      (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
      (GeneralLinearGroup.map (algebraMap _ K)) : Subgroup (GL m K)) : Set (GL m K)) := by
  rw [← comap_generalLinearGroupMap_residue_blockTriangularGroup]
  exact isOpen_map_comap_residue (K := K) (blockTriangularGroup _ (OrderDual.toDual ∘ τ))

/-- When `𝒪` is compact, `parahoricSubgroup τ (maximalIdeal 𝒪)` is compact in `GL_m(K)`. -/
theorem isCompact_map_parahoricSubgroup [CompactSpace (Valued.v (R := K)).valuationSubring]
    (τ : m → α) :
    IsCompact (((parahoricSubgroup τ
      (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
      (GeneralLinearGroup.map (algebraMap _ K)) : Subgroup (GL m K)) : Set (GL m K)) := by
  rw [← comap_generalLinearGroupMap_residue_blockTriangularGroup]
  exact isCompact_map_comap_residue (K := K) (blockTriangularGroup _ (OrderDual.toDual ∘ τ))

end TauCeti
