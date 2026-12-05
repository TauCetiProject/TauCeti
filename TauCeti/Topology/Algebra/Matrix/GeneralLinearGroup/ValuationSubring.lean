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
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# `GL_n` of the valuation subring of a valued field

Let `K` be a field with a valuation `v` and valuation subring `𝒪`, carrying the valuation
topology. The subgroup `GL_n(𝒪)` of `GL_n(K)`, the image of `Matrix.GeneralLinearGroup.map`
along `𝒪 ⊆ K`, is open, and it is compact when `𝒪` is compact. For the ring of integers of a
nonarchimedean local field it is the maximal compact subgroup that defines the spherical Hecke
algebra. More generally, the principal congruence subgroup `ker (GL_n(𝒪) → GL_n(k))` and the
preimage in `GL_n(𝒪)` of any subgroup `H ≤ GL_n(k)` are open in `GL_n(K)`, and compact when `𝒪`
is compact.

## Main results

* `Valued.isOpenEmbedding_generalLinearGroup_map_valuationSubring`: `GL_n(𝒪) → GL_n(K)` is an
  open embedding.
* `Valued.isOpen_range_generalLinearGroup_map_valuationSubring`: `GL_n(𝒪)` is open in `GL_n(K)`.
* `Valued.isCompact_range_generalLinearGroup_map_valuationSubring`: `GL_n(𝒪)` is compact when `𝒪`
  is.
* `TauCeti.mem_map_ker_residue_iff_valued`: membership in `ker (GL_m(𝒪) → GL_m(k))` inside
  `GL_m(K)` via `Valued.v`.
* `TauCeti.isOpen_map_ker_residue`: `ker (GL_m(𝒪) → GL_m(k))` is open in `GL_m(K)`.
* `TauCeti.isOpen_map_comap_residue`: the preimage in `GL_m(𝒪)` of any subgroup `H ≤ GL_m(k)` is
  open in `GL_m(K)`.
* `TauCeti.isCompact_map_comap_residue`: when `𝒪` is compact, the preimage in `GL_m(𝒪)` of any
  subgroup `H ≤ GL_m(k)` is compact in `GL_m(K)`.

The residue-preimage results are adapted from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic PBC), `src/Lib/LocalGL/Iwahori/ParahoricStructure.lean`
(`New.residuePreimage` and `New.isCompact_residuePreimage`).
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
  isCompact_range (isOpenEmbedding_generalLinearGroup_map_valuationSubring ι).continuous

end Valued

namespace TauCeti

section ResiduePreimage

variable {K Γ₀ m : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
  [Fintype m] [DecidableEq m]

/-- Membership in the image of `ker (GL_m(𝒪) → GL_m(k))` inside `GL_m(K)` via `Valued.v`: every
entry of `g - 1` has `Valued.v`-valuation `< 1` (equivalently, `g` is entrywise congruent to the
identity matrix `1` modulo valuation `< 1`). -/
theorem mem_map_ker_residue_iff_valued {g : GL m K} :
    g ∈ ((GeneralLinearGroup.map (n := m)
        (IsLocalRing.residue (Valued.v (R := K)).valuationSubring)).ker.map
        (GeneralLinearGroup.map (algebraMap _ K))) ↔
      ∀ i j : m, Valued.v ((g : Matrix m m K) i j - (1 : Matrix m m K) i j) < 1 := by
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  simp only [ValuationSubring.mem_map_ker_residue_iff, heq.lt_one_iff_lt_one.symm]

/-- The principal congruence subgroup `ker (GL_m(𝒪) → GL_m(k))` is open in `GL_m(K)`. -/
theorem isOpen_map_ker_residue :
    IsOpen (((GeneralLinearGroup.map (n := m)
      (IsLocalRing.residue (Valued.v (R := K)).valuationSubring)).ker.map
      (GeneralLinearGroup.map (algebraMap _ K)) : Subgroup (GL m K)) : Set (GL m K)) := by
  have hopen_lt : IsOpen {x : K | Valued.v x < (1 : Γ₀)} := by
    simpa [Valuation.restrict_lt_iff] using Valued.isOpen_ball K 1
  convert isOpen_iInter_of_finite fun i : m ↦ isOpen_iInter_of_finite fun j : m ↦
    hopen_lt.preimage
      ((Units.continuous_val.matrix_elem i j).sub (continuous_const (y := (1 : Matrix m m K) i j)))
  ext g
  simp only [SetLike.mem_coe, mem_map_ker_residue_iff_valued, Set.mem_iInter, Set.mem_preimage,
    Set.mem_ofPred_eq, Pi.sub_apply]

/-- The preimage in `GL_m(𝒪)` of any subgroup `H ≤ GL_m(k)` is open in `GL_m(K)`. -/
theorem isOpen_map_comap_residue
    (H : Subgroup (GL m (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring))) :
    IsOpen (((H.comap (GeneralLinearGroup.map
      (IsLocalRing.residue (Valued.v (R := K)).valuationSubring))).map
      (GeneralLinearGroup.map (algebraMap _ K)) : Subgroup (GL m K)) : Set (GL m K)) :=
  Subgroup.isOpen_mono (Subgroup.map_mono (MonoidHom.ker_le_comap _ H)) isOpen_map_ker_residue

/-- When `𝒪` is compact, the preimage in `GL_m(𝒪)` of any `H ≤ GL_m(k)` is compact in `GL_m(K)`. -/
theorem isCompact_map_comap_residue [CompactSpace (Valued.v (R := K)).valuationSubring]
    (H : Subgroup (GL m (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring))) :
    IsCompact (((H.comap (GeneralLinearGroup.map
      (IsLocalRing.residue (Valued.v (R := K)).valuationSubring))).map
      (GeneralLinearGroup.map (algebraMap _ K)) : Subgroup (GL m K)) : Set (GL m K)) := by
  have hmap : algebraMap (Valued.v (R := K)).valuationSubring K =
      (Valued.v (R := K)).valuationSubring.subtype :=
    RingHom.ext fun x ↦ ValuationSubring.algebraMap_apply _ x
  refine (Valued.isCompact_range_generalLinearGroup_map_valuationSubring m).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_map_comap_residue H)) ?_
  rintro _ ⟨g, -, rfl⟩
  exact ⟨g, congrArg (fun f ↦ GeneralLinearGroup.map f g) hmap.symm⟩

end ResiduePreimage

end TauCeti
