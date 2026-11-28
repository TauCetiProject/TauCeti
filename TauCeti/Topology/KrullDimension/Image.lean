/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Topology.KrullDimension.ClosedCover

/-!
# Dimensions of finite unions and image closures

For a subset whose closure has finitely many irreducible components, a continuous map from a
quasi-sober space bounds its image dimension whenever it bounds the dimensions of the closures
of the individual points. Apply the pointwise comparison to the generic point of each component
and take the supremum over this finite closed cover. The empty set is included.
-/

public section

open Set Topology TopologicalSpace

namespace TauCeti

/-- The dimension of the closure of a finite union is the supremum of the individual
closure dimensions, including for the empty family. -/
theorem topologicalKrullDim_closure_iUnion {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (s : ι → Set X) :
    topologicalKrullDim (closure (⋃ i, s i)) = ⨆ i, topologicalKrullDim (closure (s i)) := by
  let U := ⋃ i, closure (s i)
  rw [closure_iUnion_of_finite]
  change topologicalKrullDim U = _
  rw [topologicalKrullDim_eq_iSup_of_isClosed
    (fun i ↦ (Subtype.val : U → X) ⁻¹' closure (s i))
    (fun i ↦ isClosed_closure.preimage continuous_subtypeVal)
    (fun y ↦ by
      change ∃ i, (y : X) ∈ closure (s i)
      exact Set.mem_iUnion.mp y.property)]
  apply iSup_congr
  intro i
  have h := (IsEmbedding.subtypeVal (p := (· ∈ U))).topologicalKrullDim_preimage (closure (s i))
  have hi : closure (s i) ⊆ U := Set.subset_iUnion (fun j ↦ closure (s j)) i
  rwa [Subtype.range_val, Set.inter_eq_left.mpr hi] at h


/-- To bound the dimension of an image closure, it suffices to compare point closures in the
source subset's closure, provided this closure has finitely many irreducible components. -/
theorem topologicalKrullDim_closure_image_le_of_singleton {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [QuasiSober X] {f : X → Y} (hf : Continuous f)
    (A : Set X) (hA : (irreducibleComponents ↥(closure A)).Finite)
    (h : ∀ x ∈ closure A, topologicalKrullDim (closure {f x}) ≤ topologicalKrullDim (closure {x})) :
    topologicalKrullDim (closure (f '' A)) ≤ topologicalKrullDim (closure A) := by
  let C := closure A
  let B (i : irreducibleComponents ↥C) : Set X := Subtype.val '' i.val
  have hcov : (⋃ i, B i) = C := by
    change (⋃ i : irreducibleComponents ↥C, Subtype.val '' i.val) = C
    rw [← image_iUnion, ← sUnion_eq_iUnion, sUnion_irreducibleComponents, image_univ,
      Subtype.range_val]
  let : Finite (irreducibleComponents ↥C) := hA.to_subtype
  rw [← closure_image_closure hf]
  change topologicalKrullDim (closure (f '' C)) ≤ _
  conv_lhs => rw [← hcov, image_iUnion, topologicalKrullDim_closure_iUnion]
  refine iSup_le fun i ↦ ?_
  have hi : IsIrreducible (B i) := i.property.1.image _ continuous_subtypeVal.continuousOn
  have hξ := hi.isGenericPoint_genericPoint_closure
  have hη : IsGenericPoint (f hi.genericPoint) (closure (f '' B i)) := by
    simpa only [closure_image_closure hf] using hξ.image hf
  have hsub : closure (B i) ⊆ C := closure_minimal (hcov ▸ subset_iUnion B i) isClosed_closure
  rw [← hη.def]
  refine (h _ (hsub hξ.mem)).trans ?_
  rw [hξ.def]
  exact (IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le

end TauCeti
