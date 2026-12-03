/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Topology.KrullDimension.ClosedCover

/-!
# Dimensions of image closures

For a subset whose closure has finitely many irreducible components with generic points, a
continuous map bounds the dimension of the image closure whenever it bounds the dimensions of
individual point closures. Take the supremum over this finite closed cover. Quasi-sobriety of
the source supplies the generic points. The empty set is included.
-/

public section

open Set Topology TopologicalSpace

namespace TauCeti

/-- To bound the dimension of an image closure, it suffices to compare point closures in the
source subset's closure, provided it has finitely many irreducible components and each has a
generic point. In a quasi-sober source the generic-point condition is automatic. -/
theorem topologicalKrullDim_closure_image_le_of_singleton {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    (A : Set X) (hA : (irreducibleComponents ↥(closure A)).Finite)
    (h : ∀ x ∈ closure A, topologicalKrullDim (closure {f x}) ≤ topologicalKrullDim (closure {x}))
    (hgen : ∀ i : irreducibleComponents ↥(closure A), ∃ x, IsGenericPoint x i.val := by
      let := (isClosed_closure (s := A)).isClosedEmbedding_subtypeVal.quasiSober
      exact fun i ↦ QuasiSober.sober i.property.1
        (isClosed_of_mem_irreducibleComponents _ i.property)) :
    topologicalKrullDim (closure (f '' A)) ≤ topologicalKrullDim (closure A) := by
  let C := closure A
  let B (i : irreducibleComponents ↥C) : Set X := Subtype.val '' i.val
  have hcov : (⋃ i, B i) = C := by
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨i, p, -, rfl⟩ := Set.mem_iUnion.mp hy
      exact p.property
    · intro y hy
      let p : C := ⟨y, hy⟩
      exact Set.mem_iUnion.mpr ⟨⟨_, irreducibleComponent_mem_irreducibleComponents p⟩,
        p, mem_irreducibleComponent, rfl⟩
  let : Finite (irreducibleComponents ↥C) := hA.to_subtype
  calc
    topologicalKrullDim (closure (f '' A)) = topologicalKrullDim (closure (f '' C)) :=
      congrArg (fun Z : Set Y ↦ topologicalKrullDim Z) (closure_image_closure hf).symm
    _ = ⨆ i, topologicalKrullDim (closure (f '' B i)) := by
      conv_lhs => rw [← hcov, image_iUnion, topologicalKrullDim_closure_iUnion]
    _ ≤ _ := ?_
  refine iSup_le fun i ↦ ?_
  obtain ⟨p, hp⟩ := hgen i
  have hξ : IsGenericPoint (p : X) (closure (B i)) := hp.image continuous_subtypeVal
  have hη : IsGenericPoint (f p) (closure (f '' B i)) := by
    simpa only [closure_image_closure hf] using hξ.image hf
  have hsub : closure (B i) ⊆ C := closure_minimal (hcov ▸ subset_iUnion B i) isClosed_closure
  rw [← hη.def]
  refine (h _ (hsub hξ.mem)).trans ?_
  rw [hξ.def]
  exact (IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le

end TauCeti
