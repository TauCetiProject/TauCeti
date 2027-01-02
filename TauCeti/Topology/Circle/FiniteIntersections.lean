/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Perfect
import Mathlib.Tactic.TypeStar
import TauCeti.Topology.Circle.Subcontinuum
import TauCeti.Topology.Connected.TotallyDisconnected

/-!
# Finite intersections on sets admitting a continuous injection into the circle

In a space admitting a continuous injection into the circle, a set is finite if and only if it
has finitely many connected components and finite interior. A nontrivial preconnected subset is
preperfect, so it cannot meet the finite interior. The circle criterion then forces every
preconnected subset to be a subsingleton.

For a subset `S` of `A`, a continuous injection `A → Circle` and the relative closure condition
`S ⊆ closure (A \ S)` suffice to deduce finiteness from finitely many connected components. If
`A` has no isolated points, the relative closure condition also follows from finiteness of `S`.
Taking `S = A ∩ B` gives the intersection hypothesis of `TauCeti.HasFiniteCrossings.union` when
`A ∩ B` lies in the closure of `A \ B` and has finitely many connected components.

## References

* The PaperLib contributors establish the finite-intersection property for transverse polygonal
  paths and segments in [PlanarPolygonal.lean][polygonal-path].

[polygonal-path]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Topology/SurfaceMappingClass/PlanarPolygonal.lean#L1202-L1208
-/

public section

open Function Set Topology

variable {X : Type*} [TopologicalSpace X] {S : Set X}

namespace Continuous

/-- In a space admitting a continuous injection into the circle, a subset is finite if and only
if it has finitely many connected components and finite interior. -/
theorem finite_iff_finite_connectedComponents_and_finite_interior_of_injective_to_circle
    {f : X → Circle} (hf : Continuous f) (hi : Injective f) :
    S.Finite ↔ Finite (ConnectedComponents S) ∧ (interior S).Finite := by
  constructor
  · intro hS
    have : Finite S := hS.to_subtype
    exact ⟨Finite.of_surjective _ ConnectedComponents.surjective_coe, hS.subset interior_subset⟩
  · rintro ⟨hcomp, hint⟩
    have : T1Space X := t1Space_of_injective_of_continuous hi hf
    have : TotallyDisconnectedSpace S := by
      refine totallyDisconnectedSpace_subtype_iff.mpr fun T hTS hT ↦ ?_
      rcases T.subsingleton_or_nontrivial with hsmall | hnontrivial
      · exact hsmall
      have hpre := hT.preperfect_of_nontrivial hnontrivial
      have hclosure : T ⊆ closure (univ \ T) := by
        rw [← compl_eq_univ_sdiff, closure_compl]
        intro x hxT hxInt
        have hx : x ∈ interior S ∩ T := ⟨interior_mono hTS hxInt, hxT⟩
        exact (Set.Infinite.of_accPt ((hpre.open_inter isOpen_interior) x hx))
          (hint.subset inter_subset_left)
      exact
        (hf.comp continuous_subtypeVal).subsingleton_of_subset_closure_sdiff_of_injective_to_circle
          (hi.comp Subtype.val_injective) (subset_univ _) hT hclosure
    exact finite_coe_iff.mp (Finite.of_injective _ ConnectedComponents.mk_injective)

/-- If `A` admits a continuous injection into the circle, a subset `S` of `A` with finitely many
connected components is finite provided `S` lies in the closure of `A \ S`. -/
theorem finite_of_subset_closure_sdiff_of_injective_to_circle {A : Set X} {f : A → Circle}
    (hf : Continuous f) (hi : Injective f) (hSA : S ⊆ A) (hclosure : S ⊆ closure (A \ S))
    (hcomp : Finite (ConnectedComponents S)) : S.Finite := by
  have : TotallyDisconnectedSpace S :=
    totallyDisconnectedSpace_subtype_iff.mpr fun T hTS hT ↦
      hf.subsingleton_of_subset_closure_sdiff_of_injective_to_circle hi (hTS.trans hSA) hT
        (hTS.trans (hclosure.trans (closure_mono (sdiff_subset_sdiff_right hTS))))
  exact finite_coe_iff.mp (Finite.of_injective _ ConnectedComponents.mk_injective)

/-- Suppose `A` has no isolated points and admits a continuous injection into the circle. A
subset `S` of `A` is finite if and only if it has finitely many connected components and lies in
the closure of `A \ S`. -/
theorem finite_iff_finite_connectedComponents_and_subset_closure_sdiff_of_injective_to_circle
    {A : Set X} [PerfectSpace A] {f : A → Circle}
    (hf : Continuous f) (hi : Injective f) (hSA : S ⊆ A) :
    S.Finite ↔ Finite (ConnectedComponents S) ∧ S ⊆ closure (A \ S) := by
  constructor
  · intro hS
    have : Finite S := hS.to_subtype
    have : T1Space A := t1Space_of_injective_of_continuous hi hf
    have hdense : Dense ((Subtype.val : A → X) ⁻¹' S)ᶜ := by
      rw [compl_eq_univ_sdiff]
      exact dense_univ.sdiff_finite (hS.preimage Subtype.val_injective.injOn)
    rw [Subtype.dense_iff, image_compl_preimage, Subtype.range_coe] at hdense
    exact ⟨Finite.of_surjective _ ConnectedComponents.surjective_coe, hSA.trans hdense⟩
  · rintro ⟨hcomp, hclosure⟩
    exact hf.finite_of_subset_closure_sdiff_of_injective_to_circle hi hSA hclosure hcomp

end Continuous
