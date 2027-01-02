/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Topology.Category.TopCat.Basic
public import TauCeti.Topology.ContinuousMap.CodRestrict
import TauCeti.Topology.Category.TopCat.Pushout

/-!
# A union of two closed subspaces is a pushout

Let `A` be a closed subset of a space `X` and `j : W → X` a closed embedding. Then `A ∪ j(W)` is
the pushout of `A` and `W` along `j⁻¹(A)` (`TauCeti.isPushout_union_range`). In this way statements
about pushouts in `TopCat` apply to subspaces of `X`.
-/

public section

open CategoryTheory Set Topology

universe u

namespace TauCeti

variable {W X : Type u} [TopologicalSpace W] [TopologicalSpace X] {A : Set X} {j : C(W, X)}

/-- **A union of two closed subspaces is a pushout.** If `A ⊆ X` is closed and `j : W → X` is a
closed embedding, then `A ∪ j(W)` is obtained from `A` by attaching `W` along `j⁻¹(A)`. -/
theorem isPushout_union_range (hA : IsClosed A) (hj : IsClosedEmbedding j) :
    IsPushout (TopCat.ofHom ⟨((↑) : j ⁻¹' A → W), continuous_subtypeVal⟩)
      (TopCat.ofHom (j.mapsToRestrict (mapsTo_preimage j A)))
      (TopCat.ofHom (j.codRestrict (A ∪ range j) fun w ↦ .inr ⟨w, rfl⟩))
      (TopCat.ofHom (ContinuousMap.inclusion (subset_union_left (s := A) (t := range j)))) := by
  have hval (w : W) : (j.codRestrict (A ∪ range j) (fun w ↦ .inr ⟨w, rfl⟩) w : X) = j w :=
    j.coe_codRestrict_apply _ _ w
  refine .of_isClosedEmbedding_of_range_union_range ?_ ?_ ?_ ?_ ?_
  · ext w
    simpa using hval w
  · refine .of_continuous_injective_isClosedMap (ContinuousMap.continuous _)
      (fun w w' h ↦ hj.injective ((hval w).symm.trans ((congrArg Subtype.val h).trans (hval w'))))
      fun s hs ↦ ?_
    convert (hj.isClosedMap s hs).preimage (continuous_subtypeVal (p := (· ∈ A ∪ range j))) using 1
    rw [← preimage_image_eq (_ '' s) Subtype.val_injective, image_image]
    exact congrArg _ (image_congr fun w _ ↦ hval w)
  · exact .inclusion subset_union_left (hA.preimage continuous_subtypeVal)
  · refine eq_univ_of_forall ?_
    rintro ⟨x, hx | ⟨w, rfl⟩⟩
    exacts [.inr ⟨⟨x, hx⟩, rfl⟩, .inl ⟨w, Subtype.ext (hval w)⟩]
  · rintro w ⟨a, ha⟩ h
    have h' : j w = a := (hval w).symm.trans (congrArg Subtype.val h)
    subst h'
    exact ⟨⟨w, ha⟩, rfl, Subtype.ext (j.coe_mapsToRestrict_apply _ _)⟩

end TauCeti
