/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EssentialImage
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Bundle.ULift.Basic

import TauCeti.Topology.VectorBundle.FiniteRank.Bundle.Atlas.Equivalence
import TauCeti.Topology.VectorBundle.FiniteRank.Bundle.ULift.Comparison

/-!
# Categorical equivalence and essential image for universe lifting of variable-rank vector bundles

Whenever every coordinate fibre `A.Fiber x` satisfies `Small.{w} (A.Fiber x)` (for example under
`[Small.{w} 𝕜]`, or when `IsEmpty X`), `FiniteRankBundle.uliftFunctor 𝕜 X` is an equivalence of
categories, deduced from `uliftToAtlasNatIso` (`Bundle/ULift/Comparison.lean`) and the fact that
`toAtlasFunctor 𝕜 X` is an equivalence (`Bundle/Atlas/Equivalence.lean`). Without any smallness
hypothesis on `𝕜`, `FiniteRankBundle.essImage_uliftFunctor_iff` and
`FiniteRankBundle.essImage_uliftFunctor_iff_small_or_rank_eq_zero` characterize the essential image
of `uliftFunctor.{w, w'} 𝕜 X`.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, §1.1.
* D. Husemoller, *Fibre Bundles*, Chapter 3.
-/

public section

open CategoryTheory

namespace TauCeti.FiniteRankBundle

universe w w' u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]

instance [∀ (A : FiniteRankAtlas 𝕜 X) (x : X), Small.{w} (A.Fiber x)] :
    (uliftFunctor.{w, w'} 𝕜 X).IsEquivalence := by
  have : ∀ (A : FiniteRankAtlas 𝕜 X) (x : X), Small.{max w w'} (A.Fiber x) := fun A x ↦
    @Small.trans_univLE.{w, max w w'} (A.Fiber x) (‹∀ A x, Small.{w} (A.Fiber x)› A x)
      inferInstance
  have := Functor.isEquivalence_of_iso (uliftToAtlasNatIso.{w, w'} 𝕜 X).symm
  exact Functor.isEquivalence_of_comp_right (uliftFunctor 𝕜 X) (toAtlasFunctor 𝕜 X)

instance (priority := 50) [IsEmpty X] : (uliftFunctor.{w, w'} 𝕜 X).IsEquivalence :=
  letI : ∀ (A : FiniteRankAtlas 𝕜 X) (x : X), Small.{w} (A.Fiber x) :=
    fun _ x ↦ IsEmpty.elim ‹_› x
  inferInstance

/-- A bundle `W : FiniteRankBundle.{max w w'} 𝕜 X` lies in the essential image of
`uliftFunctor.{w, w'} 𝕜 X` if and only if every fibre `W.Fiber x` is `Small.{w}`. -/
theorem essImage_uliftFunctor_iff (W : FiniteRankBundle.{max w w'} 𝕜 X) :
    (uliftFunctor.{w, w'} 𝕜 X).essImage W ↔ ∀ x : X, Small.{w} (W.Fiber x) := by
  refine ⟨fun ⟨V, ⟨e⟩⟩ x ↦ ?_, fun h ↦ ?_⟩
  · have he : ((uliftFunctor.{w, w'} 𝕜 X).obj V).Fiber x ≃ W.Fiber x :=
      { toFun := e.hom.fiberMap x
        invFun := e.inv.fiberMap x
        left_inv v := by
          have h := DFunLike.congr_fun (congrArg (fun f ↦ f.fiberMap x) e.hom_inv_id) v
          simpa only [fiberMap_comp, LinearMap.comp_apply, fiberMap_id, LinearMap.id_apply] using h
        right_inv w := by
          have h := DFunLike.congr_fun (congrArg (fun f ↦ f.fiberMap x) e.inv_hom_id) w
          simpa only [fiberMap_comp, LinearMap.comp_apply, fiberMap_id, LinearMap.id_apply]
            using h }
    exact small_map (he.symm.trans Equiv.ulift)
  · have : ∀ x : X, Small.{w} (W.toAtlas.Fiber x) := fun x ↦
      small_map (W.fiberContinuousLinearEquiv x).toEquiv.symm
    refine ⟨W.toAtlas.toBundle, ⟨fullyFaithfulToAtlasFunctor.preimageIso ?_⟩⟩
    exact (uliftToAtlasNatIso.{w, w'} 𝕜 X).app W.toAtlas.toBundle ≪≫
      FiniteRankAtlas.toAtlasToBundleIso.{w} W.toAtlas

/-- A bundle `W : FiniteRankBundle.{max w w'} 𝕜 X` lies in the essential image of
`uliftFunctor.{w, w'} 𝕜 X` if and only if either `Small.{w} 𝕜` or `W.rank` is identically zero. -/
theorem essImage_uliftFunctor_iff_small_or_rank_eq_zero
    (W : FiniteRankBundle.{max w w'} 𝕜 X) :
    (uliftFunctor.{w, w'} 𝕜 X).essImage W ↔ Small.{w} 𝕜 ∨ ∀ x : X, W.rank x = 0 := by
  rw [essImage_uliftFunctor_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases h0 : ∀ x : X, W.rank x = 0
    · exact Or.inr h0
    · push Not at h0
      obtain ⟨x, hx⟩ := h0
      have : Nonempty (Fin (W.rank x)) := ⟨⟨0, Nat.pos_of_ne_zero hx⟩⟩
      exact Or.inl <| @small_of_injective 𝕜 (W.Fiber x) (h x)
        (fun c ↦ (W.fiberContinuousLinearEquiv x).symm (fun _ ↦ c))
        fun _ _ hc ↦ congrFun ((W.fiberContinuousLinearEquiv x).symm.injective hc)
          (Classical.arbitrary _)
  · rintro (h𝕜 | h0) x
    · exact small_map (W.fiberContinuousLinearEquiv x).toEquiv
    · have : Subsingleton (Fin (W.rank x) → 𝕜) := by rw [h0 x]; infer_instance
      have : Subsingleton (W.Fiber x) := (W.fiberContinuousLinearEquiv x).injective.subsingleton
      infer_instance

end TauCeti.FiniteRankBundle
