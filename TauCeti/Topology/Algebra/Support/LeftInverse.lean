/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Support

/-!
# Pullback along a map with a continuous left inverse

Precomposing a function of compact (multiplicative) support with a continuous map `f` that has a
continuous left inverse `f'` keeps the support compact: the topological support of the pullback
lies in the compact image under `f'` of the topological support of the function. Unlike Mathlib's
`HasCompactMulSupport.comp_isClosedEmbedding`, this needs no closed embedding; obtaining one from a
continuous left inverse by `Function.LeftInverse.isClosedEmbedding` would require `T2Space`.

## Main results

* `HasCompactMulSupport.comp_of_leftInverse`, `HasCompactSupport.comp_of_leftInverse`: the
  pullback of a function of compact (multiplicative) support along a continuous map with a
  continuous left inverse has compact (multiplicative) support.
-/

public section

/-- Precomposing with a continuous map `f` that has a continuous left inverse `f'` preserves
compact multiplicative support: the topological multiplicative support of `x ↦ g (f x)` lies in
the compact image under `f'` of that of `g`. -/
@[to_additive /-- Precomposing with a continuous map `f` that has a continuous left inverse `f'`
preserves compact support: the topological support of `x ↦ g (f x)` lies in the compact image
under `f'` of that of `g`. -/]
theorem HasCompactMulSupport.comp_of_leftInverse {X Y M : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [One M] {g : Y → M} (hg : HasCompactMulSupport g) {f : X → Y}
    {f' : Y → X} (hf : Continuous f) (hf' : Continuous f') (h : Function.LeftInverse f' f) :
    HasCompactMulSupport fun x ↦ g (f x) :=
  (hg.isCompact.image hf').of_isClosed_subset (isClosed_mulTSupport _) <|
    (mulTSupport_comp_subset_preimage g hf).trans (Set.preimage_subset_image_of_inverse h _)
