/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.FiberBundle.Constructions

/-!
# The atlas of a pullback bundle

Mathlib's fibre bundle structure on the pullback `f *ᵖ E` of a fibre bundle `E` along a continuous
map `f` has as its atlas the pullbacks `e.pullback f` of the trivializations `e` in the atlas of
`E`. This file registers that membership as an instance
(`Bundle.Trivialization.memTrivializationAtlas_pullback`), so that constructions requiring
`MemTrivializationAtlas`, such as the transition cocycles of an atlas or the trivializations of
Hom bundles, apply to pulled-back trivializations directly. The map `f` may be any bundled map
in a `ContinuousMapClass`.

This needs only the fibre bundle structure, not a linear one. It is kept apart from
`TauCeti.Topology.FiberBundle.Pullback`, whose scalar action instances on the pullback fibres
interfere with instance search for Mathlib's module structure on them, so that vector-bundle code
can import it.
-/

public section

open Bundle

namespace Bundle.Trivialization

variable {B B' F : Type*} {E : B → Type*} [TopologicalSpace B] [TopologicalSpace B']
  [TopologicalSpace F] [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, Nonempty (E b)] [FiberBundle F E]
  {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B]

/-- Pulling back an atlas trivialization gives an atlas trivialization of the pullback bundle. -/
instance memTrivializationAtlas_pullback (e : Trivialization F (π F E))
    [MemTrivializationAtlas e] (f : K) : MemTrivializationAtlas (e.pullback f) :=
  ⟨e, inferInstance, rfl⟩

end Bundle.Trivialization
