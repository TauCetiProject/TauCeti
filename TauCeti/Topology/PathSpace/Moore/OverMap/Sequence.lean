/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.Topology.Category.TopCat.Basic
public import TauCeti.Topology.PathSpace.Moore.OverMap.Pullback

/-!
# Sequences of homotopy pullbacks

Let `θₙ : Dₙ → X` be a sequence of spaces over `X`, with maps `jₙ : Dₙ → Dₙ₊₁` over `X` up to Moore
paths (`TauCeti.MooreOverMap`). For a map `p : E → X` with Moore-path replacement `E'`, the homotopy
pullbacks `Dₙ ×_X E'` form a sequence of spaces along the maps

`(d, (e, γ)) ↦ (jₙ d, (e, γ ⋆ τₙ d))`,

where `τₙ d` are the paths of `jₙ`. These maps do not change the point `e`, so the projections
`(d, (e, γ)) ↦ e` form a cocone over the sequence with apex `E`. If the spaces `Dₙ` approximate a
union `S` of path components of `X` and `p` takes values in `S`, the homology of `E` is the colimit
of the homologies of the homotopy pullbacks under these projections. The main example is the free
loop space, with the regions of closed broken geodesics of positive energy cut-off over `S`
(`TauCeti.Manifold.nonempty_isColimit_mapCocone_replacementPullbackCocone_freeLoopRegion`).

## Main definitions

* `TauCeti.MooreOverMap.replacementPullbackSequence`: the sequence of homotopy pullbacks.
* `TauCeti.MooreOverMap.replacementPullbackCocone`: the cocone of the projections to `E`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.MooreOverMap

universe u

variable {D : ℕ → Type u} [∀ n, TopologicalSpace (D n)] {X E : Type u} [TopologicalSpace X]
  [TopologicalSpace E] {θ : ∀ n, C(D n, X)} (j : ∀ n, MooreOverMap (θ n) (θ (n + 1))) (p : C(E, X))

/-- **The sequence of homotopy pullbacks** of `p : E → X` along the maps `θ n : D n → X`, with the
maps induced by the maps `j n` over `X` up to Moore paths. It is exposed so that these maps
typecheck as maps between its objects. -/
@[expose] def replacementPullbackSequence : ℕ ⥤ TopCat.{u} :=
  Functor.ofSequence (X := fun n ↦ TopCat.of (MooreReplacementPullback p (θ n)))
    fun n ↦ TopCat.ofHom ((j n).replacementPullbackMap p)

@[simp]
theorem replacementPullbackSequence_obj (n : ℕ) :
    (replacementPullbackSequence j p).obj n = TopCat.of (MooreReplacementPullback p (θ n)) :=
  (rfl)

@[simp]
theorem replacementPullbackSequence_map_succ (n : ℕ) :
    (replacementPullbackSequence j p).map (homOfLE n.le_succ) =
      TopCat.ofHom ((j n).replacementPullbackMap p) :=
  Functor.ofSequence_map_homOfLE_succ _ n

/-- **The cocone of the projections** `(d, (e, γ)) ↦ e` from the homotopy pullbacks to `E`. It is
exposed so that its apex is `E` in the types of the maps to it. -/
@[expose] def replacementPullbackCocone : Cocone (replacementPullbackSequence j p) where
  pt := TopCat.of E
  ι := NatTrans.ofSequence
    (fun n ↦ TopCat.ofHom
      ((MooreReplacement.proj p).comp (ContinuousMap.pullbackSnd _ (MooreReplacement.endpoint p))))
    fun n ↦ by
      rw [replacementPullbackSequence_map_succ, Functor.const_obj_map]
      -- The objects of the sequence are the homotopy pullbacks by definition.
      exact (congrArg TopCat.ofHom
        ((j n).proj_comp_pullbackSnd_comp_replacementPullbackMap p)).trans
          (Category.comp_id _).symm

@[simp]
theorem replacementPullbackCocone_pt : (replacementPullbackCocone j p).pt = TopCat.of E :=
  (rfl)

@[simp]
theorem replacementPullbackCocone_ι_app (n : ℕ) :
    (replacementPullbackCocone j p).ι.app n = TopCat.ofHom
      ((MooreReplacement.proj p).comp
        (ContinuousMap.pullbackSnd _ (MooreReplacement.endpoint p))) :=
  (rfl)

end TauCeti.MooreOverMap
