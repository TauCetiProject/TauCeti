/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Equivariant.Pullback

import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.ClosedExtension
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Equivariant.Average

/-!
# Extending equivariant bundle maps from a closed invariant subspace

Let a compact group `G` act on a paracompact normal space `X`, for instance a compact Hausdorff
space, and let `i : Y → X` be an equivariant closed embedding, for instance the inclusion of a
closed invariant subspace. Every equivariant bundle map between the restrictions to `Y` of two real
or complex `G`-vector bundles over `X` is the restriction of an equivariant bundle map over `X`:
the restriction functor is full
(`TauCeti.EquivariantFiniteRankAtlas.full_pullbackFunctor_of_isClosedEmbedding`).

Without the actions this is `TauCeti.FiniteRankAtlas.full_pullbackFunctor_of_isClosedEmbedding`. The
Haar average (`TauCeti.EquivariantFiniteRankAtlas.averageHom`) of an extension that need not be
equivariant is equivariant, and it still extends the given map, which is already equivariant.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1, for the extension of
  equivariant sections and homomorphisms from a closed `G`-subspace.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.6.
-/

public section

open Bundle CategoryTheory Topology

namespace TauCeti.EquivariantFiniteRankAtlas

universe u v w z

variable {𝕜 : Type v} [RCLike 𝕜] {G : Type w} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {X : Type u} [TopologicalSpace X] [NormalSpace X] [ParacompactSpace X] [MulAction G X]
  {Y : Type z} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- **Equivariant bundle maps extend from closed invariant subspaces.** For a compact group `G`,
pullback of real or complex `G`-vector bundles along an equivariant closed embedding `i : Y → X`
into a paracompact normal space is full: every equivariant bundle map `i* A ⟶ i* D` is the pullback
of an equivariant bundle map `A ⟶ D`. -/
theorem full_pullbackFunctor_of_isClosedEmbedding {i : C(Y, X)} (hi : IsClosedEmbedding i)
    (hG : ∀ (g : G) (y : Y), i (g • y) = g • i y) : (pullbackFunctor 𝕜 G i hG).Full where
  map_surjective {A D} (f : A.pullback i hG ⟶ D.pullback i hG) := by
    have := FiniteRankAtlas.full_pullbackFunctor_of_isClosedEmbedding (𝕜 := 𝕜) hi
    obtain ⟨φ, hφ⟩ := (FiniteRankAtlas.pullbackFunctor 𝕜 i).map_surjective
      (X := A.toFiniteRankAtlas) (Y := D.toFiniteRankAtlas) f.hom
    have hφi (y : Y) : f.hom.fiberMap y = φ.fiberMap (i y) :=
      (congrArg (fun k ↦ FiniteRankAtlas.Hom.fiberMap k y) hφ).symm.trans
        (FiniteRankAtlas.fiberMap_pullbackMap i φ y)
    refine ⟨averageHom φ, hom_ext <| FiniteRankAtlas.hom_ext fun y ↦ ?_⟩
    rw [pullbackFunctor_map_hom]
    refine (FiniteRankAtlas.fiberMap_pullbackMap i _ y).trans <|
      (fiberMap_averageHom_of_forall fun g v ↦ ?_).trans (hφi y).symm
    -- Over `i y`, `φ` is `f`, which commutes with the pulled-back actions. These are the actions on
    -- `A` and `D`, followed by the identification of the fibres over `g • i y` and `i (g • y)`.
    have h := f.comm g y v
    rw [hφi, hφi] at h
    exact (fiberCast (R := 𝕜) (E := D.Fiber) (hG g y).symm).injective <|
      (apply_fiberCast (R := 𝕜) (E := A.Fiber) (E' := D.Fiber) (fun x ↦ φ.fiberMap x)
        (hG g y).symm _).symm.trans <|
      (congrArg (φ.fiberMap (i (g • y))) (act_pullback hG g y v)).symm.trans <|
        h.trans (act_pullback hG g y _)

end TauCeti.EquivariantFiniteRankAtlas
