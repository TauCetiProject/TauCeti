/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.CoordinateHom
public import TauCeti.Topology.VectorBundle.FiniteRank.Bundle.Atlas.Basic

import TauCeti.Topology.VectorBundle.FiniteRank.Bundle.Basic

/-!
# Isomorphism criterion for variable-rank vector bundles

A morphism in `TauCeti.FiniteRankBundle.{w} 𝕜 X` is a categorical isomorphism if and only if it is
bijective on every fibre (`FiniteRankBundle.isIso_iff_bijective`), deduced via `toAtlasFunctor` from
`FiniteRankAtlas.isIso_iff_bijective` with no completeness assumption on `𝕜`.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, §1.1.
* D. Husemoller, *Fibre Bundles*, Chapter 3.
-/

public section

open Bundle CategoryTheory

namespace TauCeti.FiniteRankBundle

universe w u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]
  {E F : FiniteRankBundle.{w} 𝕜 X}

/-- A morphism of variable-rank vector bundles is an isomorphism if and only if it is bijective on
every fibre. -/
theorem isIso_iff_bijective (f : E ⟶ F) :
    IsIso f ↔ ∀ x : X, Function.Bijective (f.fiberMap x) := by
  rw [← isIso_iff_of_reflects_iso f (toAtlasFunctor.{w} 𝕜 X), FiniteRankAtlas.isIso_iff_bijective]
  refine forall_congr' fun x ↦ ?_
  -- `E.toAtlas.Fiber x` and `F.toAtlas.Fiber x` agree with `Fin (E.rank x) → 𝕜` and
  -- `Fin (F.rank x) → 𝕜` by the `rfl` lemma `FiniteRankAtlas.rank_ofBundles`.
  have hcomp :
      ⇑(((toAtlasFunctor.{w} 𝕜 X).map f).fiberMap x) =
        ⇑(F.fiberContinuousLinearEquiv x) ∘
          ⇑(f.fiberMap x) ∘
          ⇑(E.fiberContinuousLinearEquiv x).symm :=
    funext fun v ↦ fiberMap_toAtlasMap_apply E f x v
  rw [hcomp]
  have hL : Function.Bijective (F.fiberContinuousLinearEquiv x) :=
    ContinuousLinearEquiv.bijective _
  have hR : Function.Bijective (E.fiberContinuousLinearEquiv x).symm :=
    ContinuousLinearEquiv.bijective _
  exact (hL.of_comp_iff' _).trans (hR.of_comp_iff _)

end TauCeti.FiniteRankBundle
