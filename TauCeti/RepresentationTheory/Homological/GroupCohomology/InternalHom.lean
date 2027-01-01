/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.CategoryTheory.Monoidal.Closed.Preadditive
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Cohomology of internal homs and precomposition

Let `X`, `Y` and `M` be representations of a group `G` over a commutative ring `k`. A morphism
`a : X ⟶ Y` induces by precomposition (`CategoryTheory.MonoidalClosed.pre`) a map
`Hⁿ(G, Homₖ(Y, M)) → Hⁿ(G, Homₖ(X, M))`. This file records what an endomorphism of `X` of the form
`𝟙 + a ≫ b`, the shape of a component of a chain map homotopic to the identity, induces.

## Main results

* `TauCeti.groupCohomology.map_pre_id_add_comp`: precomposition with `𝟙 + a ≫ b` induces the
  identity plus the composite of the maps induced by `b` and by `a`.
-/

public section

open CategoryTheory

namespace TauCeti.groupCohomology

open _root_.groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- In cohomology, precomposition with `𝟙 + a ≫ b` is the identity plus the composite of the maps
induced by precomposition with `b` and with `a`. -/
theorem map_pre_id_add_comp {X Y : Rep.{u} k G} (a : X ⟶ Y) (b : Y ⟶ X) (M : Rep.{u} k G) (n : ℕ) :
    map (MonoidHom.id G) ((MonoidalClosed.pre (𝟙 X + a ≫ b)).app M) n =
      𝟙 _ + map (MonoidHom.id G) ((MonoidalClosed.pre b).app M) n ≫
        map (A := (ihom Y).obj M) (MonoidHom.id G) ((MonoidalClosed.pre a).app M) n := by
  rw [MonoidalClosed.pre_app_add, MonoidalClosed.pre_id, NatTrans.id_app, MonoidalClosed.pre_map,
    NatTrans.comp_app, map_id_add, groupCohomology.map_id, map_id_comp]

end TauCeti.groupCohomology
