/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousOn

/-!
# Continuity on a product with a full factor

A function on `X × T` is continuous on `A ×ˢ univ` exactly when its restriction to the product of
the subspace `A` with `T` is continuous (`TauCeti.continuousOn_prod_univ_iff`). For example, a
homotopy is continuous over a subset `A` of its source exactly when it is a homotopy on the
subspace `A`.

## Main results

* `TauCeti.continuousOn_prod_univ_iff`: continuity on `A ×ˢ univ` is continuity on the product of
  the subspace `A` with the second factor.
-/

public section

open Set Topology

namespace TauCeti

/-- A function on `X × T` is continuous on `A ×ˢ univ` exactly when it is continuous as a function
on the product of the subspace `A` with `T`. -/
theorem continuousOn_prod_univ_iff {X T Z : Type*} [TopologicalSpace X] [TopologicalSpace T]
    [TopologicalSpace Z] {A : Set X} {f : X × T → Z} :
    ContinuousOn f (A ×ˢ univ) ↔ Continuous fun q : A × T ↦ f (q.1, q.2) := by
  have hι : IsInducing (Prod.map ((↑) : A → X) (id : T → T)) := IsInducing.subtypeVal.prodMap .id
  have himg : Prod.map ((↑) : A → X) (id : T → T) '' univ = A ×ˢ univ := by
    rw [← univ_prod_univ, prodMap_image_prod, image_univ, Subtype.range_coe, image_id]
  rw [← himg, hι.continuousOn_image_iff, continuousOn_univ]
  rfl

end TauCeti
