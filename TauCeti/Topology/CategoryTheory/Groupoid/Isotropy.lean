/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homeomorph.Defs
public import TauCeti.CategoryTheory.Groupoid.Isotropy

/-!
# The topology of isotropy groups

When the total arrows of a category `C` carry a topology, the isotropy group
`TauCeti.Isotropy C x` carries the subspace topology, so that its underlying arrow map is an
embedding (`TauCeti.Isotropy.isEmbedding_arrow`). It is homeomorphic to the level over `x` of the
target map on the source fibre over `x` (`TauCeti.Isotropy.homeomorphLevel`), which is how a
constant-rank level atlas of that target map is carried over to the isotropy group.
-/

public section

open CategoryTheory Topology

namespace TauCeti

variable {C : Type*} [Category C] [TopologicalSpace (Quiver.Total C)]

/-- The isotropy group carries the subspace topology of the total arrows. -/
instance {x : C} : TopologicalSpace (Isotropy C x) :=
  .induced Isotropy.arrow ‹_›

namespace Isotropy

/-- The underlying arrow map embeds the isotropy group topologically into the total arrows. -/
theorem isEmbedding_arrow {x : C} :
    IsEmbedding (Isotropy.arrow : Isotropy C x → Quiver.Total C) :=
  ⟨⟨rfl⟩, fun _ _ ↦ Isotropy.ext⟩

/-- The isotropy group at `x` is homeomorphic to the level over `x` of the target map on the source
fibre over `x`. -/
@[expose] def homeomorphLevel (x : C) :
    Isotropy C x ≃ₜ {a : {a : Quiver.Total C // a.left = x} // a.val.right = x} where
  toFun g := ⟨g.toSourceFiber, g.right_eq⟩
  invFun a := ⟨a.val.val, a.val.property, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (isEmbedding_arrow.continuous.subtype_mk _).subtype_mk _
  continuous_invFun := isEmbedding_arrow.continuous_iff.2
    (continuous_subtypeVal.comp continuous_subtypeVal)

@[simp]
theorem coe_homeomorphLevel_apply {x : C} (g : Isotropy C x) :
    (homeomorphLevel x g : {a : Quiver.Total C // a.left = x}) = g.toSourceFiber :=
  (rfl)

@[simp]
theorem arrow_homeomorphLevel_symm_apply {x : C}
    (a : {a : {a : Quiver.Total C // a.left = x} // a.val.right = x}) :
    ((homeomorphLevel x).symm a).arrow = a.val.val :=
  (rfl)

end Isotropy

end TauCeti
