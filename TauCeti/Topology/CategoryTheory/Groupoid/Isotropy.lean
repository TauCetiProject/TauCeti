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
`TauCeti.Isotropy C x` carries the subspace topology, so that its underlying arrow map and its
inclusion into the source fibre over `x` are embeddings (`TauCeti.Isotropy.isEmbedding_arrow`,
`TauCeti.Isotropy.isEmbedding_toSourceFiber`). It is homeomorphic to the level over `x` of the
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

/-- The inclusion of the isotropy group at `x` into the source fibre over `x` is a topological
embedding. -/
theorem isEmbedding_toSourceFiber {x : C} :
    IsEmbedding (toSourceFiber : Isotropy C x → {a : Quiver.Total C // a.left = x}) :=
  IsEmbedding.subtypeVal.of_comp_iff.1 (by rw [val_comp_toSourceFiber]; exact isEmbedding_arrow)

/-- The isotropy group at `x` is homeomorphic to the level over `x` of the target map on the source
fibre over `x`. -/
def homeomorphLevel (x : C) :
    Isotropy C x ≃ₜ {a : {a : Quiver.Total C // a.left = x} // a.val.right = x} where
  toFun g := ⟨g.toSourceFiber, (congrArg Quiver.Total.right g.coe_toSourceFiber).trans g.right_eq⟩
  invFun a := ⟨a.val.val, a.val.property, a.property⟩
  left_inv g := Isotropy.ext g.coe_toSourceFiber
  right_inv _ := Subtype.ext (Subtype.ext (coe_toSourceFiber _))
  continuous_toFun := isEmbedding_toSourceFiber.continuous.subtype_mk _
  continuous_invFun := isEmbedding_arrow.continuous_iff.2
    (continuous_subtypeVal.comp continuous_subtypeVal)

@[simp]
theorem coe_homeomorphLevel_apply {x : C} (g : Isotropy C x) :
    (homeomorphLevel x g : {a : Quiver.Total C // a.left = x}) = g.toSourceFiber :=
  (rfl)

/-- Following the homeomorphism onto the level by the inclusion of the level into the source fibre
is the inclusion `TauCeti.Isotropy.toSourceFiber`. -/
theorem val_comp_homeomorphLevel (x : C) :
    Subtype.val ∘ homeomorphLevel x = (toSourceFiber : Isotropy C x → _) :=
  funext coe_homeomorphLevel_apply

@[simp]
theorem arrow_homeomorphLevel_symm_apply {x : C}
    (a : {a : {a : Quiver.Total C // a.left = x} // a.val.right = x}) :
    ((homeomorphLevel x).symm a).arrow = a.val.val :=
  (rfl)

end Isotropy

end TauCeti
