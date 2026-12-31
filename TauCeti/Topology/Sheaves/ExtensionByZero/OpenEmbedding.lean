/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.ExtensionByZero
public import TauCeti.Topology.Sheaves.OpensRange

/-!
# Extension by zero along an open embedding

For an open subset `U` of a space, `TopologicalSpace.Opens.extendByZero` extends sheaves on `U` by
zero. This file extends sheaves by zero along an arbitrary open embedding `k : Y ⟶ Z`: transport a
sheaf on `Y` along the homeomorphism of `Y` onto the open range of `k`, then extend by zero from
that open subset. The resulting functor `k_!` is left adjoint to restriction along `k`, and `k_! F`
restricts to `F` on `Y`. If the coefficient category has colimits and a zero object, the stalks of
`k_! F` off the range of `k` are zero.

## Main definitions

* `Topology.IsOpenEmbedding.extendByZero`: extension by zero of sheaves along `k`, which is
  transport to the open range followed by extension by zero from it
  (`Topology.IsOpenEmbedding.extendByZeroIso`).
* `Topology.IsOpenEmbedding.extendByZeroAdjunction`: extension by zero along `k` is left adjoint to
  restriction along `k`.
* `Topology.IsOpenEmbedding.extendByZeroCompSheafPullbackIso`: the restriction of `k_! F` to `Y`
  is `F`, naturally in `F`, by the inverse of the unit of the adjunction.

## Main results

* `Topology.IsOpenEmbedding.isIso_extendByZeroAdjunction_unit`: the unit of the adjunction is an
  isomorphism.
* `Topology.IsOpenEmbedding.isZero_stalk_extendByZero_obj`: for coefficients with colimits and a
  zero object, the stalks of `k_! F` off the range of `k` are zero.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977,
  Exercise II.1.19.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Topology

universe u

namespace Topology.IsOpenEmbedding

variable {Y Z : TopCat.{u}} {k : Y ⟶ Z} (hk : IsOpenEmbedding k)

section Functor

variable (A : Type*) [Category* A]
  [((Opens.grothendieckTopology Z).overPullback A hk.opensRange).IsRightAdjoint]

/-- Extension by zero of sheaves along an open embedding `k : Y ⟶ Z`: transport to the
range of `k`, followed by extension by zero from this open subset of `Z`. -/
def extendByZero : Y.Sheaf A ⥤ Z.Sheaf A :=
  TopCat.Sheaf.pushforward _ hk.toOpensRange ⋙ hk.opensRange.extendByZero _

/-- Extension by zero along `k` is transport to the open range of `k` followed by extension by zero
from that open subset. -/
def extendByZeroIso :
    hk.extendByZero A ≅ TopCat.Sheaf.pushforward _ hk.toOpensRange ⋙ hk.opensRange.extendByZero _ :=
  Iso.refl _

end Functor

section Adjunction

variable (A : Type*) [Category.{u} A]
  [((Opens.grothendieckTopology Z).overPullback A hk.opensRange).IsRightAdjoint]

/-- Extension by zero along an open embedding `k` is left adjoint to restriction along `k`. -/
def extendByZeroAdjunction : hk.extendByZero A ⊣ hk.sheafPullback A :=
  ((hk.isHomeomorph_toOpensRange.sheafPushforwardAdjunction A).comp
    (hk.opensRange.extendByZeroAdjunction A)).ofNatIsoRight (hk.sheafRestrictCompSheafPullbackIso A)

/-- The unit `F ⟶ (k_! F)|_Y` of the adjunction between extension by zero and restriction along `k`
is an isomorphism: extension by zero is fully faithful. -/
instance isIso_extendByZeroAdjunction_unit : IsIso (hk.extendByZeroAdjunction A).unit :=
  -- extension by zero along `k` is a composite of two left adjoints with invertible units
  have h : (hk.extendByZero A).FullyFaithful :=
    (hk.isHomeomorph_toOpensRange.sheafPushforwardAdjunction A).fullyFaithfulLOfIsIsoUnit.comp
      (hk.opensRange.extendByZeroAdjunction A).fullyFaithfulLOfIsIsoUnit
  have := h.full
  have := h.faithful
  inferInstance

/-- The restriction to `Y` of the extension by zero of a sheaf along `k : Y ⟶ Z` is the sheaf
itself, by the inverse of the unit of `Topology.IsOpenEmbedding.extendByZeroAdjunction`. -/
def extendByZeroCompSheafPullbackIso : hk.extendByZero A ⋙ hk.sheafPullback A ≅ 𝟭 _ :=
  (asIso (hk.extendByZeroAdjunction A).unit).symm

/-- The inverse of `Topology.IsOpenEmbedding.extendByZeroCompSheafPullbackIso` is the unit of
`Topology.IsOpenEmbedding.extendByZeroAdjunction`. -/
@[simp]
theorem extendByZeroCompSheafPullbackIso_inv_app (F : Y.Sheaf A) :
    (hk.extendByZeroCompSheafPullbackIso A).inv.app F =
      (hk.extendByZeroAdjunction A).unit.app F := by
  simp [extendByZeroCompSheafPullbackIso]

variable {A} in
/-- For coefficients with colimits and a zero object, the stalks of an extension by zero along `k`
off the range of `k` are zero. -/
theorem isZero_stalk_extendByZero_obj [HasColimits A] [HasZeroObject A] (F : Y.Sheaf A) {z : Z}
    (hz : z ∉ Set.range k) : IsZero (((hk.extendByZero A).obj F).presheaf.stalk z) :=
  hk.opensRange.isZero_stalk_extendByZero_obj _ hz

end Adjunction

end Topology.IsOpenEmbedding
