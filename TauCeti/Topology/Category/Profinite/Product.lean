/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.Profinite.AsLimit
public import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Filtered.Connected

/-!
# Products with the finite quotients of a profinite set

`Profinite.isLimitMapAsLimitConeProd` presents the product of the image of a profinite
set with a fixed object as the limit of the corresponding products with its finite
quotients. The functor must preserve the finite-quotient limit. In particular this
applies to `Profinite.toTopCat`, with any topological space as the fixed factor.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace Profinite

universe u v

/-- After applying a functor preserving the finite-quotient limit of `P`, the projections
from `F.obj P ⨯ S` to the products with `S` of the images of the finite quotients form a
limit cone. Each transition acts by the identity on `S`. -/
noncomputable def isLimitMapAsLimitConeProd (P : Profinite.{u}) {C : Type v} [Category.{u} C]
    [HasBinaryProducts C] (F : Profinite.{u} ⥤ C) [PreservesLimit P.diagram F] (S : C) :
    IsLimit ((prod.functor.flip.obj S).mapCone (F.mapCone P.asLimitCone)) := by
  letI : IsConnected (DiscreteQuotient P) := IsCofiltered.isConnected _
  letI : PreservesLimitsOfShape (DiscreteQuotient P) (prod.functor.obj S) :=
    prod_preservesConnectedLimits S
  let swap : prod.functor.obj S ≅ prod.functor.flip.obj S :=
    NatIso.ofComponents (fun X => prod.braiding S X) (by
      intro X Y f
      apply prod.hom_ext <;> simp)
  letI := preservesLimit_of_natIso (P.diagram ⋙ F) swap
  exact isLimitOfPreserves _ (isLimitOfPreserves F P.asLimit)

/-- The lift to the product has the prescribed component at each finite quotient. -/
@[reassoc (attr := simp)]
lemma isLimitMapAsLimitConeProd_fac (P : Profinite.{u}) {C : Type v} [Category.{u} C]
    [HasBinaryProducts C] (F : Profinite.{u} ⥤ C) [PreservesLimit P.diagram F] (S : C)
    (c : Cone (P.diagram ⋙ F ⋙ prod.functor.flip.obj S)) (q : DiscreteQuotient P) :
    (P.isLimitMapAsLimitConeProd F S).lift c ≫
      prod.map (F.map (P.asLimitCone.π.app q)) (𝟙 S) = c.π.app q :=
  (P.isLimitMapAsLimitConeProd F S).fac c q

end Profinite
