/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Cartan.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Induction
public import TauCeti.RepresentationTheory.Induction.BalancedExtension

/-!
# The Cartan map commutes with induction and restriction for group algebras

For a subgroup `S` of a finite group `G` and a commutative ring `k`, induction of finitely
generated projective `k[S]`-modules along the inclusion `k[S] →+* k[G]` is extension of
scalars (`TauCeti.projIndK0`, in
`TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/Induction.lean`), and it
commutes with the Cartan map: the key module identification is that extending a
`k[S]`-module `M` along the inclusion gives the induced representation of `M`, viewed as a
balanced extension (`MonoidHom.indAsModuleEquivBalancedExtension`, in
`TauCeti/RepresentationTheory/Induction/BalancedExtension.lean`). Restriction of projective
modules (`TauCeti.resProjK0`, in
`TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/Restriction.lean`), defined
through the split Grothendieck group, likewise commutes with the Cartan map.

## Main results

* `Subgroup.cartanMap_comp_projIndK0`: the Cartan map commutes with `TauCeti.projIndK0`.
* `Subgroup.resK0_cartanMap`: the Cartan map commutes with restriction.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), Part III,
  §14.1, for the induction and restriction homomorphisms on Grothendieck groups and the
  compatibility of the Cartan homomorphism with them; the identification of the induced
  module with the balanced extension `k[G] ⊗_{k[S]} M` is
  `MonoidHom.indAsModuleEquivBalancedExtension`.
-/

public section

open CategoryTheory TensorProduct
open scoped MonoidAlgebra

namespace TauCeti

universe u

-- The action of `k` on a balanced extension, used for the `k`-module structure on
-- `BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) M` below, is
-- `BalancedExtension.moduleBase`; it is only a local instance in its home file, so
-- activate it here too.
attribute [local instance low] BalancedExtension.moduleBase

section CartanRestriction

variable {k G : Type u} [Ring k] [Group G] [Finite G]

/-- The Cartan map of a group algebra commutes with restriction of projective modules:
restricting a projective `k[G]`-module and then applying the Cartan map of `k[S]` agrees
with applying the Cartan map of `k[G]` and then restricting finite modules. -/
theorem _root_.Subgroup.resK0_cartanMap (S : Subgroup G)
    (x : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    resK0 k S.subtype (cartanMap k[G] x) = cartanMap k[↥S] (resProjK0 k S x) := by
  have h : (resK0 k S.subtype).comp (cartanMap k[G]) =
      (cartanMap k[↥S]).comp (resProjK0 k S) := by
    apply ExactK0.hom_ext
    intro P
    simp only [AddMonoidHom.comp_apply, resProjK0_of, cartanMap_of, resK0_of]
    refine ExactK0.of_congr (ObjectProperty.isoMk _ ?_)
    exact (RingHom.finiteModulesRestrictScalarsCompιIso
        (MonoidAlgebra.mapDomainRingHom k S.subtype)
        (MonoidAlgebra.mapDomainRingHom_moduleFinite_of_finite S.subtype)).app _ ≪≫
      ((RingHom.finiteProjectiveModulesRestrictScalarsCompιIso
        (MonoidAlgebra.mapDomainRingHom k S.subtype)
        (MonoidAlgebra.mapDomainRingHom_moduleFinite_of_finiteIndex S)
        (MonoidHom.mapDomainRingHom_moduleProjective_of_injective S.subtype
          S.subtype_injective)).app P).symm
  exact DFunLike.congr_fun h x

end CartanRestriction

section CartanInduction

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (S : Subgroup G)

/-- The Cartan map of a group algebra commutes with induction of projective modules:
inducing a projective `k[S]`-module and then applying the Cartan map of `k[G]` agrees with
applying the Cartan map of `k[S]` and then inducing finite modules. The module-level input
is `MonoidHom.indAsModuleEquivBalancedExtension`. -/
theorem _root_.Subgroup.cartanMap_comp_projIndK0 :
    (cartanMap k[G]).comp (projIndK0 k S) = (indK0 k S).comp (cartanMap k[S]) := by
  apply ExactK0.hom_ext
  intro P
  let : Module k P.obj := Module.restrictScalars k k[↥S] P.obj
  have : IsScalarTower k k[↥S] P.obj := IsScalarTower.restrictScalars k k[↥S] P.obj
  have hPfin : Module.Finite k[↥S] P.obj := (finiteProjectiveModules_iff.mp P.property).1
  have hfinK : Module.Finite k P.obj := Module.Finite.trans k[↥S] P.obj
  have _hfinBEk : Module.Finite k
      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj) :=
    Module.Finite.trans k[G] _
  have eG : (Representation.ofModule' (k := k) (G := G)
      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj)).asModule
      ≃ₗ[k[G]] BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj :=
    Representation.ofModule'AsModuleEquiv (k := k) (G := G)
      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj)
  have eS : (Representation.ofModule' (k := k) (G := S) P.obj).asModule ≃ₗ[k[↥S]] P.obj :=
    Representation.ofModule'AsModuleEquiv (k := k) (G := S) P.obj
  have hfinAs : Module.Finite k[G] (Representation.ofModule' (k := k) (G := G)
      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj)).asModule :=
    Module.Finite.equiv eG.symm
  have hfinAsS : Module.Finite k[↥S]
      (Representation.ofModule' (k := k) (G := S) P.obj).asModule :=
    Module.Finite.equiv eS.symm
  simp only [AddMonoidHom.comp_apply]
  -- First leg: projective induction sends the class to the class of the balanced
  -- extension, identified with the `ofModule'` module on it via `eG`.
  trans ExactK0.of (FGModuleCat.of k[G]
    (Representation.ofModule' (k := k) (G := G)
      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj)).asModule)
  · rw [projIndK0_of, cartanMap_of]
    exact ExactK0.of_congr (ObjectProperty.isoMk _
      (eqToIso (RingHom.finiteProjectiveModulesExtendScalars_obj_obj
        (MonoidAlgebra.mapDomainRingHom k S.subtype) P) ≪≫ eG.symm.toModuleIso))
  · -- Second leg: the class is induction of the Cartan map, via the representation
    -- equivalence `MonoidHom.indEquivBalancedExtension`.
    rw [cartanMap_of]
    have hconv : (ExactK0.of (⟨P.obj, (ModuleCat.isFG_iff P.obj).mpr
            (finiteProjectiveModules_iff.mp P.property).1⟩ :
            FGModuleCat.{u} k[↥S]) :
          ExactK0.{u} (finiteModulesExactStructure k[↥S])) =
        ExactK0.of (FGModuleCat.of k[↥S]
          (Representation.ofModule' (k := k) (G := S) P.obj).asModule) :=
      ExactK0.of_congr (ObjectProperty.isoMk _ eS.symm.toModuleIso)
    rw [hconv, ← indK0_of_asModule_of_equiv k S _ _
      (MonoidHom.indEquivBalancedExtension S.subtype)]

end CartanInduction

end TauCeti
