/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Cartan.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Induction
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Restriction
public import TauCeti.RepresentationTheory.Induction.BalancedExtension
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.KZeroRestrictScalars
public import Mathlib.RepresentationTheory.Induced

/-!
# The Cartan map commutes with induction and restriction for group algebras

For a subgroup `S` of a finite group `G` and a commutative ring `k`, induction of finitely
generated projective `k[S]`-modules along the inclusion `k[S] →+* k[G]` is extension of
scalars (`TauCeti.projIndK0`, in
`TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/Induction.lean`), and it
commutes with the Cartan map: the key module identification is that extending a
`k[S]`-module `M` along the inclusion gives the induced representation of `M`, viewed as a
balanced extension (`TauCeti.indAsModuleEquivBalancedExtension`, in
`TauCeti/RepresentationTheory/Induction/BalancedExtension.lean`). Restriction of projective
modules (`TauCeti.resProjK0`, in
`TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/Restriction.lean`), defined
through the split Grothendieck group, likewise commutes with the Cartan map.

## Main results

* `TauCeti.cartanMap_comp_projIndK0`: the Cartan map commutes with `TauCeti.projIndK0`.
* `TauCeti.resK0_cartanMap`: the Cartan map commutes with restriction.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), Part III,
  §14.1, for the induction and restriction homomorphisms on Grothendieck groups and the
  compatibility of the Cartan homomorphism with them; the identification of the induced
  module with the balanced extension `k[G] ⊗_{k[S]} M` is
  `TauCeti.indAsModuleEquivBalancedExtension`.
-/

public section

open CategoryTheory TensorProduct
open scoped MonoidAlgebra

namespace TauCeti

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- The action of `k` on a balanced extension, used for the `k`-module structure on
-- `BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) M` below, is
-- `BalancedExtension.moduleBase`; it is only a local instance in its home file, so
-- activate it here too.
attribute [local instance low] BalancedExtension.moduleBase

section CartanInduction

variable (S : Subgroup G)

/-- The Cartan map of a group algebra commutes with restriction of projective modules:
restricting a projective `k[G]`-module and then applying the Cartan map of `k[S]` agrees
with applying the Cartan map of `k[G]` and then restricting finite modules. -/
theorem resK0_cartanMap (x : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    resK0 k S.subtype (cartanMap k[G] x) = cartanMap k[↥S] (resProjK0 k S x) := by
  obtain ⟨y, rfl⟩ := (ExactK0.fromSplitEquiv.{u}
    (E := finiteProjectiveModulesExactStructure k[G])
    (finiteProjectiveModulesExactStructure_splitting k[G])).surjective x
  simp only [resProjK0, resK0, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom,
    Function.comp_apply, AddEquiv.symm_apply_apply]
  rw [ExactK0.fromSplitEquiv_apply.{u, u, u + 1}
    (finiteProjectiveModulesExactStructure_splitting k[G])]
  rw [ExactK0.fromSplitEquiv_apply.{u, u, u + 1}
    (finiteProjectiveModulesExactStructure_splitting k[↥S])]
  -- The middle map of `resProjK0` is the `SplitK0.map` form of the transfer
  -- `RingHom.finiteProjectiveModulesK0Restrict`; fold it back to the named
  -- transfer so the pointwise Cartan computation applies.
  have hbridge : (SplitK0.map
      ((MonoidAlgebra.mapDomainRingHom k S.subtype).finiteProjectiveModulesRestrictScalars
        (MonoidAlgebra.mapDomainRingHom_moduleFinite_of_finite S.subtype)
        (MonoidAlgebra.mapDomainRingHom_moduleProjective_of_injective S.subtype
          S.subtype_injective)) :
      SplitK0.{u} (finiteProjectiveModules k[G]).FullSubcategory →+
        SplitK0.{u} (finiteProjectiveModules k[↥S]).FullSubcategory)
      = (MonoidAlgebra.mapDomainRingHom k S.subtype).finiteProjectiveModulesK0Restrict
        (MonoidAlgebra.mapDomainRingHom_moduleFinite_of_finite S.subtype)
        (MonoidAlgebra.mapDomainRingHom_moduleProjective_of_injective S.subtype
          S.subtype_injective) :=
    SplitK0.hom_ext fun M => by
      rw [SplitK0.map_of, RingHom.finiteProjectiveModulesK0Restrict_of]
  rw [hbridge]
  exact (RingHom.cartanMap_fromSplit_finiteProjectiveModulesK0Restrict
    (MonoidAlgebra.mapDomainRingHom k S.subtype) _ _ y).symm

/-- **The induced representation is the representation on the balanced extension.**
For a `k[S]`-module `M` with a compatible `k`-module structure, the representation of `G`
induced from the representation of `S` on `M` is equivalent to the representation of `G`
on the balanced extension of `M` along the inclusion `k[S] →+* k[G]`: the underlying
`k`-linear equivalence is `TauCeti.indAsModuleEquivBalancedExtension`, and the content is
that it intertwines the two `G`-actions. -/
private noncomputable def indEquivBalancedExtension (S : Subgroup G)
    {M : Type u} [AddCommGroup M] [Module k[↥S] M] [Module k M]
    [IsScalarTower k k[↥S] M] :
    ((Representation.ofModule' (k := k) (G := S) M).ind S.subtype).Equiv
      (Representation.ofModule' (k := k) (G := G)
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) M)) := by
  let eL : (Representation.ind S.subtype
      (Representation.ofModule' (k := k) (G := S) M)).asModule
      ≃ₗ[k] BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) M :=
    { toFun := (indAsModuleEquivBalancedExtension S (M := M)).toFun,
      map_add' := (indAsModuleEquivBalancedExtension S (M := M)).map_add,
      map_smul' := fun c x => by
        have hsc : c • x = (algebraMap k k[G] c) • x := by
          -- The change unfolds the `k`-action on the induced module into the
          -- action of its `asAlgebraHom`.
          change c • x = (Representation.ind S.subtype
              (Representation.ofModule' (k := k) (G := S) M)).asAlgebraHom
              (algebraMap k k[G] c) x
          rw [show algebraMap k k[G] c = MonoidAlgebra.single (1 : G) c from by simp,
            Representation.asAlgebraHom_single, map_one]
          rfl
        have hBE : ∀ y : BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) M,
            c • y = (algebraMap k k[G] c) • y := fun y => rfl
        change (indAsModuleEquivBalancedExtension S (M := M)) (c • x) =
          c • (indAsModuleEquivBalancedExtension S (M := M)) x
        rw [hsc, (indAsModuleEquivBalancedExtension S (M := M)).map_smul, ← hBE],
      invFun := (indAsModuleEquivBalancedExtension S (M := M)).invFun,
      left_inv := (indAsModuleEquivBalancedExtension S (M := M)).left_inv,
      right_inv := (indAsModuleEquivBalancedExtension S (M := M)).right_inv }
  have he : ∀ g : G, ∀ x : (Representation.ind S.subtype
        (Representation.ofModule' (k := k) (G := S) M)).asModule,
      eL ((Representation.ind S.subtype
          (Representation.ofModule' (k := k) (G := S) M)) g x) =
        (Representation.ofModule' (k := k) (G := G)
          (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) M)) g
          (eL x) := by
    intro g x
    have h1 : (Representation.ind S.subtype
        (Representation.ofModule' (k := k) (G := S) M)) g x =
        (MonoidAlgebra.single g (1 : k) : k[G]) • x := by
      -- The change unfolds the induced representation's action into the action
      -- of its `asAlgebraHom`.
      change (Representation.ind S.subtype
          (Representation.ofModule' (k := k) (G := S) M)) g x =
        (Representation.ind S.subtype
          (Representation.ofModule' (k := k) (G := S) M)).asAlgebraHom
          (MonoidAlgebra.single g (1 : k)) x
      rw [Representation.asAlgebraHom_single, one_smul]
    have h2 : (Representation.ofModule' (k := k) (G := G)
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) M)) g (eL x) =
        (MonoidAlgebra.single g (1 : k) : k[G]) •
          (indAsModuleEquivBalancedExtension S (M := M)) x :=
      Representation.ofModule'_apply _ _ _
    rw [h1, h2]
    exact (indAsModuleEquivBalancedExtension S (M := M)).map_smul _ _
  exact Representation.Equiv.mk eL (fun g => LinearMap.ext fun x => he g x)

/-- The Cartan map of a group algebra commutes with induction of projective modules:
inducing a projective `k[S]`-module and then applying the Cartan map of `k[G]` agrees with
applying the Cartan map of `k[S]` and then inducing finite modules. The module-level input
is `TauCeti.indAsModuleEquivBalancedExtension`. -/
theorem cartanMap_comp_projIndK0 :
    (cartanMap k[G]).comp (projIndK0 k S) = (indK0 k S).comp (cartanMap k[S]) := by
  apply ExactK0.hom_ext
  intro P
  let hModuleK : Module k P.obj := Module.compHom P.obj (algebraMap k k[↥S])
  have hsmK : ∀ (r : k) (x : P.obj), r • x = (algebraMap k k[↥S] r) • x := by
    intro r x
    with_unfolding_all rfl
  have hTower : IsScalarTower k k[↥S] P.obj :=
    IsScalarTower.of_algebraMap_smul (fun r x => (hsmK r x).symm)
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
  · rw [projIndK0, RingHom.finiteProjectiveModulesK0Extend_of, cartanMap_of]
    exact ExactK0.of_congr (ObjectProperty.isoMk _
      (eqToIso (RingHom.finiteProjectiveModulesExtendScalars_obj_obj
        (MonoidAlgebra.mapDomainRingHom k S.subtype) P) ≪≫ eG.symm.toModuleIso))
  · -- Second leg: the class is induction of the Cartan map, via the representation
    -- equivalence `indEquivBalancedExtension`.
    rw [cartanMap_of]
    have hconv : (ExactK0.of (⟨P.obj, (ModuleCat.isFG_iff P.obj).mpr
            (finiteProjectiveModules_iff.mp P.property).1⟩ :
            FGModuleCat.{u} k[↥S]) :
          ExactK0.{u} (finiteModulesExactStructure k[↥S])) =
        ExactK0.of (FGModuleCat.of k[↥S]
          (Representation.ofModule' (k := k) (G := S) P.obj).asModule) :=
      ExactK0.of_congr (ObjectProperty.isoMk _ eS.symm.toModuleIso)
    rw [hconv, ← indK0_of_asModule_of_equiv k S _ _ (indEquivBalancedExtension S)]

end CartanInduction

end TauCeti
