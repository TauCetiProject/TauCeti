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
balanced extension (`TauCeti.balancedExtensionEquivIndAsModule`, in
`TauCeti/RepresentationTheory/Induction/BalancedExtension.lean`). Restriction of projective
modules (`TauCeti.resProjK0`, in
`TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/Restriction.lean`), defined
through the split Grothendieck group, likewise commutes with the Cartan map.

## Main results

* `TauCeti.cartanMap_projIndK0`: the Cartan map commutes with `TauCeti.projIndK0`.
* `TauCeti.resK0_cartanMap`: the Cartan map commutes with restriction.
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
    (fun hT ↦ by simpa only [finiteProjectiveModulesExactStructure_eq_split,
      ExactStructure.split_conflation] using hT)).surjective x
  induction y using SplitK0.induction_on with
  | zero => simp
  | of P =>
    rw [ExactK0.fromSplitEquiv_apply, ExactK0.fromSplit_of, cartanMap_of, resK0_of]
    simp only [resProjK0, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom,
      Function.comp_apply]
    rw [ExactK0.fromSplitEquiv_symm_of (fun hT ↦ by
        simpa only [finiteProjectiveModulesExactStructure_eq_split,
          ExactStructure.split_conflation] using hT),
      RingHom.finiteProjectiveModulesK0Restrict_of, ExactK0.fromSplitEquiv_apply,
      ExactK0.fromSplit_of, cartanMap_of]
    · refine ExactK0.of_congr (ObjectProperty.isoMk _ ?_)
      exact (RingHom.finiteModulesRestrictScalarsCompιIso
          (MonoidAlgebra.mapDomainRingHom k S.subtype)
          (MonoidAlgebra.mapDomainRingHom_moduleFinite_of_finite S.subtype)).app
          ⟨P.obj, (ModuleCat.isFG_iff P.obj).mpr
            (finiteProjectiveModules_iff.mp P.property).1⟩ ≪≫
        ((RingHom.finiteProjectiveModulesRestrictScalarsCompιIso
          (MonoidAlgebra.mapDomainRingHom k S.subtype)
          (MonoidAlgebra.mapDomainRingHom_moduleFinite_of_finite S.subtype)
          (by
            let := (MonoidAlgebra.mapDomainRingHom k S.subtype).toModule
            exact Module.Projective.of_basis
              (MonoidAlgebra.basisCosets k S.subtype S.subtype_injective))).app P).symm
  | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | neg y h => simp only [map_neg, h]

/-- The Cartan map of a group algebra commutes with induction of projective modules:
inducing a projective `k[S]`-module and then applying the Cartan map of `k[G]` agrees with
applying the Cartan map of `k[S]` and then inducing finite modules. The module-level input
is `TauCeti.balancedExtensionEquivIndAsModule`. -/
theorem cartanMap_projIndK0 :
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
  have hfinBE : Module.Finite k[G]
      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj) := inferInstance
  have _hfinBEk : Module.Finite k
      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj) :=
    Module.Finite.trans k[G] _
  have eG : (Representation.ofModule' (k := k) (G := G)
      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj)).asModule
      ≃ₗ[k[G]] BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj :=
    { toFun := id,
      map_add' := fun _ _ => rfl,
      map_smul' := fun r x => Representation.asAlgebraHom_ofModule'_apply
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj) r x,
      invFun := id,
      left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }
  have eS : (Representation.ofModule' (k := k) (G := S) P.obj).asModule ≃ₗ[k[↥S]] P.obj :=
    { toFun := id,
      map_add' := fun _ _ => rfl,
      map_smul' := fun r x => Representation.asAlgebraHom_ofModule'_apply P.obj r x,
      invFun := id,
      left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }
  have hfinAs : Module.Finite k[G] (Representation.ofModule' (k := k) (G := G)
      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj)).asModule :=
    Module.Finite.equiv eG.symm
  have hfinAsS : Module.Finite k[↥S]
      (Representation.ofModule' (k := k) (G := S) P.obj).asModule :=
    Module.Finite.equiv eS.symm
  let eL : (Representation.ind S.subtype
      (Representation.ofModule' (k := k) (G := S) P.obj)).asModule
      ≃ₗ[k] BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj :=
    { toFun := (balancedExtensionEquivIndAsModule S (M := P.obj)).toFun,
      map_add' := (balancedExtensionEquivIndAsModule S (M := P.obj)).map_add,
      map_smul' := fun c x => by
        have hsc : c • x = (algebraMap k k[G] c) • x := by
          change c • x = (Representation.ind S.subtype
              (Representation.ofModule' (k := k) (G := S) P.obj)).asAlgebraHom
              (algebraMap k k[G] c) x
          rw [show algebraMap k k[G] c = MonoidAlgebra.single (1 : G) c from by simp,
            Representation.asAlgebraHom_single, map_one]
          rfl
        have hBE : ∀ y : BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj,
            c • y = (algebraMap k k[G] c) • y := fun y => rfl
        change (balancedExtensionEquivIndAsModule S (M := P.obj)) (c • x) =
          c • (balancedExtensionEquivIndAsModule S (M := P.obj)) x
        rw [hsc, (balancedExtensionEquivIndAsModule S (M := P.obj)).map_smul, ← hBE],
      invFun := (balancedExtensionEquivIndAsModule S (M := P.obj)).invFun,
      left_inv := (balancedExtensionEquivIndAsModule S (M := P.obj)).left_inv,
      right_inv := (balancedExtensionEquivIndAsModule S (M := P.obj)).right_inv }
  have he : ∀ g : G, ∀ x : (Representation.ind S.subtype
        (Representation.ofModule' (k := k) (G := S) P.obj)).asModule,
      eL ((Representation.ind S.subtype
          (Representation.ofModule' (k := k) (G := S) P.obj)) g x) =
        (Representation.ofModule' (k := k) (G := G)
          (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj)) g
          (eL x) := by
    intro g x
    have h1 : (Representation.ind S.subtype
        (Representation.ofModule' (k := k) (G := S) P.obj)) g x =
        (MonoidAlgebra.single g (1 : k) : k[G]) • x := by
      change (Representation.ind S.subtype
          (Representation.ofModule' (k := k) (G := S) P.obj)) g x =
        (Representation.ind S.subtype
          (Representation.ofModule' (k := k) (G := S) P.obj)).asAlgebraHom
          (MonoidAlgebra.single g (1 : k)) x
      rw [Representation.asAlgebraHom_single, one_smul]
    have h2 : (Representation.ofModule' (k := k) (G := G)
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj)) g (eL x) =
        (MonoidAlgebra.single g (1 : k) : k[G]) •
          (balancedExtensionEquivIndAsModule S (M := P.obj)) x :=
      Representation.ofModule'_apply _ _ _
    rw [h1, h2]
    exact (balancedExtensionEquivIndAsModule S (M := P.obj)).map_smul _ _
  have e : (Representation.ofModule' (k := k) (G := S) P.obj).ind S.subtype |>.Equiv
      (Representation.ofModule' (k := k) (G := G)
        (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj)) :=
    Representation.Equiv.mk eL (fun g => LinearMap.ext fun x => he g x)
  simp only [AddMonoidHom.comp_apply]
  trans ExactK0.of (FGModuleCat.of k[G]
    (Representation.ofModule' (k := k) (G := G)
      (BalancedExtension (MonoidAlgebra.mapDomainRingHom k S.subtype) P.obj)).asModule)
  · rw [projIndK0, RingHom.finiteProjectiveModulesK0Extend_of, cartanMap_of]
    exact ExactK0.of_congr (ObjectProperty.isoMk _
      (eqToIso (RingHom.finiteProjectiveModulesExtendScalars_obj_obj
        (MonoidAlgebra.mapDomainRingHom k S.subtype) P) ≪≫ eG.symm.toModuleIso))
  · rw [cartanMap_of]
    have hconv : (ExactK0.of (⟨P.obj, (ModuleCat.isFG_iff P.obj).mpr
            (finiteProjectiveModules_iff.mp P.property).1⟩ :
            FGModuleCat.{u} k[↥S]) :
          ExactK0.{u} (finiteModulesExactStructure k[↥S])) =
        ExactK0.of (FGModuleCat.of k[↥S]
          (Representation.ofModule' (k := k) (G := S) P.obj).asModule) :=
      ExactK0.of_congr (ObjectProperty.isoMk _ eS.symm.toModuleIso)
    rw [hconv, ← indK0_of_asModule_of_equiv k S _ _ e]

end CartanInduction

end TauCeti
