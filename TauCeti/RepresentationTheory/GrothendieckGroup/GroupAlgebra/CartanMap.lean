/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.ExtendScalars
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.BaseChange
public import TauCeti.RepresentationTheory.BaseChange.BalancedExtension
public import TauCeti.RepresentationTheory.OfModule

/-!
# The Cartan map of a group algebra commutes with extension of scalars

Let `k → K` be a homomorphism of commutative rings and `G` a finite monoid. Extension of
scalars along the induced ring homomorphism `k[G] →+* K[G]` sends finitely generated
projective `k[G]`-modules to finitely generated projective `K[G]`-modules
(`RingHom.finiteProjectiveModulesK0Extend`), and, for fields `k → K`,
`TauCeti.groupAlgebraBaseChangeK0` is extension of scalars on the Grothendieck groups of
finite modules. The Cartan maps of `k[G]` and `K[G]` intertwine the two extensions:

```text
K₀(proj k[G]) --extend--> K₀(proj K[G])
    |                          |
 cartan                     cartan
    v                          v
G₀(k[G])      --extend--> G₀(K[G])
```

The point is the module identification `TauCeti.balancedExtensionMonoidAlgebraEquiv`:
extending a `k[G]`-module `M` along `k[G] → K[G]` gives the scalar extension `K ⊗[k] M` of
the corresponding representation, with `G` acting on the second factor.

## Main results

* `TauCeti.balancedExtensionMonoidAlgebraEquiv`: extension of scalars of a `k[G]`-module
  along `k[G] →+* K[G]` is the scalar extension of its representation.
* `TauCeti.cartanMap_finiteProjectiveModulesK0Extend`: the commutation, pointwise.
* `TauCeti.groupAlgebraBaseChangeK0_comp_cartanMap`: the commutation as an equality of
  homomorphisms.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), Part III,
  §14.1, for extension of scalars of representations and its effect on Grothendieck groups.
-/

public section

open CategoryTheory TensorProduct
open scoped MonoidAlgebra

namespace TauCeti

universe u

variable {G : Type u} [Monoid G] [Finite G]

section CartanCommute

variable {k : Type u} (K : Type u) [Field k] [Field K] [Algebra k K]

/-- **The Cartan map of a group algebra commutes with extension of scalars**, as an equality
of homomorphisms: extension of scalars on `G₀` after the Cartan map of `k[G]` is the Cartan
map of `K[G]` after extension of scalars on `K₀`. -/
theorem groupAlgebraBaseChangeK0_comp_cartanMap :
    (groupAlgebraBaseChangeK0 K (G := G)).toAddMonoidHom.comp (cartanMap k[G]) =
      (cartanMap K[G]).comp
        ((MonoidAlgebra.mapRingHom G (algebraMap k K)).finiteProjectiveModulesK0Extend) := by
  apply ExactK0.hom_ext
  intro P
  -- The `change` unfolds the two `AddMonoidHom.comp` applications to their pointwise
  -- form on the generator `ExactK0.of P`; no single rewrite lemma names both sides.
  change groupAlgebraBaseChangeK0 K (cartanMap k[G] (ExactK0.of P)) =
    cartanMap K[G]
      ((MonoidAlgebra.mapRingHom G (algebraMap k K)).finiteProjectiveModulesK0Extend
        (ExactK0.of P))
  rw [RingHom.finiteProjectiveModulesK0Extend_of, cartanMap_of, cartanMap_of]
  let _ : Module k P.obj := Module.compHom _ (algebraMap k k[G])
  let _ : IsScalarTower k k[G] P.obj :=
    IsScalarTower.of_algebraMap_smul (fun r m => rfl)
  let _ : Module.Finite k[G] P.obj := (finiteProjectiveModules_iff.mp P.property).1
  let _ : Module.Finite k P.obj := Module.Finite.trans k[G] P.obj
  let _ : Module.Finite k[G]
      ((Representation.ofModule' (k := k) (G := G) P.obj).asModule) :=
    Module.Finite.equiv
      (Representation.ofModule'AsModuleEquiv (k := k) (G := G) P.obj).symm
  have hP : (ExactK0.of (⟨P.obj, (ModuleCat.isFG_iff P.obj).mpr
        (finiteProjectiveModules_iff.mp P.property).1⟩ : FGModuleCat.{u} k[G]) :
        ExactK0.{u} (finiteModulesExactStructure k[G])) =
      ExactK0.of (FGModuleCat.of k[G]
        ((Representation.ofModule' (k := k) (G := G) P.obj).asModule)) :=
    ExactK0.of_congr (ObjectProperty.isoMk _
      (Representation.ofModule'AsModuleEquiv (k := k) (G := G) P.obj).symm.toModuleIso)
  rw [hP, groupAlgebraBaseChangeK0_of_asModule]
  refine ExactK0.of_congr (ObjectProperty.isoMk _ ?_)
  rw [RingHom.finiteProjectiveModulesExtendScalars_obj_obj]
  exact (balancedExtensionMonoidAlgebraEquiv K).symm.toModuleIso

/-- **The Cartan map of a group algebra commutes with extension of scalars.** For a class
`x` of `K₀(proj k[G])`, applying the Cartan map of `K[G]` after extending scalars to `K`
agrees with extending scalars on `G₀` after applying the Cartan map of `k[G]`. -/
@[simp]
theorem cartanMap_finiteProjectiveModulesK0Extend
    (x : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    cartanMap K[G]
        ((MonoidAlgebra.mapRingHom G (algebraMap k K)).finiteProjectiveModulesK0Extend x) =
      groupAlgebraBaseChangeK0 K (cartanMap k[G] x) :=
  (DFunLike.congr_fun (groupAlgebraBaseChangeK0_comp_cartanMap K) x).symm

end CartanCommute

end TauCeti
