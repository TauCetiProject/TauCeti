/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.DerivedHom
public import TauCeti.Algebra.Homology.DerivedCategory.FiniteInjectiveDimension
public import TauCeti.Algebra.Homology.DerivedCategory.Homology.In
public import TauCeti.Algebra.Homology.DerivedCategory.HomFromProjective.Basic
public import TauCeti.Algebra.Homology.ModuleCat.KInjective
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.Injective

import Mathlib.Algebra.Category.ModuleCat.Injective
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Homology.DerivedCategory.Homology.SingleShift
import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.Generator

/-!
# Dualizing complexes over a commutative ring

Let `A` be a commutative ring and `ω` an object of the derived category `D(A)` of `A`-modules.
The *homothety map* `TauCeti.derivedHomothety A ω : A ⟶ RHom_A(ω, ω)` is the map from `A` placed
in degree `0` to the derived Hom complex `TauCeti.derivedHom` of `ω` into itself that sends `1` to
the class of the identity of `ω`: under the identification of `H⁰ RHom_A(ω, ω)` with
`ω ⟶ ω` it sends `a` to `a • 𝟙 ω`.

Following Stacks, Definition 47.15.1 (0A7B), `ω` is a *dualizing complex* for `A`
(`TauCeti.DualizingComplex A ω`) if

1. `ω` has finite injective dimension: it is represented by a bounded complex of injective
   modules (`DerivedCategory.HasFiniteInjectiveDimension`);
2. every cohomology module `Hⁿ(ω)` is a finite `A`-module, that is, `ω` lies in
   `DerivedCategory.homologyIn (ModuleCat.isFG A)` (`TauCeti.DualizingComplex.homologyIn_isFG`);
3. the homothety map `A ⟶ RHom_A(ω, ω)` is a quasi-isomorphism, that is, an isomorphism in `D(A)`.

Stacks states the definition for a Noetherian ring `A`, where the theory of dualizing complexes
takes place; the three conditions make sense for every commutative ring and the definition here
does not ask for `A` to be Noetherian.

Condition 3 has a concrete form (`TauCeti.isIso_derivedHomothety_iff`): it holds exactly when
`ω ⟶ ω⟦n⟧` vanishes for every `n ≠ 0` and `a ↦ a • 𝟙 ω` is a bijection from `A` onto
`ω ⟶ ω`. With it, being a dualizing complex is invariant under isomorphism
(`TauCeti.DualizingComplex.of_iso`) and under shifts (`TauCeti.dualizingComplex_shift_iff`), as
recorded by `ObjectProperty.IsClosedUnderIsomorphisms` and `ObjectProperty.IsStableUnderShift`
instances. The ring `A` placed in degree `0` is a dualizing complex for itself exactly when it has
finite injective dimension (`TauCeti.dualizingComplex_singleFunctor_obj_self_iff`), so a ring which
is injective as a module over itself is a dualizing complex for itself
(`TauCeti.dualizingComplex_singleFunctor_obj_self`). In particular a field `k` placed in degree
`0` is a dualizing complex for `k`.

## References

* [Stacks Project, Definition 47.15.1 (0A7B)](https://stacks.math.columbia.edu/tag/0A7B).
* [Stacks Project, Definition 15.69.1 (0A5Q)](https://stacks.math.columbia.edu/tag/0A5Q), for
  finite injective dimension.
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory Opposite

namespace TauCeti

universe v u

variable (A : Type u) [CommRing A] [HasDerivedCategory.{v} (ModuleCat.{u} A)]

/-- The homothety map `A ⟶ RHom_A(ω, ω)` in the derived category of `A`-modules, from `A` placed
in degree `0` to the derived Hom complex of `ω` into itself. It sends `1` to the cohomology class
in degree `0` corresponding to the identity of `ω`
(`TauCeti.derivedHomHomologyLinearEquiv_derivedHomothety`). -/
def derivedHomothety (ω : DerivedCategory (ModuleCat.{u} A)) :
    (singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶
      ((derivedHom A (ModuleCat.{u} A)).obj (op ω)).obj ω :=
  (homFromProjectiveSingleAddEquiv (ModuleCat.of A A) _ 0).symm
    (ModuleCat.ofHom (LinearMap.toSpanSingleton A _
      ((derivedHomHomologyLinearEquiv A ω ω 0).symm
        ((shiftFunctorZero (DerivedCategory (ModuleCat.{u} A)) ℤ).inv.app ω))))

variable {A}

/-- On cohomology in degree `0`, the homothety map sends `a` to the class of `a • 𝟙 ω`, viewed as
a morphism `ω ⟶ ω⟦0⟧`. -/
theorem derivedHomHomologyLinearEquiv_derivedHomothety (ω : DerivedCategory (ModuleCat.{u} A))
    (a : A) :
    derivedHomHomologyLinearEquiv A ω ω 0
        (((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).inv.app (ModuleCat.of A A) ≫
          (homologyFunctor (ModuleCat.{u} A) 0).map (derivedHomothety A ω)).hom a) =
      a • (shiftFunctorZero (DerivedCategory (ModuleCat.{u} A)) ℤ).inv.app ω := by
  rw [← homFromProjectiveSingleAddEquiv_apply, derivedHomothety, AddEquiv.apply_symm_apply,
    ModuleCat.hom_ofHom]
  simp

/-- In degree `0`, the homothety map is a bijection on cohomology exactly when `a ↦ a • 𝟙 ω` is a
bijection from `A` onto `ω ⟶ ω`. -/
private theorem isIso_homologyFunctor_zero_map_derivedHomothety_iff
    (ω : DerivedCategory (ModuleCat.{u} A)) :
    IsIso ((homologyFunctor (ModuleCat.{u} A) 0).map (derivedHomothety A ω)) ↔
      Function.Bijective fun a : A ↦ a • 𝟙 ω := by
  let e₁ := ((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).app
    (ModuleCat.of A A)).symm.toLinearEquiv
  let e₂ := derivedHomHomologyLinearEquiv A ω ω 0 ≪≫ₗ
    Linear.homCongr A (Iso.refl ω) ((shiftFunctorZero (DerivedCategory (ModuleCat.{u} A)) ℤ).app ω)
  have h : (fun a : A ↦ a • 𝟙 ω) =
      e₂ ∘ ((homologyFunctor (ModuleCat.{u} A) 0).map (derivedHomothety A ω)).hom ∘ e₁ := by
    funext a
    have := derivedHomHomologyLinearEquiv_derivedHomothety ω a
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    simp only [e₁, e₂, Function.comp_apply, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply]
    simp [this, Linear.homCongr_apply]
  rw [ConcreteCategory.isIso_iff_bijective, h, EquivLike.comp_bijective, EquivLike.bijective_comp]

/-- The homothety map `A ⟶ RHom_A(ω, ω)` is an isomorphism in `D(A)` exactly when `ω` has no nonzero
morphisms to its nonzero shifts and `a ↦ a • 𝟙 ω` is a bijection from `A` onto `ω ⟶ ω`. -/
theorem isIso_derivedHomothety_iff (ω : DerivedCategory (ModuleCat.{u} A)) :
    IsIso (derivedHomothety A ω) ↔
      (∀ n : ℤ, n ≠ 0 → Subsingleton (ω ⟶ ω⟦n⟧)) ∧ Function.Bijective fun a : A ↦ a • 𝟙 ω := by
  have hz (n : ℤ) : IsZero ((homologyFunctor (ModuleCat.{u} A) n).obj
      (((derivedHom A (ModuleCat.{u} A)).obj (op ω)).obj ω)) ↔ Subsingleton (ω ⟶ ω⟦n⟧) := by
    rw [← (derivedHomHomologyLinearEquiv A ω ω n).toEquiv.subsingleton_congr,
      ← ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun h ↦ ⟨fun n hn ↦ (hz n).1
    ((isZero_homologyFunctor_obj_singleFunctor_obj (ModuleCat.of A A) hn).of_iso
      (asIso ((homologyFunctor (ModuleCat.{u} A) n).map (derivedHomothety A ω))).symm),
    (isIso_homologyFunctor_zero_map_derivedHomothety_iff ω).1 inferInstance⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have := (isIso_homologyFunctor_zero_map_derivedHomothety_iff ω).2 h₂
  exact isIso_from_singleFunctor_obj_of_isZero_homology_of_isIso_homologyFunctor_map _
    fun n hn ↦ (hz n).2 (h₁ n hn)

variable (A) in
/-- An object `ω` of the derived category of `A`-modules is a *dualizing complex* for `A` if it
has finite injective dimension, all its cohomology modules are finite `A`-modules, and the
homothety map `A ⟶ RHom_A(ω, ω)` is an isomorphism in `D(A)`, that is, a quasi-isomorphism.
This is Stacks, Definition 47.15.1 (0A7B), where `A` is Noetherian; no Noetherian hypothesis is
imposed here. -/
structure DualizingComplex (ω : DerivedCategory (ModuleCat.{u} A)) : Prop where
  /-- A dualizing complex is represented by a bounded complex of injective modules. -/
  hasFiniteInjectiveDimension : ω.HasFiniteInjectiveDimension
  /-- The cohomology modules of a dualizing complex are finite. -/
  cohomology_finite (n : ℤ) : Module.Finite A ((homologyFunctor (ModuleCat.{u} A) n).obj ω)
  /-- The homothety map `A ⟶ RHom_A(ω, ω)` of a dualizing complex is an isomorphism. -/
  isIso_derivedHomothety : IsIso (derivedHomothety A ω)

/-- The defining conditions of a dualizing complex, with the homothety condition in the concrete
form of `TauCeti.isIso_derivedHomothety_iff`. -/
theorem dualizingComplex_iff (ω : DerivedCategory (ModuleCat.{u} A)) :
    DualizingComplex A ω ↔ ω.HasFiniteInjectiveDimension ∧
      (∀ n : ℤ, Module.Finite A ((homologyFunctor (ModuleCat.{u} A) n).obj ω)) ∧
      (∀ n : ℤ, n ≠ 0 → Subsingleton (ω ⟶ ω⟦n⟧)) ∧ Function.Bijective fun a : A ↦ a • 𝟙 ω := by
  rw [← isIso_derivedHomothety_iff]
  exact ⟨fun h ↦ ⟨h.hasFiniteInjectiveDimension, h.cohomology_finite, h.isIso_derivedHomothety⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

namespace DualizingComplex

variable {ω : DerivedCategory (ModuleCat.{u} A)}

/-- The cohomology of a dualizing complex is finite in every degree: it lies in the property
`DerivedCategory.homologyIn` of the finitely generated modules. -/
theorem homologyIn_isFG (h : DualizingComplex A ω) : homologyIn (ModuleCat.isFG A) ω :=
  (homologyIn_iff ω).2 fun n ↦ (ModuleCat.isFG_iff _).2 (h.cohomology_finite n)

/-- The homothety isomorphism `A ≅ RHom_A(ω, ω)` of a dualizing complex. -/
def homothety (h : DualizingComplex A ω) :
    (singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ≅
      ((derivedHom A (ModuleCat.{u} A)).obj (op ω)).obj ω :=
  have := h.isIso_derivedHomothety
  asIso (derivedHomothety A ω)

/-- The homothety isomorphism of a dualizing complex is the homothety map. -/
@[simp]
lemma homothety_hom (h : DualizingComplex A ω) : h.homothety.hom = derivedHomothety A ω :=
  (rfl)

/-- A dualizing complex has no nonzero morphisms to its nonzero shifts. -/
theorem subsingleton_hom_shift (h : DualizingComplex A ω) {n : ℤ} (hn : n ≠ 0) :
    Subsingleton (ω ⟶ ω⟦n⟧) :=
  ((dualizingComplex_iff ω).1 h).2.2.1 n hn

/-- The endomorphisms of a dualizing complex are exactly the homotheties `a • 𝟙 ω`, for unique
`a : A`. -/
theorem bijective_smul_id (h : DualizingComplex A ω) : Function.Bijective fun a : A ↦ a • 𝟙 ω :=
  ((dualizingComplex_iff ω).1 h).2.2.2

/-- A complex isomorphic to a dualizing complex is a dualizing complex. -/
theorem of_iso (h : DualizingComplex A ω) {ω' : DerivedCategory (ModuleCat.{u} A)}
    (e : ω ≅ ω') : DualizingComplex A ω' := by
  refine (dualizingComplex_iff ω').2 ⟨h.hasFiniteInjectiveDimension.of_iso e,
    fun n ↦ ?_, fun n hn ↦ ?_, ?_⟩
  · exact (ModuleCat.isFG_iff _).1
      ((homologyIn_iff ω').1 ((homologyIn _).prop_of_iso e h.homologyIn_isFG) n)
  · have := h.subsingleton_hom_shift hn
    exact (e.homCongr ((shiftFunctor _ n).mapIso e)).subsingleton_congr.1 inferInstance
  · have hcomp : (fun a : A ↦ a • 𝟙 ω') = Linear.homCongr A e e ∘ fun a : A ↦ a • 𝟙 ω := by
      funext a
      simp [Linear.homCongr_apply]
    rw [hcomp, EquivLike.comp_bijective]
    exact h.bijective_smul_id

/-- A shift of a dualizing complex is a dualizing complex. -/
theorem shift (h : DualizingComplex A ω) (k : ℤ) : DualizingComplex A (ω⟦k⟧) := by
  refine (dualizingComplex_iff _).2 ⟨h.hasFiniteInjectiveDimension.shift k,
    fun n ↦ ?_, fun n hn ↦ ?_, ?_⟩
  · exact (ModuleCat.isFG_iff _).1 ((homologyIn_iff _).1
      ((ObjectProperty.prop_shift_iff_of_isStableUnderShift _ ω k).2 h.homologyIn_isFG) n)
  · have := h.subsingleton_hom_shift hn
    exact ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ k)).homEquiv.trans
      (Iso.homCongr (Iso.refl _) ((shiftFunctorComm _ n k).app ω))).subsingleton_congr.1
        inferInstance
  · have hcomp : (fun a : A ↦ a • 𝟙 (ω⟦k⟧)) =
        (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) k).map ∘ fun a : A ↦ a • 𝟙 ω := by
      funext a
      simp
    rw [hcomp]
    exact ((Functor.FullyFaithful.ofFullyFaithful _).map_bijective _ _).comp h.bijective_smul_id

end DualizingComplex

instance : ObjectProperty.IsClosedUnderIsomorphisms (DualizingComplex A) where
  of_iso e h := h.of_iso e

instance : ObjectProperty.IsStableUnderShift (DualizingComplex A) ℤ where
  isStableUnderShiftBy k := ⟨fun _ h ↦ h.shift k⟩

/-- A complex is a dualizing complex exactly when any one of its shifts is. -/
@[simp]
theorem dualizingComplex_shift_iff (ω : DerivedCategory (ModuleCat.{u} A)) (k : ℤ) :
    DualizingComplex A (ω⟦k⟧) ↔ DualizingComplex A ω :=
  ObjectProperty.prop_shift_iff_of_isStableUnderShift (DualizingComplex A) ω k

variable (A) in
/-- A commutative ring, placed in degree `0`, is a dualizing complex for itself exactly when it
has finite injective dimension in the derived category: the finiteness, vanishing and homothety
conditions hold for every commutative ring. -/
theorem dualizingComplex_singleFunctor_obj_self_iff :
    DualizingComplex A ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) ↔
      ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)).HasFiniteInjectiveDimension := by
  refine ⟨fun h ↦ h.hasFiniteInjectiveDimension, fun hfin ↦ (dualizingComplex_iff _).2
    ⟨hfin, fun n ↦ ?_, fun n hn ↦ ?_, ?_⟩⟩
  · exact (ModuleCat.isFG_iff _).1 ((homologyIn_iff _).1 ((homologyIn_singleFunctor_obj_iff _ 0).2
      ((ModuleCat.isFG_iff _).2 (Module.Finite.self A))) n)
  · have hz := isZero_homologyFunctor_obj_shift_singleFunctor_obj (ModuleCat.of A A)
      (n := n) (i := 0) (a := 0) (by lia)
    exact (homFromProjectiveSingleAddEquiv (ModuleCat.of A A) _ 0).toEquiv.subsingleton_congr.2
      ⟨fun _ _ ↦ hz.eq_of_tgt _ _⟩
  · let e := homSingleSelfEquiv A A (ModuleCat.of A A) 0
    have he : (fun a : A ↦ a • 𝟙 ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))) =
        e.symm := by
      funext a
      apply e.injective
      rw [LinearEquiv.apply_symm_apply, map_smul, ← (singleFunctor _ 0).map_id,
        homSingleSelfEquiv_map]
      simp
    rw [he]
    exact e.symm.bijective

variable (A) in
/-- A commutative ring which is injective as a module over itself is a dualizing complex for
itself, placed in degree `0`. This applies to every field. -/
theorem dualizingComplex_singleFunctor_obj_self [Module.Injective A A] :
    DualizingComplex A ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) :=
  have : Injective (ModuleCat.of A A) := Module.injective_object_of_injective_module A A
  (dualizingComplex_singleFunctor_obj_self_iff A).2
    (hasFiniteInjectiveDimension_singleFunctor_obj _ 0)

end TauCeti
