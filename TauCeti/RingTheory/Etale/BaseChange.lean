/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Localization.Defs

import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Projectivity and base change of étale algebras

A finite étale algebra is a projective module (`Algebra.Etale.projective_of_finite`, and
`CommAlgCat.FiniteEtale.projective` for the objects of `CommAlgCat.FiniteEtale`).

Functoriality of `CommAlgCat.FiniteEtale.baseChange`: in a scalar tower `R → S → T`, composing base
change from `R` to `S` with base change from `S` to `T` is naturally isomorphic to base change from
`R` to `T` (`CommAlgCat.FiniteEtale.baseChangeCompIso`). As a consequence, base change along a
bijective ring homomorphism is an equivalence of categories
(`CommAlgCat.FiniteEtale.isEquivalence_baseChange_of_bijective`).

Formal étaleness of a localization passes to pushouts
(`TauCeti.Algebra.FormallyEtale.of_isPushout_of_isLocalization`). Here the base may first be
enlarged along a formally unramified map.
-/

public section

open CategoryTheory

universe u v

/-- A finite étale algebra is a projective module. -/
theorem Algebra.Etale.projective_of_finite (S A : Type*) [CommRing S] [CommRing A] [Algebra S A]
    [Module.Finite S A] [Algebra.Etale S A] : Module.Projective S A :=
  have := Module.FinitePresentation.of_finite_of_finitePresentation S A
  Module.Flat.projective_of_finitePresentation

/-- **Base change of a formally étale localization.** Let `S' = O' ⊗[U] S`, where `U` is formally
unramified over `O`. If the localization `E'` of `O'` at `M` is formally étale over `O`, then the
corresponding localization `L'` of `S'` is formally étale over `S`, being the base change of
`U → E'`. -/
theorem TauCeti.Algebra.FormallyEtale.of_isPushout_of_isLocalization (O U : Type*)
    {O' S S' : Type*} [CommRing O] [CommRing U] [CommRing O'] [CommRing S] [CommRing S']
    [Algebra O U] [Algebra U O'] [Algebra O O'] [IsScalarTower O U O'] [Algebra U S] [Algebra S S']
    [Algebra U S'] [Algebra O' S'] [IsScalarTower U S S'] [IsScalarTower U O' S']
    [Algebra.FormallyUnramified O U] [Algebra.IsPushout U O' S S'] (M : Submonoid O') (E' : Type*)
    [CommRing E'] [Algebra O' E'] [Algebra O E'] [IsScalarTower O O' E'] [IsLocalization M E']
    [Algebra.FormallyEtale O E'] (L' : Type*) [CommRing L'] [Algebra S' L']
    [IsLocalization (Algebra.algebraMapSubmonoid S' M) L'] [Algebra S L'] [IsScalarTower S S' L'] :
    Algebra.FormallyEtale S L' := by
  let : Algebra O' L' := ((algebraMap S' L').comp (algebraMap O' S')).toAlgebra
  have : IsScalarTower O' S' L' := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra E' L' := (IsLocalization.lift (M := M) (S := E') (g := algebraMap O' L') fun m ↦
    IsLocalization.map_units L' (⟨_, Algebra.mem_algebraMapSubmonoid_of_mem m⟩ :
      Algebra.algebraMapSubmonoid S' M)).toAlgebra
  have : IsScalarTower O' E' L' := .of_algebraMap_eq fun x ↦ (IsLocalization.lift_eq _ x).symm
  have h : Algebra.IsPushout O' E' S' L' := (Algebra.isPushout_of_isLocalization M E' S' L').symm
  let : Algebra U E' := ((algebraMap O' E').comp (algebraMap U O')).toAlgebra
  have : IsScalarTower U O' E' := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra U L' := ((algebraMap S' L').comp (algebraMap U S')).toAlgebra
  have : IsScalarTower U S' L' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower U S L' := .to₁₂₄ U S S' L'
  have : IsScalarTower U O' L' := .to₁₂₄ U O' S' L'
  have : IsScalarTower U E' L' := .to₁₃₄ U O' E' L'
  have : IsScalarTower O U E' := .to₁₂₄ O U O' E'
  have : Algebra.IsPushout U S E' L' := ((Algebra.IsPushout.comp_iff U O' S S').2 h).symm
  have : Algebra.FormallyEtale U E' := .of_restrictScalars (R := O)
  exact .of_equiv (Algebra.IsPushout.equiv U S E' L')

namespace CommAlgCat.FiniteEtale

/-- Each object of the category of finite étale `S`-algebras is a projective `S`-module. -/
instance projective {S : Type u} [CommRing S] (A : FiniteEtale.{v} S) :
    Module.Projective S A.obj :=
  Algebra.Etale.projective_of_finite S A.obj

section Tower

variable (R : Type v) (S T : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- Base change of finite étale algebras composes up to natural isomorphism in a scalar tower. -/
noncomputable def baseChangeCompIso :
    baseChange.{u} R S ⋙ baseChange.{u} S T ≅ baseChange.{u} R T :=
  NatIso.ofComponents
    (fun A ↦ isoMk (Algebra.TensorProduct.cancelBaseChange R S T T A))
    fun {A B} f ↦ by
      dsimp [baseChange]
      ext
      simp

/-- Component of `(baseChangeCompIso R S T).hom` at `A`. -/
@[simp]
theorem baseChangeCompIso_hom_app (A : FiniteEtale.{u} R) :
    (baseChangeCompIso R S T).hom.app A =
      (isoMk (Algebra.TensorProduct.cancelBaseChange R S T T A)).hom :=
  (rfl)

/-- Component of `(baseChangeCompIso R S T).inv` at `A`. -/
@[simp]
theorem baseChangeCompIso_inv_app (A : FiniteEtale.{u} R) :
    (baseChangeCompIso R S T).inv.app A =
      (isoMk (Algebra.TensorProduct.cancelBaseChange R S T T A)).inv :=
  (rfl)

end Tower

/-- Base change of finite étale algebras along a bijective ring homomorphism is an equivalence of
categories. -/
theorem isEquivalence_baseChange_of_bijective {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (h : Function.Bijective (algebraMap R S)) :
    (baseChange.{u} R S).IsEquivalence := by
  let e : R ≃+* S := RingEquiv.ofBijective (algebraMap R S) h
  let : Algebra S R := e.symm.toRingHom.toAlgebra
  have : IsScalarTower R S R := .of_algebraMap_eq fun r ↦ (e.symm_apply_apply r).symm
  have : IsScalarTower S R S := .of_algebraMap_eq fun s ↦ (e.apply_symm_apply s).symm
  exact Functor.IsEquivalence.mk' (baseChange.{u} S R)
    ((baseChangeSelfIso R).symm ≪≫ (baseChangeCompIso R S R).symm)
    (baseChangeCompIso S R S ≪≫ baseChangeSelfIso S)

end CommAlgCat.FiniteEtale
