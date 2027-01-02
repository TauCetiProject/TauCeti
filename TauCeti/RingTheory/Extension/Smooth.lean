/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Extension.Generators
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.Smooth.Basic

/-!
# Formally smooth presentations

A presentation `P → S` of an `R`-algebra `S` is formally smooth if the ring `P` is formally smooth
over `R`. This file gives the basic examples and the behaviour under composition.

## Main results

* `Algebra.Generators.formallySmooth_toExtension_ring`: the presentation given by a family of
  generators is formally smooth.
* `Algebra.FiniteType.exists_extension_formallySmooth`: an algebra of finite type has a formally
  smooth presentation of finite type.
* `Algebra.EssFiniteType.exists_extension_formallySmooth`: an algebra essentially of finite type has
  a formally smooth presentation that is essentially of finite type.
* `Algebra.Extension.exists_hom_smooth`: a presentation of `S` maps to a presentation of any
  `S`-algebra of finite type by a smooth homomorphism.
* `Algebra.Extension.Hom.formallySmooth_ring`: a presentation that is formally smooth over a
  formally smooth presentation is formally smooth.
-/

public section

universe u w

namespace Algebra

/-- The ring of the presentation given by a family of generators, a polynomial ring over `R`, is
formally smooth over `R`. -/
instance Generators.formallySmooth_toExtension_ring {R S ι : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (P : Generators R S ι) : FormallySmooth R P.toExtension.Ring :=
  inferInstanceAs (FormallySmooth R (MvPolynomial ι R))

/-- An algebra of finite type has a formally smooth presentation of finite type. -/
theorem FiniteType.exists_extension_formallySmooth (R : Type u) (S : Type*) [CommRing R]
    [CommRing S] [Algebra R S] [FiniteType R S] :
    ∃ P : Extension.{u} R S, FormallySmooth R P.Ring ∧ FiniteType R P.Ring := by
  obtain ⟨n, ⟨P⟩⟩ := FiniteType.iff_exists_generators.mp ‹FiniteType R S›
  exact ⟨P.toExtension, inferInstance, inferInstanceAs (FiniteType R (MvPolynomial (Fin n) R))⟩

/-- An algebra essentially of finite type has a formally smooth presentation that is essentially of
finite type. -/
theorem EssFiniteType.exists_extension_formallySmooth (R : Type u) (S : Type*) [CommRing R]
    [CommRing S] [Algebra R S] [EssFiniteType R S] :
    ∃ P : Extension.{u} R S, FormallySmooth R P.Ring ∧ EssFiniteType R P.Ring := by
  -- Localize a presentation of a subalgebra of finite type of which `S` is a localization.
  obtain ⟨P, _, _⟩ := FiniteType.exists_extension_formallySmooth R (EssFiniteType.subalgebra R S)
  let M := (EssFiniteType.submonoid R S).comap (algebraMap P.Ring (EssFiniteType.subalgebra R S))
  have : FormallySmooth P.Ring (Localization M) := .of_isLocalization M
  exact ⟨P.localization (EssFiniteType.submonoid R S), .comp R P.Ring (Localization M),
    inferInstanceAs (EssFiniteType R (Localization M))⟩

/-- Let `T` be an `S`-algebra of finite type. A presentation `P` of `S` maps to a presentation `E`
of `T` such that `E` is smooth over `P`. -/
theorem Extension.exists_hom_smooth {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [FiniteType S T]
    (P : Extension.{w} R S) : ∃ (E : Extension.{w} R T) (f : P.Hom E), f.toRingHom.Smooth := by
  let := ((algebraMap S T).comp (algebraMap P.Ring S)).toAlgebra
  have : IsScalarTower P.Ring S T := .of_algebraMap_eq' rfl
  have : IsScalarTower R P.Ring T := .to₁₂₄ R P.Ring S T
  have : FiniteType P.Ring S := .of_surjective (Algebra.ofId P.Ring S) P.algebraMap_surjective
  obtain ⟨n, a, ha⟩ := FiniteType.iff_quotient_mvPolynomial''.mp (.trans ‹_› ‹FiniteType S T›)
  let E : Extension.{w} R T := .ofSurjective (a.restrictScalars R) ha
  let f : P.Hom E := .ofAlgHom (IsScalarTower.toAlgHom R P.Ring (MvPolynomial (Fin n) P.Ring))
    (AlgHom.ext a.commutes)
  -- By definition, `E.Ring` is the polynomial ring, and the map of rings underlying `f` is its
  -- structure map over `P.Ring`.
  have hf : f.toRingHom = (algebraMap P.Ring (MvPolynomial (Fin n) P.Ring) : _ →+* E.Ring) := rfl
  have h : (algebraMap P.Ring (MvPolynomial (Fin n) P.Ring)).Smooth :=
    RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩
  exact ⟨E, f, hf ▸ h⟩

/-- Let `f : P → E` be a homomorphism of presentations of `R`-algebras. If `E` is formally smooth
over `P` and `P` is formally smooth over `R`, then `E` is formally smooth over `R`. -/
theorem Extension.Hom.formallySmooth_ring {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] {P : Extension R S} {E : Extension R T}
    [FormallySmooth R P.Ring] (f : P.Hom E) (hf : f.toRingHom.FormallySmooth) :
    FormallySmooth R E.Ring := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower R P.Ring E.Ring := .of_algHom f.toAlgHom
  have : FormallySmooth P.Ring E.Ring := hf
  exact .comp R P.Ring E.Ring

end Algebra
