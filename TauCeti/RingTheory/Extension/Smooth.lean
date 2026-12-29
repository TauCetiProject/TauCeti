/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
* `Algebra.Extension.Hom.formallySmooth_ring`: a presentation that is formally smooth over a
  formally smooth presentation is formally smooth.
-/

public section

universe u

namespace Algebra

/-- The ring of the presentation given by a family of generators, a polynomial ring over `R`, is
formally smooth over `R`. -/
instance Generators.formallySmooth_toExtension_ring {R S ι : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (P : Generators R S ι) : FormallySmooth R P.toExtension.Ring :=
  inferInstanceAs (FormallySmooth R (MvPolynomial ι R))

/-- An algebra of finite type has a formally smooth presentation of finite type: a polynomial ring
in finitely many variables. -/
theorem FiniteType.exists_extension_formallySmooth (R : Type u) (S : Type*) [CommRing R]
    [CommRing S] [Algebra R S] [FiniteType R S] :
    ∃ P : Extension.{u} R S, FormallySmooth R P.Ring ∧ FiniteType R P.Ring := by
  obtain ⟨n, f, hf⟩ := FiniteType.iff_quotient_mvPolynomial''.mp ‹FiniteType R S›
  exact ⟨.ofSurjective f hf, inferInstanceAs (FormallySmooth R (MvPolynomial (Fin n) R)),
    inferInstanceAs (FiniteType R (MvPolynomial (Fin n) R))⟩

/-- Let `f : P → E` be a homomorphism of presentations of `R`-algebras. If `E` is formally smooth
over `P` and `P` is formally smooth over `R`, then `E` is formally smooth over `R`. -/
theorem Extension.Hom.formallySmooth_ring {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] {P : Extension R S} {E : Extension R T}
    [FormallySmooth R P.Ring] (f : P.Hom E) (hf : f.toRingHom.FormallySmooth) :
    FormallySmooth R E.Ring := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower R P.Ring E.Ring :=
    .of_algebraMap_eq fun r ↦ (f.toRingHom_algebraMap r).symm
  have : FormallySmooth P.Ring E.Ring := hf
  exact .comp R P.Ring E.Ring

end Algebra
