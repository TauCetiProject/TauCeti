/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Jacobson rings via principal quotients, and Jacobson rings of dimension zero

A commutative ring is a Jacobson ring as soon as its Jacobson radical vanishes and its quotient by
every nonzero principal ideal is a Jacobson ring. Indeed, every nonzero prime ideal contains a
nonzero element, and so is the preimage of a prime ideal of such a quotient.

This is the shape of the Jacobson criterion of Bosch–Güntzer–Remmert for rings with a Weierstrass
theory: Weierstrass division makes the quotient by a nonzero element finite over a smaller ring,
so that `isJacobsonRing_of_isIntegral` applies to it, while the vanishing of the Jacobson radical
is checked separately.

In a Jacobson ring the nilradical is the intersection of the maximal ideals. With finitely many
maximal ideals, every prime ideal is then the intersection of finitely many maximal ideals, hence
one of them: the ring has Krull dimension zero
(`TauCeti.krullDimLE_zero_of_finite_maximalSpectrum`). Over a field, this is what makes an algebra
of finite type with finitely many maximal ideals finite-dimensional.

## Main results

* `TauCeti.isJacobsonRing_of_quotient_span_singleton`: a ring with zero Jacobson radical whose
  quotients by nonzero principal ideals are Jacobson rings is a Jacobson ring.
* `TauCeti.krullDimLE_zero_of_finite_maximalSpectrum`: a Jacobson ring with finitely many maximal
  ideals has Krull dimension zero.

## References

* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §§5.2.5–5.2.6.
-/

public section

namespace TauCeti

open Ideal

/-- **Jacobson rings via principal quotients.** A commutative ring whose Jacobson radical is
zero, and whose quotient by every nonzero principal ideal is a Jacobson ring, is a Jacobson
ring. -/
theorem isJacobsonRing_of_quotient_span_singleton {R : Type*} [CommRing R]
    (hR : Ring.jacobson R = ⊥)
    (h : ∀ x : R, x ≠ 0 → IsJacobsonRing (R ⧸ span {x})) : IsJacobsonRing R := by
  refine isJacobsonRing_iff_prime_eq.mpr fun P hP ↦ ?_
  rcases eq_or_ne P ⊥ with rfl | hP0
  · exact jacobson_bot.trans hR
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have hxP' : span {x} ≤ P := (span_singleton_le_iff_mem P).mpr hxP
  -- `P` is the preimage of its image in `R ⧸ (x)`, which is prime there.
  rw [← comap_map_mk hxP', ← comap_jacobson_of_surjective Ideal.Quotient.mk_surjective,
    isJacobsonRing_iff_prime_eq.mp (h x hx0) _ (isPrime_map_quotientMk_of_isPrime hxP')]

/-- **A Jacobson ring with finitely many maximal ideals has Krull dimension zero.** The nilradical
of a Jacobson ring is the intersection of its maximal ideals, so with finitely many maximal ideals
its prime spectrum is discrete. Finiteness of the maximal ideals is needed: `ℤ` is a Jacobson
ring of dimension one. -/
theorem krullDimLE_zero_of_finite_maximalSpectrum (R : Type*) [CommRing R] [IsJacobsonRing R]
    [Finite (MaximalSpectrum R)] : Ring.KrullDimLE 0 R := by
  refine (PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mp
    (PrimeSpectrum.discreteTopology_iff_finite_isMaximal_and_sInf_le_nilradical.mpr
      ⟨.of_surjective (fun x : MaximalSpectrum R ↦ ⟨x.asIdeal, x.isMaximal⟩)
        fun ⟨I, hI⟩ ↦ ⟨⟨I, hI⟩, rfl⟩, ?_⟩)).2
  -- The nilradical is radical, hence equal to its Jacobson radical, an intersection of maximal
  -- ideals.
  rw [nilradical, ← IsJacobsonRing.out ‹_› (radical_isRadical _), jacobson]
  exact sInf_le_sInf fun J hJ ↦ hJ.2

end TauCeti
