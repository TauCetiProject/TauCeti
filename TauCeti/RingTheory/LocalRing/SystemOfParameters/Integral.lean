/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LocalRing.SystemOfParameters.Basic
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Ideal.IntegralClosure.IntegralExtension
import TauCeti.RingTheory.KrullDimension.Integral

/-!
# Systems of parameters along integral local extensions

An integral homomorphism of local rings of the same Krull dimension maps systems of parameters
to systems of parameters. For an injective integral extension of local rings, which keeps the
dimension, a list in the smaller ring is a system of parameters exactly when its image is one.
-/

public section

open IsLocalRing Ideal

namespace TauCeti

/-- An integral homomorphism of local rings of the same Krull dimension, for instance a finite
one, maps systems of parameters to systems of parameters. It need not be injective: the quotient
map `R → R ⧸ I` is integral. Neither ring needs to be Noetherian. -/
theorem IsSystemOfParameters.map_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [Algebra.IsIntegral R S] {xs : List R}
    (h : IsSystemOfParameters R xs) (hdim : ringKrullDim S = ringKrullDim R) :
    IsSystemOfParameters S (xs.map (algebraMap R S)) :=
  h.map radical_map_maximalIdeal_of_isIntegral hdim

/-- Injective integral extensions of local rings preserve and reflect systems of
parameters. Neither ring needs to be Noetherian. -/
theorem isSystemOfParameters_map_iff_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S]
    {xs : List R} :
    IsSystemOfParameters S (xs.map (algebraMap R S)) ↔ IsSystemOfParameters R xs := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦
    h.map_of_isIntegral (ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := R))⟩
  · rw [← List.length_map (algebraMap R S), h.length_eq,
      ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := R)]
  · rw [← comap_radical_map_of_isIntegral (S := S), map_ofList, h.radical_ofList_eq,
      comap_eq_maximalIdeal_of_isIntegral]

end TauCeti
