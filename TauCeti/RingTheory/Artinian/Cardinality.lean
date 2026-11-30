/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Quotient.Index

/-!
# Finiteness of Artinian rings with finite residue fields

A commutative Artinian ring is finite if its quotients by maximal ideals are finite.
In particular, an Artinian local ring with finite residue field is finite.
This applies Mathlib's `IsArtinianRing.quotNilradicalPowEquivPi` at a power killing the
nilradical, and `Ideal.finite_quotient_pow` to its factors.
-/

public section

namespace TauCeti

/-- A commutative Artinian ring whose residue fields at all maximal ideals are finite
is finite. -/
theorem finite_of_isArtinianRing (R : Type*) [CommRing R] [IsArtinianRing R]
    (h : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.asIdeal)) : Finite R := by
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical R
  have (m : MaximalSpectrum R) : Finite (R ⧸ m.asIdeal ^ n) := by
    have := h m
    exact Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n
  have : Finite (R ⧸ nilradical R ^ n) :=
    Finite.of_equiv _ (IsArtinianRing.quotNilradicalPowEquivPi R n).toEquiv.symm
  rw [hn, Ideal.zero_eq_bot] at this
  exact Finite.of_equiv _ (RingEquiv.quotientBot R).toEquiv

/-- An Artinian commutative local ring with finite residue field is finite.
This specializes `TauCeti.finite_of_isArtinianRing` using the unique maximal ideal. -/
theorem IsLocalRing.finite_of_isArtinianRing (R : Type*) [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] [Finite (IsLocalRing.ResidueField R)] : Finite R := by
  apply TauCeti.finite_of_isArtinianRing
  intro m
  rw [IsLocalRing.eq_maximalIdeal m.isMaximal]
  simpa only [IsLocalRing.ResidueField] using (inferInstance : Finite (IsLocalRing.ResidueField R))

end TauCeti
