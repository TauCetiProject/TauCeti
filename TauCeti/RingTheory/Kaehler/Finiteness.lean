/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.PBasis
public import TauCeti.RingTheory.Kaehler.BaseChange
public import TauCeti.RingTheory.Unramified.LocalRing
public import Mathlib.Data.Nat.Log
import TauCeti.FieldTheory.Frobenius.Range
import TauCeti.RingTheory.Derivation.Basic

/-!
# Finite differentials and Frobenius degrees

Finite Frobenius makes the module of relative differentials finite over any base.
Conversely, finiteness of differentials over the prime field forces finite Frobenius
degree at every residue field. In fact only the fibre of the module of differentials
at the given prime needs to be finite. Its dimension bounds the logarithm of that degree.

These are degree-zero finiteness results in the setting of Dundas and Morrow,
*Finite generation and continuity of topological Hochschild and cyclic homology*,
§3, and Clausen, Mathew and Morrow, *K-theory and topological cyclic homology of
henselian pairs*, §5.1.
-/

public section

open KaehlerDifferential TensorProduct

namespace TauCeti

variable (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- If a ring is essentially of finite type over a ring of constants for the universal
derivation, its relative differentials are finite. The two base rings need not form a tower. -/
theorem finite_kaehlerDifferential_of_essFiniteType {B : Type*} [CommRing B]
    {f : B →+* S} (hf : f.EssFiniteType) (h : ∀ b : B, D R S (f b) = 0) :
    Module.Finite S Ω[S⁄R] := by
  let := f.toAlgebra
  have : Algebra.EssFiniteType B S := hf
  let d := (D R S).ofMapAlgebraMap (R := B) h
  apply Module.Finite.of_surjective d.liftKaehlerDifferential
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_range_derivation, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  exact ⟨D B S s, by simp [d]⟩

/-- Finite Frobenius suffices for finiteness of differentials, even over an imperfect base. -/
theorem finite_kaehlerDifferential_of_finite_frobenius {p : ℕ} [Fact p.Prime] [CharP S p]
    (hf : (frobenius S p).Finite) : Module.Finite S Ω[S⁄R] := by
  apply finite_kaehlerDifferential_of_essFiniteType R hf.finiteType.essFiniteType
  intro x
  rw [frobenius_def]
  exact (D R S).map_pow_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero S p) x

variable (p : ℕ) [hp : Fact p.Prime] (S) (K : Type*) [Field K] [ExpChar K p]
  [Algebra R K] [Algebra S K] [IsScalarTower R S K] [Algebra.FormallyUnramified S K]

/-- At a formally unramified field point, finite cotangent fibre implies finite
Frobenius degree whenever the base maps into the subfield of powers. -/
theorem finiteDimensional_fieldRange_frobenius_of_finite_kaehlerDifferential
    [Module.Finite K (K ⊗[S] Ω[S⁄R])]
    (hR : ∀ r : R, algebraMap R K r ∈ (frobenius K p).fieldRange) :
    FiniteDimensional (frobenius K p).fieldRange K :=
  (finiteDimensional_kaehlerDifferential_iff p R K hR).mp
    (Module.Finite.of_surjective _ (mapBaseChange_surjective_of_formallyUnramified R S K))

/-- The logarithmic Frobenius degree is the dimension of the field differentials,
bounded by the dimension of the cotangent fibre. -/
theorem log_finrank_fieldRange_frobenius_of_finite_kaehlerDifferential
    [Module.Finite K (K ⊗[S] Ω[S⁄R])]
    (hR : ∀ r : R, algebraMap R K r ∈ (frobenius K p).fieldRange) :
    Nat.log p (Module.finrank (frobenius K p).fieldRange K) = Module.finrank K Ω[K⁄R] ∧
      Module.finrank K Ω[K⁄R] ≤ Module.finrank K (K ⊗[S] Ω[S⁄R]) := by
  have := finiteDimensional_fieldRange_frobenius_of_finite_kaehlerDifferential R S p K hR
  rw [finrank_fieldRange_frobenius_eq_pow_finrank_kaehlerDifferential p R K hR,
    Nat.log_pow hp.out.one_lt]
  exact ⟨rfl, LinearMap.finrank_le_finrank_of_surjective
    (mapBaseChange_surjective_of_formallyUnramified R S K)⟩

end TauCeti

/-- Over a perfect base, finiteness of the fibre of relative differentials at a prime
forces the Frobenius endomorphism of its residue field to be finite. -/
theorem Ideal.finite_frobenius_residueField_of_finite_kaehlerDifferential
    {S : Type*} [CommRing S] (P : Ideal S) [P.IsPrime] (p : ℕ) [Fact p.Prime]
    [ExpChar P.ResidueField p] (R : Type*) [CommRing R] [Algebra R S] [PerfectRing R p]
    [Module.Finite P.ResidueField (P.ResidueField ⊗[S] Ω[S⁄R])] :
    (frobenius P.ResidueField p).Finite := by
  let f := frobenius P.ResidueField p
  have h : Module.Finite f.fieldRange P.ResidueField :=
    TauCeti.finiteDimensional_fieldRange_frobenius_of_finite_kaehlerDifferential R S p _
      (TauCeti.algebraMap_mem_fieldRange_frobenius_of_perfectRing p)
  -- The inclusion after range restriction sends each element to its Frobenius image.
  exact (RingHom.finite_algebraMap.mpr h).comp
    (RingHom.Finite.of_surjective f.rangeRestrictField f.rangeRestrictField_bijective.2)
