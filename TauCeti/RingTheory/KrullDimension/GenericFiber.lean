/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Localization
import TauCeti.RingTheory.Jacobson.DimensionLEOne
import TauCeti.RingTheory.Jacobson.FiniteType
import TauCeti.RingTheory.KrullDimension.Localization

/-!
# The generic fibre of an affine scheme over a Jacobson domain

Let `R` be a Jacobson domain that is not a field, such as `ℤ`, with fraction field `K`, and let
`Y = Spec (R[x₁, …, xₙ] ⧸ I)` be a closed subscheme of affine space over `R`. Its generic fibre
`Y_K = Spec (K[x₁, …, xₙ] ⧸ I K[x₁, …, xₙ])` has dimension at most `dim Y - 1`. Since `R` is a
Jacobson ring, maximal ideals of finitely generated `R`-algebras contract to maximal ideals of
`R`, which are nonzero; for `R = ℤ`, the residue field of a closed point of `Y` has positive
characteristic. So every maximal ideal of `R[x₁, …, xₙ]` contains a nonzero constant
(`MvPolynomial.exists_C_mem_of_isMaximal`), no closed point of `Y` lies on `Y_K`, and every chain
of primes of `Y_K` extends by a closed point of `Y`.

A codimension condition on `Y` in `𝔸ⁿ_ℤ`, which has dimension `n + 1`, thus bounds the dimension
of `Y_ℚ` in `𝔸ⁿ_ℚ`, where elimination over a field applies.

## Main results

* `TauCeti.ringKrullDim_quotient_map_map_algebraMap_add_one_le`: `dim Y_K + 1 ≤ dim Y`.
* `TauCeti.ringKrullDim_quotient_map_map_intCastRingHom_le`: for `R = ℤ`, if `Y` has dimension at
  most `d + 1`, then `Y_ℚ` has dimension at most `d`.
-/

public section

open MvPolynomial

variable {σ R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

namespace TauCeti

/-- **The generic fibre of an affine scheme over a Jacobson domain has smaller dimension.** Let
`R` be a Jacobson domain that is not a field, with fraction ring `K`. For an ideal `I` of
`R[x₁, …, xₙ]`, the Krull dimension of `K[x₁, …, xₙ] ⧸ I K[x₁, …, xₙ]` plus one is at most that
of `R[x₁, …, xₙ] ⧸ I`. -/
theorem ringKrullDim_quotient_map_map_algebraMap_add_one_le [IsDomain R] [IsJacobsonRing R]
    (hR : ¬IsField R) [IsFractionRing R K] [Finite σ] (I : Ideal (MvPolynomial σ R)) :
    ringKrullDim (MvPolynomial σ K ⧸ I.map (map (algebraMap R K))) + 1 ≤
      ringKrullDim (MvPolynomial σ R ⧸ I) := by
  let := algebraMvPolynomial (σ := σ) (R := R) (S := K)
  rw [← algebraMap_def]
  refine ringKrullDim_quotient_map_algebraMap_add_one_le
    ((nonZeroDivisors R).map (C : R →+* MvPolynomial σ R)) I fun P hP _ ↦ ?_
  obtain ⟨r, hr, hrP⟩ := exists_C_mem_of_isMaximal hR P
  exact Set.not_disjoint_iff.mpr
    ⟨C r, Submonoid.mem_map_of_mem _ (mem_nonZeroDivisors_of_ne_zero hr), hrP⟩

/-- If `Y = Spec (ℤ[σ] ⧸ I)` has Krull dimension at most `d + 1`, its generic fibre
`ℚ[σ] ⧸ I ℚ[σ]` has Krull dimension at most `d`. -/
theorem ringKrullDim_quotient_map_map_intCastRingHom_le [Finite σ] (I : Ideal (MvPolynomial σ ℤ))
    {d : ℕ} (hd : ringKrullDim (MvPolynomial σ ℤ ⧸ I) ≤ d + 1) :
    ringKrullDim (MvPolynomial σ ℚ ⧸ I.map (map (Int.castRingHom ℚ))) ≤ d := by
  have h := (ringKrullDim_quotient_map_map_algebraMap_add_one_le (K := ℚ) Int.not_isField I).trans
    hd
  rw [algebraMap_int_eq] at h
  generalize ringKrullDim (MvPolynomial σ ℚ ⧸ I.map (map (Int.castRingHom ℚ))) = D at h ⊢
  induction D using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe D =>
    norm_cast at h ⊢
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp h

end TauCeti
