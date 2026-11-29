/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.RepresentationTheory.Compact.SchurOrthogonality
public import TauCeti.RepresentationTheory.LevelForms.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.Irreducible

/-!
# Petersson normalization for level forms at a definite place

To compute a Petersson pairing of scalar matrix coefficients in the definite case, first
average over the compact archimedean group and then take a finite-adelic class integral.
Schur orthogonality contributes the inverse of the coefficient dimension, and normalization
at a larger level contributes the inverse of the level index. For a common unit
archimedean vector, this leaves exactly the class-sum pairing divided by those two factors.
Stabilizer weights are retained at nonfree levels.

This is the normalization used in `New.Data.inner_lowerChainAtLevel` in
[`New/Determinant/Chain/ChainNorms.lean` of lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/ChainNorms.lean
-/

public section

open MeasureTheory Module TauCeti
open scoped InnerProductSpace

namespace ContRepresentation

/-- The class integral of the Haar-averaged pairing of scalar matrix coefficients of two
level forms is their weighted class-sum pairing divided by the level index and the dimension
of the archimedean representation. Different archimedean vectors contribute the conjugate of
their inner product; in particular the factor is one for a common unit vector. -/
theorem relIndex_mul_finrank_mul_classIntegral_matrixCoeff_eq
    {G H V : Type*} [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ H V) (hπ : Continuous π) (hunitary : π.IsUnitary)
    (hirr : Representation.IsIrreducible π.toRepresentation)
    {J K : Subgroup G} (Γ : Subgroup G) (hJK : J ≤ K) [J.IsFiniteRelIndex K]
    (ρ : Representation ℂ Jᵐᵒᵖ V)
    (hρ : ∀ u x y, ⟪ρ u x, ρ u y⟫_ℂ = ⟪x, y⟫_ℂ)
    (f g : ρ.levelForms Γ) (v w : V) :
    (J.relIndex K : ℂ) * finrank ℂ V *
        classIntegral Γ K (fun x ↦ ∫ h,
          ⟪π h w, (g : G → V) x⟫_ℂ * (starRingEnd ℂ) ⟪π h v, (f : G → V) x⟫_ℂ ∂haarProb H) =
      (starRingEnd ℂ) ⟪v, w⟫_ℂ *
        doubleCosetClassSum Γ J (fun x ↦ ⟪(f : G → V) x, (g : G → V) x⟫_ℂ) := by
  let c : ℂ := (finrank ℂ V : ℂ)⁻¹ * (starRingEnd ℂ) ⟪v, w⟫_ℂ
  have hSchur (x : G) :
      (∫ h, ⟪π h w, (g : G → V) x⟫_ℂ * (starRingEnd ℂ) ⟪π h v, (f : G → V) x⟫_ℂ ∂haarProb H) =
        c * ⟪(f : G → V) x, (g : G → V) x⟫_ℂ := by
    rw [← π.inner_matrixCoeffLp hπ π hπ, π.schur_orthogonality_self hπ hunitary hirr]
    exact (mul_assoc _ _ _).symm
  simp only [hSchur]
  rw [classIntegral_eq_inv_relIndex_smul_doubleCosetClassSum (J := J) (K := K)
    (fun γ hγ x ↦ by rw [ρ.levelForms_apply_mul_left f hγ, ρ.levelForms_apply_mul_left g hγ]) hJK
    (fun u hu ↦ mem_rightTranslationStabilizer.mpr fun x ↦ by
      rw [ρ.levelForms_apply_mul_right f ⟨u, hu⟩, ρ.levelForms_apply_mul_right g ⟨u, hu⟩, hρ])]
  have hsum : doubleCosetClassSum Γ J (fun x ↦ c * ⟪(f : G → V) x, (g : G → V) x⟫_ℂ) =
      c * doubleCosetClassSum Γ J (fun x ↦ ⟪(f : G → V) x, (g : G → V) x⟫_ℂ) := by
    simp only [doubleCosetClassSum_def, Rat.smul_def, mul_finsum]
    exact finsum_congr fun q ↦ mul_left_comm _ _ _
  rw [hsum]
  simp only [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
  have hd : (finrank ℂ V : ℂ) ≠ 0 := Representation.IsIrreducible.natCast_finrank_ne_zero hirr
  have hi : (J.relIndex K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.relIndex_ne_zero
  dsimp only [c]
  field_simp

end ContRepresentation
