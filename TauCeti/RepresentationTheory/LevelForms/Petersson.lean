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
For an irreducible unitary archimedean representation, Schur orthogonality contributes the
inverse of the coefficient dimension. If the pointwise pairing of the level forms is right
invariant at the smaller level, normalization at a larger level contributes the inverse of
the level index. For a common unit archimedean vector, the result is the class-sum pairing
divided by the level index and the dimension. Stabilizer weights are retained at nonfree levels.

This is the normalization used in `New.Data.inner_lowerChainAtLevel` in
[`New/Determinant/Chain/ChainNorms.lean` of lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/ChainNorms.lean
-/

public section

open MeasureTheory Module TauCeti
open scoped InnerProductSpace

namespace ContRepresentation

/-- For an irreducible unitary archimedean representation and two level forms whose pointwise
pairing is right `J`-invariant, the class integral at `K` of the Haar-averaged pairing of their
scalar matrix coefficients is their weighted class-sum pairing divided by the level index and
the coefficient dimension. The archimedean vectors contribute the conjugate of their inner
product, which is one for a common unit vector. -/
theorem relIndex_mul_finrank_mul_classIntegral_matrixCoeff_eq
    {G H V : Type*} [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ H V) (hπ : Continuous π) (hunitary : π.IsUnitary)
    (hirr : Representation.IsIrreducible π.toRepresentation)
    {J K : Subgroup G} (Γ : Subgroup G) (hJK : J ≤ K) [J.IsFiniteRelIndex K]
    (ρ : Representation ℂ Jᵐᵒᵖ V)
    (f g : ρ.levelForms Γ)
    (hpair : J ≤ rightTranslationStabilizer (fun x ↦ ⟪(f : G → V) x, (g : G → V) x⟫_ℂ))
    (v w : V) :
    (J.relIndex K : ℂ) * finrank ℂ V *
        classIntegral Γ K (fun x ↦ ∫ h,
          ⟪π h w, (g : G → V) x⟫_ℂ * (starRingEnd ℂ) ⟪π h v, (f : G → V) x⟫_ℂ ∂haarProb H) =
      (starRingEnd ℂ) ⟪v, w⟫_ℂ *
        doubleCosetClassSum Γ J (fun x ↦ ⟪(f : G → V) x, (g : G → V) x⟫_ℂ) := by
  let c : ℂ := (finrank ℂ V : ℂ)⁻¹ * (starRingEnd ℂ) ⟪v, w⟫_ℂ
  have hSchur :
      (fun x ↦ ∫ h,
        ⟪π h w, (g : G → V) x⟫_ℂ * (starRingEnd ℂ) ⟪π h v, (f : G → V) x⟫_ℂ ∂haarProb H) =
      c • (fun x ↦ ⟪(f : G → V) x, (g : G → V) x⟫_ℂ) := by
    funext x
    rw [← π.inner_matrixCoeffLp hπ π hπ, π.schur_orthogonality_self hπ hunitary hirr]
    exact (mul_assoc _ _ _).symm
  rw [hSchur, classIntegral_eq_inv_relIndex_smul_doubleCosetClassSum
    (fun γ hγ x ↦ by
      simp only [Pi.smul_apply, ρ.levelForms_apply_mul_left f hγ, ρ.levelForms_apply_mul_left g hγ])
    hJK (fun u hu ↦ mem_rightTranslationStabilizer.mpr fun x ↦
      congrArg (c • ·) (mem_rightTranslationStabilizer.mp (hpair hu) x)), doubleCosetClassSum_smul]
  simp only [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, smul_eq_mul]
  have hd : (finrank ℂ V : ℂ) ≠ 0 := Representation.IsIrreducible.natCast_finrank_ne_zero hirr
  have hi : (J.relIndex K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.relIndex_ne_zero
  dsimp only [c]
  field_simp

end ContRepresentation
