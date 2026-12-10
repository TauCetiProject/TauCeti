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
import TauCeti.RepresentationTheory.LevelForms.Branching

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
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  have hleft (γ : G) (hγ : γ ∈ Γ) (x : G) :
      ⟪(f : G → V) (γ * x), (g : G → V) (γ * x)⟫_ℂ = ⟪(f : G → V) x, (g : G → V) x⟫_ℂ := by
    rw [ρ.levelForms_apply_mul_left f hγ, ρ.levelForms_apply_mul_left g hγ]
  simpa only [one_apply_eq_self, inner_conj_symm] using
    π.relIndex_mul_finrank_mul_classIntegral_matrixCoeff_branching hπ π hπ hunitary 1
      isometry_id (π.exists_eq_smul_one_of_isIrreducible hirr) Γ hJK f g hleft hpair v w

end ContRepresentation
