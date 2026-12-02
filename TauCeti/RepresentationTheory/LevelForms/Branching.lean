/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.RepresentationTheory.Compact.Intertwiner.Branching

/-!
# Petersson pairings after restriction of type

When the test type occurs once in the restricted archimedean representation, the compact
average of the scalar coefficient pairing is a multiple of the pairing with the restricted
vector-valued form. The finite-adelic class sum retains the stabilizer weights and accounts
for any change of level.

This is the branching and class-sum calculation in
`New.Data.exists_integral_eq_mul_inner_restrictToFormY` in
[lsernau/grh-lean, `New/UpperBound/Seesaw/SeesawIdentity.lean` at `72fead1`][seesaw].

[seesaw]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/SeesawIdentity.lean
-/

public section

open MeasureTheory TauCeti
open scoped InnerProductSpace

namespace ContRepresentation

/-- Pair the scalar coefficient of a test form `f` with the coefficient of a form `g` of a
possibly larger archimedean type `ρ`. If the test type occurs with multiplicity one via `e`,
the class integral is the pairing with the restriction of `g` along `e`, times the coefficient
`⟪w, e v⟫` divided by the dimension of the test type and the index of the level. It is enough
for the pointwise pairing, not the individual vectors, to be invariant at the specified level. -/
theorem relIndex_mul_finrank_mul_classIntegral_matrixCoeff_branching
    {G H V W : Type*} [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (π : ContRepresentation ℂ H V) (hπ : Continuous π)
    (ρ : ContRepresentation ℂ H W) (hρ : Continuous ρ) (hunitary : ρ.IsUnitary)
    (e : ContIntertwiningMap π ρ) (he : Isometry e)
    (hmul : ∀ F : ContIntertwiningMap π ρ, ∃ c : ℂ, F = c • e)
    {J K : Subgroup G} (Γ : Subgroup G) (hJK : J ≤ K) [J.IsFiniteRelIndex K]
    (f : G → V) (g : G → W)
    (hleft : ∀ γ ∈ Γ, ∀ x, ⟪e (f (γ * x)), g (γ * x)⟫_ℂ = ⟪e (f x), g x⟫_ℂ)
    (hright : J ≤ rightTranslationStabilizer (fun x ↦ ⟪e (f x), g x⟫_ℂ))
    (v : V) (w : W) :
    (J.relIndex K : ℂ) * Module.finrank ℂ V *
        classIntegral Γ K (fun x ↦ ∫ h,
          ⟪ρ h w, g x⟫_ℂ * (starRingEnd ℂ) ⟪π h v, f x⟫_ℂ ∂haarProb H) =
      ⟪w, e v⟫_ℂ * doubleCosetClassSum Γ J (fun x ↦ ⟪e (f x), g x⟫_ℂ) := by
  by_cases hd : Module.finrank ℂ V = 0
  · simp [hd, finrank_zero_iff_forall_zero.mp hd v]
  let c : ℂ := (Module.finrank ℂ V : ℂ)⁻¹ * ⟪w, e v⟫_ℂ
  have hSchur : (fun x ↦ ∫ h,
        ⟪ρ h w, g x⟫_ℂ * (starRingEnd ℂ) ⟪π h v, f x⟫_ℂ ∂haarProb H) =
      c • (fun x ↦ ⟪e (f x), g x⟫_ℂ) := by
    funext x
    rw [← π.inner_matrixCoeffLp hπ ρ hρ]
    simp only [Pi.smul_apply, smul_eq_mul, c, mul_assoc]
    rw [← π.schur_orthogonality_branching hπ ρ hρ hunitary e he hmul v (f x) w (g x),
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hd)]
  rw [hSchur, classIntegral_eq_inv_relIndex_smul_doubleCosetClassSum
    (fun γ hγ x ↦ by simp only [Pi.smul_apply, hleft γ hγ x]) hJK
    (fun j hj ↦ mem_rightTranslationStabilizer.mpr fun x ↦
      congrArg (c • ·) (mem_rightTranslationStabilizer.mp (hright hj) x)), doubleCosetClassSum_smul]
  simp only [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, smul_eq_mul]
  have hi : (J.relIndex K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.relIndex_ne_zero
  have hd' : (Module.finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  dsimp only [c]
  field_simp

end ContRepresentation
