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
    {𝕜 G H V W : Type*} [RCLike 𝕜] [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]
    (π : ContRepresentation 𝕜 H V) (hπ : Continuous π)
    (ρ : ContRepresentation 𝕜 H W) (hρ : Continuous ρ) (hunitary : ρ.IsUnitary)
    (e : ContIntertwiningMap π ρ) (he : Isometry e)
    (hmul : ∀ F : ContIntertwiningMap π ρ, ∃ c : 𝕜, F = c • e)
    {J K : Subgroup G} (Γ : Subgroup G) (hJK : J ≤ K) [J.IsFiniteRelIndex K]
    (f : G → V) (g : G → W)
    (hleft : ∀ γ ∈ Γ, ∀ x, ⟪e (f (γ * x)), g (γ * x)⟫_𝕜 = ⟪e (f x), g x⟫_𝕜)
    (hright : J ≤ rightTranslationStabilizer (fun x ↦ ⟪e (f x), g x⟫_𝕜))
    (v : V) (w : W) :
    (J.relIndex K : 𝕜) * Module.finrank 𝕜 V *
        classIntegral Γ K (fun x ↦ ∫ h,
          ⟪ρ h w, g x⟫_𝕜 * (starRingEnd 𝕜) ⟪π h v, f x⟫_𝕜 ∂haarProb H) =
      ⟪w, e v⟫_𝕜 * doubleCosetClassSum Γ J (fun x ↦ ⟪e (f x), g x⟫_𝕜) := by
  by_cases hd : Module.finrank 𝕜 V = 0
  · simp [hd, finrank_zero_iff_forall_zero.mp hd v]
  have hd' : (Module.finrank 𝕜 V : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hd
  let c : 𝕜 := (Module.finrank 𝕜 V : 𝕜)⁻¹ * ⟪w, e v⟫_𝕜
  have hSchur : (fun x ↦ ∫ h,
        ⟪ρ h w, g x⟫_𝕜 * (starRingEnd 𝕜) ⟪π h v, f x⟫_𝕜 ∂haarProb H) =
      c • (fun x ↦ ⟪e (f x), g x⟫_𝕜) := by
    funext x
    rw [← π.inner_matrixCoeffLp hπ ρ hρ]
    simp only [Pi.smul_apply, smul_eq_mul, c, mul_assoc]
    rw [← π.schur_orthogonality_branching hπ ρ hρ hunitary e he hmul v (f x) w (g x),
      inv_mul_cancel_left₀ hd']
  have hsum : (J.relIndex K : 𝕜) * classIntegral Γ K (c • (fun x ↦ ⟪e (f x), g x⟫_𝕜)) =
      c * doubleCosetClassSum Γ J (fun x ↦ ⟪e (f x), g x⟫_𝕜) := by
    simpa only [smul_eq_mul] using relIndex_smul_classIntegral_smul c hleft hJK hright
  rw [hSchur, mul_comm (J.relIndex K : 𝕜), mul_assoc, hsum]
  simp only [c, mul_assoc, mul_inv_cancel_left₀ hd']

end ContRepresentation
