/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-!
# Rescaling maps on homogeneous localizations

Two graded maps that differ in degree `n` by a factor `cⁿ` induce the same map on
degree-zero homogeneous fractions, provided both maps send the denominators into
the chosen denominator monoid. Numerator and denominator have equal degree, so
the factors cancel. This is the local reason scalar matrices act trivially on
projective schemes, including over rings with nilpotents.
-/

public section

namespace HomogeneousLocalization

variable {A B σ τ : Type*} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- Degreewise rescaling does not change the induced map on homogeneous fractions.
The scalar need not be a unit: it suffices that both maps preserve the denominators. -/
theorem map_eq_of_rescaling (f g : 𝒜 →+*ᵍ ℬ) (c : B)
    (h : ∀ n, ∀ a ∈ 𝒜 n, g a = c ^ n * f a)
    {P : Submonoid A} {Q : Submonoid B}
    (hf : P ≤ Q.comap f) (hg : P ≤ Q.comap g) : map f hf = map g hg := by
  apply RingHom.ext
  intro z
  obtain ⟨a, rfl⟩ := mk_surjective z
  apply val_injective Q
  simp only [map_mk, val_mk]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp only [h a.deg a.num a.num.property, h a.deg a.den a.den.property]
  ring

end HomogeneousLocalization
