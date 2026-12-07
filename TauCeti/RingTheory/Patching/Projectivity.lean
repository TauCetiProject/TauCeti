/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.FiniteProjective
import TauCeti.RingTheory.FittingIdeal.Projective.Basic
import TauCeti.RingTheory.Patching.Ideals

/-!
# Projectivity of sections over an exact square

Finite projective patching data have projective sections when the corner spectra cover all
maximal ideals of the base. The proof descends idempotent generators of Fitting ideals through
the exact square; no flatness of either corner map is needed.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 1.3.9(b).
-/

public section

open TensorProduct

namespace TauCeti
namespace ExactSquare

universe u

variable {R R₁ R₂ L : Type u} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing L]
  [Algebra R R₁] [Algebra R R₂] [Algebra R₁ L] [Algebra R₂ L]
  [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]

/-- Projectivity of a finitely presented module is detected by its two scalar extensions over
an exact square whose corner spectra cover all maximal ideals of the base. -/
theorem projective_of_baseChange (h : ExactSquare R R₁ R₂ L)
    (hcover : ∀ m : Ideal R, m.IsMaximal →
      (∃ p : Ideal R₁, p.IsPrime ∧ p.comap (algebraMap R R₁) = m) ∨
      (∃ p : Ideal R₂, p.IsPrime ∧ p.comap (algebraMap R R₂) = m))
    (M : Type u) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]
    [Module.Projective R₁ (R₁ ⊗[R] M)] [Module.Projective R₂ (R₂ ⊗[R] M)] :
    Module.Projective R M := by
  apply projective_iff_forall_isIdempotentElem_fittingIdeal.mpr
  intro k
  apply h.isIdempotentElem_ideal_of_map hcover _ (fittingIdeal_fg k)
  · rw [← fittingIdeal_baseChange]
    exact projective_iff_forall_isIdempotentElem_fittingIdeal.mp inferInstance k
  · rw [← fittingIdeal_baseChange]
    exact projective_iff_forall_isIdempotentElem_fittingIdeal.mp inferInstance k

/-- **Kedlaya–Liu, Lemma 1.3.9(b)**: under universal comparison surjectivity and maximal-ideal
covering, the sections of a finite projective patching datum are projective over the base. -/
theorem projective_sections (h : ExactSquare R R₁ R₂ L)
    (hs : UniversalPatching R R₁ R₂ L)
    (hcover : ∀ m : Ideal R, m.IsMaximal →
      (∃ p : Ideal R₁, p.IsPrime ∧ p.comap (algebraMap R R₁) = m) ∨
      (∃ p : Ideal R₂, p.IsPrime ∧ p.comap (algebraMap R R₂) = m))
    (D : PatchingData R R₁ R₂ L)
    [Module.Finite R₁ D.left] [Module.Projective R₁ D.left]
    [Module.Finite R₂ D.right] [Module.Projective R₂ D.right] :
    Module.Projective R D.sections := by
  have := h.finitePresentation_sections (D := D) hs
  have := Module.Projective.of_equiv
    (LinearEquiv.ofBijective D.compareLeft (h.bijective_compareLeft hs)).symm
  have := Module.Projective.of_equiv
    (LinearEquiv.ofBijective D.compareRight (h.bijective_compareRight hs)).symm
  exact h.projective_of_baseChange hcover D.sections

end ExactSquare
end TauCeti
