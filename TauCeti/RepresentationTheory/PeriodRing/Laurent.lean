/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Character
public import TauCeti.RepresentationTheory.PeriodRing.Simple
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Laurent period rings

For a field with monoid action and a character with invariant values, vanishing of the
invariants of every nonzero twist suffices for regularity of the Laurent period ring.
In particular its invariant fractions are already invariant scalars.
-/

public section

open LaurentPolynomial

namespace TauCeti.IsRegularPeriodRing

/-- The Laurent period ring for a character with no nonzero invariant vectors in
nonzero weights is regular over the field of invariant coefficients. -/
theorem of_characterAction (F E : Type*) [Field F] [Field E]
    {G K : Type*} [Monoid G] [Field K] [MulSemiringAction G K]
    [Algebra F K[T;T⁻¹]] [Algebra E K]
    (χ : G →* Kˣ) (hχ : ∀ g h : G, g • (χ h : K) = (χ h : K))
    (hfix : MulAction.fixedPoints G K ⊆ Set.range (algebraMap E K))
    (hvan : ∀ n : ℤ, n ≠ 0 → ∀ a : K,
      (∀ g : G, (χ g : K) ^ n * (g • a) = a) → a = 0) :
    letI := χ.laurentCharacterAction hχ
    IsRegularPeriodRing F E G K[T;T⁻¹] := by
  let A := χ.laurentCharacterAction hχ
  let _ := A.toMulAction
  let _ := A.toSMul
  have he := χ.laurentCharacterAction_fixedPoints hχ (by simpa using hvan)
  have : IsLeftCancelSMul G K[T;T⁻¹] := by
    constructor
    intro g f k h
    have act (p : K[T;T⁻¹]) : g • p = rescaleEquiv (χ g)
        (AddMonoidAlgebra.mapRingHom ℤ (MulSemiringAction.toRingHom G K g) p) := by
      apply LaurentPolynomial.ext_iff.mpr
      intro n
      simp [χ.laurentCharacterAction_coeff, coeff_rescale, AddMonoidAlgebra.coeff_mapRingHom]
    rw [act, act] at h
    exact AddMonoidAlgebra.mapRingHom_injective (M := ℤ)
      (MulSemiringAction.toRingHom G K g).injective ((rescaleEquiv (χ g)).injective h)
  apply of_stable_ideals
  · intro I hI
    apply χ.laurentCharacterAction_eq_top_of_stable hχ I hI
    rw [he]
    exact Set.image_subset_range _ _
  · rw [he]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨e, rfl⟩ := hfix ha
    exact ⟨e, by rw [IsScalarTower.algebraMap_apply E K, C_eq_algebraMap]⟩

end TauCeti.IsRegularPeriodRing
