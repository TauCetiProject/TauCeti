/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Character
public import TauCeti.RepresentationTheory.PeriodRing.Simple

/-!
# Laurent period rings

For a field with group action and a character with invariant values, vanishing of the
invariants of every nonzero twist suffices for regularity of the Laurent period ring.
In particular its invariant fractions are already invariant scalars.
-/

public section

open LaurentPolynomial

namespace TauCeti.IsRegularPeriodRing

/-- The Laurent period ring for a character with no nonzero invariant vectors in
nonzero weights is regular over the field of invariant coefficients. -/
theorem of_characterAction (F E : Type*) [Field F] [Field E]
    {G K : Type*} [Group G] [Field K] [MulSemiringAction G K]
    [Algebra F K[T;T⁻¹]] [Algebra E K]
    (χ : G →* Kˣ) (hχ : ∀ g h : G, g • (χ h : K) = (χ h : K))
    (hfix : MulAction.fixedPoints G K ⊆ Set.range (algebraMap E K))
    (hvan : ∀ n : ℤ, n ≠ 0 → ∀ a : K,
      (∀ g : G, (χ g : K) ^ n * (g • a) = a) → a = 0) :
    letI := characterAction χ hχ
    IsRegularPeriodRing F E G K[T;T⁻¹] := by
  let A := characterAction χ hχ
  let _ := A.toMulAction
  let _ := A.toSMul
  have he := characterAction_fixedPoints χ hχ (by simpa using hvan)
  apply of_stable_ideals
  · intro I hI
    apply characterAction_eq_top_of_stable χ hχ I hI
    rw [he]
    exact Set.image_subset_range _ _
  · rw [he]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨e, rfl⟩ := hfix ha
    exact ⟨e, by rw [IsScalarTower.algebraMap_apply E K, C_eq_algebraMap]⟩

end TauCeti.IsRegularPeriodRing
