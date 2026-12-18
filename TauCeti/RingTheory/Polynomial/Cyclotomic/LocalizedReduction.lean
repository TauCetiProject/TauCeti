/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.LocalizedReduction
public import TauCeti.RingTheory.Polynomial.Cyclotomic.HabiroComplete
import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Localized reductions detect isomorphisms of Habiro-complete objects

In the tensor comparison for Habiro descent one only controls the reduction modulo
`X ^ m - 1` after inverting `X ^ d - 1` for all proper divisors `d` of `m`. These tests
still detect vanishing and isomorphisms among Habiro-complete objects.

The test `DerivedCategory.HasZeroLocalizedReduction` asks that multiplication by
`X ^ m - 1` become invertible after localization. By
`DerivedCategory.hasZeroLocalizedReduction_iff`, this is equivalent to vanishing of
the localized cohomology in every degree of any cone of that multiplication map.
Induction on the order removes the localizations even without completeness.
Completeness enters only to detect zero from the unlocalized tests.

## References

* Ferdinand Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2,
  Lemma 3.46 and Appendix B.
-/

public section

open CategoryTheory Limits DerivedCategory Polynomial Pretriangulated

universe w u v

namespace TauCeti

variable {R : Type u} [CommRing R]

/-- The localized tests through the divisors of `m` suffice to invert `X ^ m - 1` on
`M`, without any completeness or boundedness hypothesis. -/
theorem isIso_X_pow_sub_one_smul_of_hasZeroLocalizedReduction
    [Small.{v} R[X]] [HasDerivedCategory.{w} (ModuleCat.{v} R[X])]
    {M : DerivedCategory (ModuleCat.{v} R[X])} {m : ℕ}
    (h : ∀ d, d ∣ m →
      HasZeroLocalizedReduction M (xPowSubOneProperDivisorSubmonoid R d) (X ^ d - 1)) :
    IsIso ((X ^ m - 1 : R[X]) • 𝟙 M) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    refine isIso_smul_id_of_hasZeroLocalizedReduction ?_ (h m (dvd_refl m))
    have units : xPowSubOneProperDivisorSubmonoid R m ≤
        (IsUnit.submonoid (End M)).comap (algebraMap R[X] (End M)) := by
      refine (xPowSubOneProperDivisorSubmonoid_le_iff R).mpr fun d hd ↦ ?_
      obtain ⟨hdm, hlt⟩ := Nat.mem_properDivisors.mp hd
      rw [Submonoid.mem_comap, IsUnit.mem_submonoid_iff, End.isUnit_algebraMap_iff_isIso]
      exact ih d hlt fun a ha ↦ h a (ha.trans hdm)
    intro s hs
    exact (End.isUnit_algebraMap_iff_isIso s).mp (units hs)

variable [HasDerivedCategory.{w} (ModuleCat.{u} R[X])]
  {M : DerivedCategory (ModuleCat.{u} R[X])}

/-- Localized reductions at all positive orders detect vanishing of a Habiro-complete
object. The order-one test inverts no factors. -/
theorem isZero_of_habiroComplete_of_hasZeroLocalizedReduction (hM : habiroComplete R M)
    (h : ∀ m, 0 < m →
      HasZeroLocalizedReduction M (xPowSubOneProperDivisorSubmonoid R m) (X ^ m - 1)) :
    IsZero M := by
  refine isZero_of_habiroComplete_of_isIso_cyclotomic_smul hM fun d hd ↦ ?_
  have e := isIso_X_pow_sub_one_smul_of_hasZeroLocalizedReduction (M := M) (m := d)
    fun a ha ↦ h a (Nat.pos_of_dvd_of_pos ha hd)
  obtain ⟨b, hb⟩ := cyclotomic.dvd_X_pow_sub_one d R
  rw [← End.isUnit_algebraMap_iff_isIso, hb, map_mul] at e
  rw [← End.isUnit_algebraMap_iff_isIso]
  exact ((Algebra.commute_algebraMap_left _ _).isUnit_mul_iff.mp e).1

/-- A map of Habiro-complete objects is an isomorphism if its cone has zero localized
reduction at every positive order. -/
theorem isIso_of_habiroComplete_of_hasZeroLocalizedReduction
    {N K : DerivedCategory (ModuleCat.{u} R[X])}
    (hM : habiroComplete R M) (hN : habiroComplete R N) {f : M ⟶ N} {g : N ⟶ K}
    {k : K ⟶ M⟦(1 : ℤ)⟧} (hT : Triangle.mk f g k ∈ distTriang _)
    (h : ∀ m, 0 < m →
      HasZeroLocalizedReduction K (xPowSubOneProperDivisorSubmonoid R m) (X ^ m - 1)) : IsIso f :=
  (Triangle.isZero₃_iff_isIso₁ _ hT).mp
    (isZero_of_habiroComplete_of_hasZeroLocalizedReduction
      (habiroComplete_of_distTriang₃ _ hT hM hN) h)

end TauCeti
