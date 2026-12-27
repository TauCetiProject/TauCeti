/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Smooth.Locus
import TauCeti.RingTheory.Localization.GenericFinitePresentation
import TauCeti.RingTheory.Smooth.Field

/-!
# Generic smoothness of finite-type domains

If `A` is a domain of finite presentation over `R` whose fraction field is formally smooth over `R`,
then `A` is smooth over `R` at the zero ideal and hence `A[1/a]` is smooth over `R` for some nonzero
`a : A`, because the smooth locus is open.

When `R → A` is an injective ring map of finite type between domains and the fraction field of `R`
is perfect, inverting one nonzero element of `R` makes `A` finitely presented over `R`, and `Frac A`
is formally smooth over the perfect field `Frac R` (and hence over `R`), so again `A[1/a]` is smooth
over `R` for some nonzero `a : A`. In particular, a domain of characteristic zero that is finitely
generated as a ring becomes smooth over `ℤ` after inverting one nonzero element. This is used to
spread a variety in characteristic zero out to a family over a base smooth over `ℤ`.

Perfectness of `Frac R` is sufficient and cannot simply be dropped: for `R = 𝔽_p[t]` and
`A = 𝔽_p[t^(1/p)]`, the module of differentials of `A[1/a]` over `R` is free of rank one for every
nonzero `a`, whereas the relative dimension is zero.

## Main results

* `TauCeti.exists_ne_zero_smooth_localizationAway_of_formallySmooth`: generic smoothness for a
  finitely presented domain whose fraction field is formally smooth over the base.
* `TauCeti.exists_ne_zero_smooth_localizationAway`: generic smoothness for a finite-type domain over
  a domain with perfect fraction field.
* `TauCeti.exists_ne_zero_smooth_int_localizationAway`: the case of finitely generated domains of
  characteristic zero over `ℤ`.

## References

* N. Katz, *Algebraic solutions of differential equations (p-curvature and the Hodge filtration)*,
  Invent. Math. 18 (1972), (5.0.1).
-/

public section

namespace TauCeti

open Algebra nonZeroDivisors

/-- If `A` is a domain of finite presentation over `R` whose fraction field is formally smooth over
`R`, then `A[1/a]` is smooth over `R` for some nonzero `a : A`. -/
theorem exists_ne_zero_smooth_localizationAway_of_formallySmooth (R A : Type*) [CommRing R]
    [CommRing A] [IsDomain A] [Algebra R A] [FinitePresentation R A]
    [FormallySmooth R (FractionRing A)] :
    ∃ a : A, a ≠ 0 ∧ Smooth R (Localization.Away a) := by
  let L := Localization.AtPrime (⊥ : Ideal A)
  have : IsFractionRing A L := by
    rw [IsFractionRing, ← Ideal.primeCompl_bot]
    infer_instance
  let e : FractionRing A ≃ₐ[R] L :=
    (IsLocalization.algEquiv A⁰ (FractionRing A) L).restrictScalars R
  have : IsSmoothAt R (⊥ : Ideal A) := FormallySmooth.of_equiv e
  obtain ⟨a, ha, h⟩ := IsSmoothAt.exists_notMem_smooth R (⊥ : Ideal A)
  exact ⟨a, by simpa using ha, h⟩

/-- **Generic smoothness.** If `A` is a domain of finite type over a domain `R ⊆ A` whose fraction
field is perfect, then `A[1/a]` is smooth over `R` for some nonzero `a`. -/
theorem exists_ne_zero_smooth_localizationAway (R A : Type*) [CommRing R] [IsDomain R]
    [PerfectField (FractionRing R)] [CommRing A] [IsDomain A] [Algebra R A] [FaithfulSMul R A]
    [FiniteType R A] : ∃ a : A, a ≠ 0 ∧ Smooth R (Localization.Away a) := by
  obtain ⟨r, hr, _⟩ := exists_finitePresentation_away_of_finiteType (R := R) (S := A)
  let rA : A := algebraMap R A r
  have hrA : rA ≠ 0 := by simpa [rA] using (FaithfulSMul.algebraMap_injective R A).ne hr
  let B := Localization.Away rA
  have hle : Submonoid.powers rA ≤ A⁰ :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hrA)
  have : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hle
  have : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective A B).mpr (IsLocalization.injective B hle)
  have : FaithfulSMul R B := .trans R A B
  let L := FractionRing B
  have : FaithfulSMul R L := .trans R B L
  let : Algebra (FractionRing R) L := FractionRing.liftAlgebra R L
  have : IsScalarTower R (FractionRing R) L := FractionRing.isScalarTower_liftAlgebra R L
  have : FormallySmooth R (FractionRing R) := .of_isLocalization R⁰
  have : FormallySmooth R L := FormallySmooth.comp R (FractionRing R) L
  obtain ⟨b, hb, _⟩ := exists_ne_zero_smooth_localizationAway_of_formallySmooth R B
  obtain ⟨⟨a, s⟩, hab⟩ := IsLocalization.surj (.powers rA) b
  have hu : IsUnit (algebraMap A B s) := IsLocalization.map_units B s
  have ha : a ≠ 0 := by
    intro h0
    apply hb
    exact hu.mul_left_eq_zero.mp (by simpa [h0] using hab)
  have hassoc : Associated (algebraMap A B a) b :=
    ⟨hu.unit⁻¹, by rw [← hab, mul_assoc]; simp⟩
  have : IsLocalization.Away (rA * a) (Localization.Away b) :=
    IsLocalization.Away.mul_of_associated rA a b hassoc
  let e : Localization.Away b ≃ₐ[R] Localization.Away (rA * a) :=
    (IsLocalization.algEquiv (.powers (rA * a)) (Localization.Away b)
      (Localization.Away (rA * a))).restrictScalars R
  exact ⟨rA * a, mul_ne_zero hrA ha, Smooth.of_equiv e⟩

/-- A domain of characteristic zero that is finitely generated as a ring becomes smooth over `ℤ`
after inverting a nonzero element. -/
theorem exists_ne_zero_smooth_int_localizationAway (A : Type*) [CommRing A] [IsDomain A]
    [CharZero A] [FiniteType ℤ A] : ∃ a : A, a ≠ 0 ∧ Smooth ℤ (Localization.Away a) :=
  exists_ne_zero_smooth_localizationAway ℤ A

end TauCeti
