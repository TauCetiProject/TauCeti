/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Smooth.Field

/-!
# Generic smoothness of finitely presented domains

Let `R → A` be an injective ring map of finite presentation between domains, and suppose that the
fraction field of `R` is perfect. Then `A[1/a]` is smooth over `R` for some nonzero `a : A`. Indeed
`Frac A` is formally smooth over the perfect field `Frac R`, which is a localization of `R`, so `A`
is smooth over `R` at the zero ideal, and the smooth locus is open.

In particular a domain of characteristic zero that is finitely generated as a ring becomes smooth
over `ℤ` after inverting one nonzero element. This is used to spread a variety in characteristic
zero out to a family over a base smooth over `ℤ`.

Perfectness is needed: for `R = 𝔽_p[t]` and `A = 𝔽_p[t^(1/p)]`, the module of differentials of
`A[1/a]` over `R` is free of rank one for every nonzero `a`, whereas the relative dimension is zero.

## Main results

* `TauCeti.exists_ne_zero_smooth_localizationAway`: generic smoothness over a domain with perfect
  fraction field.
* `TauCeti.exists_ne_zero_smooth_int_localizationAway`: the case of finitely generated domains of
  characteristic zero over `ℤ`.

## References

* N. Katz, *Algebraic solutions of differential equations (p-curvature and the Hodge filtration)*,
  Invent. Math. 18 (1972), (5.0.1).
-/

public section

namespace TauCeti

open Algebra nonZeroDivisors

/-- **Generic smoothness.** If `A` is a domain of finite presentation over a domain `R ⊆ A` whose
fraction field is perfect, then `A[1/a]` is smooth over `R` for some nonzero `a`. -/
theorem exists_ne_zero_smooth_localizationAway (R A : Type*) [CommRing R] [IsDomain R]
    [PerfectField (FractionRing R)] [CommRing A] [IsDomain A] [Algebra R A] [FaithfulSMul R A]
    [FinitePresentation R A] : ∃ a : A, a ≠ 0 ∧ Smooth R (Localization.Away a) := by
  let L := Localization.AtPrime (⊥ : Ideal A)
  -- `L` is the fraction field of `A`.
  have : IsFractionRing A L := by
    rw [IsFractionRing, ← Ideal.primeCompl_bot]
    infer_instance
  let : Field L := IsFractionRing.toField A
  have : FaithfulSMul R L := .trans R A L
  let : Algebra (FractionRing R) L := FractionRing.liftAlgebra R L
  have : IsScalarTower R (FractionRing R) L := FractionRing.isScalarTower_liftAlgebra R L
  have : EssFiniteType A L := .of_isLocalization L A⁰
  have : EssFiniteType R L := .comp R A L
  have : EssFiniteType (FractionRing R) L := .of_comp R (FractionRing R) L
  -- `L` is formally smooth over the perfect field `Frac R`, hence over `R`.
  have : FormallySmooth R (FractionRing R) := .of_isLocalization R⁰
  have : IsSmoothAt R (⊥ : Ideal A) := FormallySmooth.comp R (FractionRing R) L
  obtain ⟨a, ha, h⟩ := IsSmoothAt.exists_notMem_smooth R (⊥ : Ideal A)
  exact ⟨a, by simpa using ha, h⟩

/-- A domain of characteristic zero that is finitely generated as a ring becomes smooth over `ℤ`
after inverting a nonzero element. -/
theorem exists_ne_zero_smooth_int_localizationAway (A : Type*) [CommRing A] [IsDomain A]
    [CharZero A] [FiniteType ℤ A] : ∃ a : A, a ≠ 0 ∧ Smooth ℤ (Localization.Away a) :=
  have : FinitePresentation ℤ A := FinitePresentation.of_finiteType.mp inferInstance
  exists_ne_zero_smooth_localizationAway ℤ A

end TauCeti
