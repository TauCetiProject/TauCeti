/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.RingTheory.Localization.GenericFinitePresentation
import TauCeti.RingTheory.Smooth.Field

/-!
# Generic smoothness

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

The algebra need not be a domain if smoothness of the whole generic fibre is known. Let `K` be the
fraction field of a domain `R`, and let `A` be an `R`-algebra of finite type whose generic fibre
`K ⊗[R] A` is formally smooth over `K`. Then `A` is smooth over `R` at the points of the generic
fibre, and `A[1/r]` is smooth over `R` for some nonzero `r : R`. Hence `B ⊗[R] A` is smooth over
every `R`-algebra `B` in which `r` is a unit.

## Main results

* `TauCeti.exists_ne_zero_smooth_localizationAway_of_formallySmooth`: generic smoothness for a
  finitely presented domain whose fraction field is formally smooth over the base.
* `TauCeti.exists_ne_zero_smooth_localizationAway`: generic smoothness for a finite-type domain over
  a domain with perfect fraction field.
* `TauCeti.exists_ne_zero_smooth_int_localizationAway`: the case of finitely generated domains of
  characteristic zero over `ℤ`.
* `TauCeti.mem_smoothLocus_of_disjoint_algebraMapSubmonoid`: an algebra whose base change to a
  localization of the base, for instance its generic fibre, is formally smooth is smooth at the
  points of that base change.
* `TauCeti.exists_ne_zero_smooth_localizationAway_algebraMap`: a finite-type algebra over a domain
  with smooth generic fibre, not necessarily a domain itself, is smooth over a nonempty principal
  open subset of the base.
* `TauCeti.exists_ne_zero_forall_smooth_tensorProduct`: the same for all base changes inverting a
  suitable nonzero element of the base.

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
  have hle : Submonoid.powers rA ≤ A⁰ := powers_le_nonZeroDivisors_of_noZeroDivisors hrA
  have : IsDomain B := Localization.Away.isDomain hrA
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
  let a : A := (IsLocalization.Away.sec rA b).1
  have hassoc : Associated (algebraMap A B a) b := IsLocalization.Away.associated_sec_fst rA b
  have ha : a ≠ 0 :=
    (FaithfulSMul.algebraMap_eq_zero_iff A B).not.mp (hassoc.ne_zero_iff.mpr hb)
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

open TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Let `K` be the localization of `R` at a submonoid `M`. If the base change `K ⊗[R] A` of an
`R`-algebra `A` is formally smooth over `K`, then `A` is smooth over `R` at every prime ideal that
contains no image of an element of `M`, that is, at the points of `Spec (K ⊗[R] A)`. For the
nonzerodivisors `M` of `R` these are the points of the generic fibre. -/
theorem mem_smoothLocus_of_disjoint_algebraMapSubmonoid {R A : Type*} [CommRing R]
    (M : Submonoid R) (K : Type*) [CommRing K] [Algebra R K] [IsLocalization M K] [CommRing A]
    [Algebra R A] [FormallySmooth K (K ⊗[R] A)] (p : PrimeSpectrum A)
    (hp : Disjoint (algebraMapSubmonoid A M : Set A) p.asIdeal) :
    p ∈ smoothLocus R A := by
  let T := K ⊗[R] A
  obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A T)) := by
    rw [PrimeSpectrum.localization_comap_range T (algebraMapSubmonoid A M)]
    exact hp
  let Tq := Localization.AtPrime q.asIdeal
  have : FormallySmooth R K := .of_isLocalization M
  have : FormallySmooth T Tq := .of_isLocalization q.asIdeal.primeCompl
  have : FormallySmooth R T := .comp R K T
  have : FormallySmooth R Tq := .comp R T Tq
  have : IsLocalization.AtPrime Tq (PrimeSpectrum.comap (algebraMap A T) q).asIdeal :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (algebraMapSubmonoid A M) _ q.asIdeal
  exact .of_equiv ((IsLocalization.algEquiv
    (PrimeSpectrum.comap (algebraMap A T) q).asIdeal.primeCompl Tq
      (Localization.AtPrime _)).restrictScalars R)

/-- **Smoothness spreads out from the generic fibre.** Let `A` be an algebra of finite type over a
domain `R` with fraction field `K`. If the generic fibre `K ⊗[R] A` is formally smooth over `K`,
then `A[1/r]` is smooth over `R` for some nonzero `r : R`. -/
theorem exists_ne_zero_smooth_localizationAway_algebraMap (R A K : Type*) [CommRing R]
    [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing A] [Algebra R A]
    [FiniteType R A] [FormallySmooth K (K ⊗[R] A)] :
    ∃ r : R, r ≠ 0 ∧ Smooth R (Localization.Away (algebraMap R A r)) := by
  obtain ⟨r, hr, _⟩ := exists_finitePresentation_away_of_finiteType (R := R) (S := A)
  let B := Localization.Away (algebraMap R A r)
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp
    (isOpen_smoothLocus (R := R) (A := B)).isClosed_compl
  obtain ⟨_, ⟨s, hs, rfl⟩, hsI⟩ : ∃ s ∈ algebraMapSubmonoid B (nonZeroDivisors R), s ∈ I := by
    by_contra! H
    obtain ⟨p, hp, hIp, hdisj⟩ := Ideal.exists_le_prime_disjoint I _
      (Set.disjoint_left.mpr fun x hx hs ↦ H x hs hx)
    have hns : (⟨p, hp⟩ : PrimeSpectrum B) ∉ smoothLocus R B := by
      rw [← Set.mem_compl_iff, hI]
      exact (PrimeSpectrum.mem_zeroLocus _ _).mpr hIp
    refine hns ?_
    rw [← smoothLocus_comap_of_isLocalization (algebraMap R A r)]
    refine mem_smoothLocus_of_disjoint_algebraMapSubmonoid (nonZeroDivisors R) K _
      (Set.disjoint_left.mpr ?_)
    rintro _ ⟨s, hs, rfl⟩ hsp
    refine Set.disjoint_left.mp hdisj ?_ ⟨s, hs, rfl⟩
    simpa [← IsScalarTower.algebraMap_apply] using hsp
  have hsm : Smooth R (Localization.Away (algebraMap R B s)) := by
    rw [← basicOpen_subset_smoothLocus_iff_smooth, ← Set.compl_subset_compl, hI]
    exact fun p hp h ↦ h (hp hsI)
  refine ⟨r * s, mul_ne_zero hr (nonZeroDivisors.ne_zero hs), ?_⟩
  have : IsLocalization.Away (algebraMap R A (r * s)) (Localization.Away (algebraMap R B s)) := by
    rw [map_mul, mul_comm, IsScalarTower.algebraMap_apply R A B]
    exact IsLocalization.Away.mul B _ _ _
  exact .of_equiv ((IsLocalization.algEquiv (.powers (algebraMap R A (r * s)))
    (Localization.Away (algebraMap R B s)) (Localization.Away _)).restrictScalars R)

/-- **Smoothness spreads out from the generic fibre**, for base changes. Let `A` be an algebra of
finite type over a domain `R` with fraction field `K` such that `K ⊗[R] A` is formally smooth over
`K`. For some nonzero `r : R`, the base change `B ⊗[R] A` is smooth over every `R`-algebra `B` in
which `r` is a unit. -/
theorem exists_ne_zero_forall_smooth_tensorProduct (R A K : Type*) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CommRing A] [Algebra R A] [FiniteType R A]
    [FormallySmooth K (K ⊗[R] A)] :
    ∃ r : R, r ≠ 0 ∧ ∀ (B : Type*) [CommRing B] [Algebra R B],
      IsUnit (algebraMap R B r) → Smooth B (B ⊗[R] A) := by
  obtain ⟨r, hr, _⟩ := exists_ne_zero_smooth_localizationAway_algebraMap R A K
  refine ⟨r, hr, fun B _ _ hu ↦ ?_⟩
  let A' := Localization.Away (algebraMap R A r)
  have hu' : IsUnit ((1 : B) ⊗ₜ[R] algebraMap R A r) := by
    rw [← Algebra.TensorProduct.includeRight_apply, AlgHom.commutes,
      IsScalarTower.algebraMap_apply R B (B ⊗[R] A)]
    exact hu.map _
  -- Inverting `r` in `A` does not change the base change to `B`, where `r` is already a unit.
  let e : B ⊗[R] A' ≃ₐ[B] B ⊗[R] A :=
    (IsLocalization.Away.tensorProductEquivTMulRight R B (algebraMap R A r) A').trans
      ((IsLocalization.atUnit (B ⊗[R] A) (Localization.Away ((1 : B) ⊗ₜ[R] algebraMap R A r)) _
        hu').restrictScalars B).symm
  exact .of_equiv e

end TauCeti
