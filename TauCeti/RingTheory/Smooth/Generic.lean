/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import TauCeti.RingTheory.Localization.GenericFinitePresentation
import TauCeti.RingTheory.Localization.TensorBaseChange
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import TauCeti.RingTheory.Smooth.Field
import TauCeti.RingTheory.Spectrum.Prime.BasicOpenCover
import TauCeti.RingTheory.Spectrum.Prime.TensorProduct
import TauCeti.RingTheory.Spectrum.Prime.Topology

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

For a smooth generic fibre only the localization matters: if `K` and `T` are the localizations of a
ring `R` and of a finitely presented `R`-algebra `A` at a submonoid `M` of `R`, and `T` is smooth
over `K`, then `A[1/r]` is smooth over `R` for some `r ∈ M`. If moreover `Spec T → Spec K` is
surjective, then `Spec A[1/r] → Spec R[1/r]` is surjective for some `r ∈ M`, since the image of a
smooth morphism is open. Applied to an algebra `A` over a domain `R` and the image in `A` of the
nonzero elements of `R`, this spreads out a smooth surjection `Spec B → Spec A` of schemes over `R`
from the generic fibres.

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
* `TauCeti.exists_mem_smooth_localizationAway_algebraMap`,
  `TauCeti.exists_mem_forall_smooth_and_faithfullyFlat_tensorProduct`: smoothness, and smoothness
  together with surjectivity, spread out from the localization of the base at a submonoid.
* `TauCeti.exists_ne_zero_smooth_localizationAway_algebraMap`: a finite-type algebra over a domain
  with smooth generic fibre, not necessarily a domain itself, is smooth over a nonempty principal
  open subset of the base.
* `TauCeti.exists_ne_zero_forall_smooth_tensorProduct`: the same for all base changes inverting a
  suitable nonzero element of the base.
* `AlgHom.exists_ne_zero_forall_smooth_and_faithfullyFlat_lTensor`: a homomorphism of algebras over
  a domain that is smooth and surjective on the generic fibres is so after inverting one nonzero
  element of the base.

## References

* N. Katz, *Algebraic solutions of differential equations (p-curvature and the Hodge filtration)*,
  Invent. Math. 18 (1972), (5.0.1).
-/

public section

namespace TauCeti

universe w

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

section Submonoid

/-! ### Localizations of the base at a submonoid

In this section `K` and `T` are the localizations of the ring `R` and of the `R`-algebra `A` at a
submonoid `M` of `R`, so that `T` is the base change `K ⊗[R] A`. -/

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (M : Submonoid R) (K T : Type*)
  [CommRing K] [Algebra R K] [IsLocalization M K] [CommRing T] [Algebra A T] [Algebra K T]
  [Algebra R T] [IsScalarTower R A T] [IsScalarTower R K T]
  [IsLocalization (algebraMapSubmonoid A M) T] [FormallySmooth K T]

include K T

/-- Let `K` and `T` be the localizations of `R` and of an `R`-algebra `A` at a submonoid `M` of `R`.
If `T` is formally smooth over `K`, then `A` is smooth over `R` at every prime ideal that contains
no image of an element of `M`, that is, at the points of `Spec T`. For the nonzerodivisors `M` of
`R` these are the points of the generic fibre. -/
theorem mem_smoothLocus_of_disjoint_algebraMapSubmonoid (p : PrimeSpectrum A)
    (hp : Disjoint (algebraMapSubmonoid A M : Set A) p.asIdeal) :
    p ∈ smoothLocus R A := by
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

variable [FinitePresentation R A]

/-- **Smoothness spreads out from a localization of the base.** Let `A` be a finitely presented
`R`-algebra, and let `K` and `T` be the localizations of `R` and `A` at a submonoid `M` of `R`. If
`T` is formally smooth over `K`, then `A[1/r]` is smooth over `R` for some `r ∈ M`. -/
theorem exists_mem_smooth_localizationAway_algebraMap :
    ∃ r ∈ M, Smooth R (Localization.Away (algebraMap R A r)) := by
  obtain ⟨_, ⟨r, hr, rfl⟩, h⟩ := PrimeSpectrum.exists_mem_basicOpen_subset (algebraMapSubmonoid A M)
    isOpen_smoothLocus (mem_smoothLocus_of_disjoint_algebraMapSubmonoid (R := R) M K T)
  exact ⟨r, hr, basicOpen_subset_smoothLocus_iff_smooth.mp h⟩

/-- **Smooth surjections spread out from a localization of the base.** Let `A` be a finitely
presented `R`-algebra, and let `K` and `T` be the localizations of `R` and `A` at a submonoid `M` of
`R`. If `T` is formally smooth and faithfully flat over `K`, then for some `r ∈ M` the base change
`B ⊗[R] A` is smooth and faithfully flat over every `R`-algebra `B` in which `r` is a unit. -/
theorem exists_mem_forall_smooth_and_faithfullyFlat_tensorProduct [Module.FaithfullyFlat K T] :
    ∃ r ∈ M, ∀ (B : Type w) [CommRing B] [Algebra R B], IsUnit (algebraMap R B r) →
      Smooth B (B ⊗[R] A) ∧ Module.FaithfullyFlat B (B ⊗[R] A) := by
  obtain ⟨r, hr, _⟩ := exists_mem_smooth_localizationAway_algebraMap (A := A) M K T
  let A' := Localization.Away (algebraMap R A r)
  have : Module.Flat R A' := Smooth.flat R A'
  -- The image of `Spec A' → Spec R` is open, and it contains the points of `Spec K`.
  obtain ⟨s, hs, h⟩ := PrimeSpectrum.exists_mem_basicOpen_subset M
    (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
      (R := R) (S := A')).isOpen_range fun p hp ↦ by
    obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R K)) := by
      rwa [PrimeSpectrum.localization_comap_range K M]
    obtain ⟨q, rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := K) (B := T) q
    -- The map `A → T` factors through `A'`, as `r` is a unit in `T`.
    have hu : IsUnit (algebraMap A T (algebraMap R A r)) :=
      IsLocalization.map_units T (⟨_, r, hr, rfl⟩ : algebraMapSubmonoid A M)
    refine ⟨q.comap (IsLocalization.Away.lift (algebraMap R A r) hu), ?_⟩
    rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply,
      IsScalarTower.algebraMap_eq R A A', ← RingHom.comp_assoc, IsLocalization.Away.lift_comp,
      ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  refine ⟨r * s, mul_mem hr hs, fun B _ _ hu ↦ ?_⟩
  rw [map_mul, IsUnit.mul_iff] at hu
  let e := IsLocalization.Away.tensorProductEquivOfIsUnit B A hu.1 A'
  have : Module.Flat B (B ⊗[R] A) := .of_linearEquiv e.symm.toLinearEquiv
  refine ⟨.of_equiv e, .of_comap_surjective fun q ↦ ?_⟩
  rw [← Set.mem_range, PrimeSpectrum.range_comap_algebraMap_tensorProduct]
  obtain ⟨p, hp⟩ := h ((PrimeSpectrum.range_comap_subset_basicOpen_iff _ _).mpr hu.2 ⟨q, rfl⟩)
  refine ⟨p.comap (algebraMap A A'), ?_⟩
  rw [← hp, IsScalarTower.algebraMap_eq R A A', PrimeSpectrum.comap_comp_apply]

end Submonoid

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- **Smoothness spreads out from the generic fibre.** Let `A` be an algebra of finite type over a
domain `R` with fraction field `K`. If the generic fibre `K ⊗[R] A` is formally smooth over `K`,
then `A[1/r]` is smooth over `R` for some nonzero `r : R`. -/
theorem exists_ne_zero_smooth_localizationAway_algebraMap (R A K : Type*) [CommRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CommRing A] [Algebra R A] [FiniteType R A]
    [FormallySmooth K (K ⊗[R] A)] :
    ∃ r : R, r ≠ 0 ∧ Smooth R (Localization.Away (algebraMap R A r)) := by
  have : IsDomain R := (IsFractionRing.injective R K).isDomain
  obtain ⟨r, hr, _⟩ := exists_finitePresentation_away_of_finiteType (R := R) (S := A)
  let B := Localization.Away (algebraMap R A r)
  have : FormallySmooth K (K ⊗[R] B) := .of_equiv
    (IsLocalization.Away.tensorProductEquivOfIsUnit K A (r := r) (by simpa using hr) B).symm
  obtain ⟨s, hs, _⟩ := exists_mem_smooth_localizationAway_algebraMap (A := B) (nonZeroDivisors R)
    K (K ⊗[R] B)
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
theorem exists_ne_zero_forall_smooth_tensorProduct (R A K : Type*) [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [CommRing A] [Algebra R A] [FiniteType R A]
    [FormallySmooth K (K ⊗[R] A)] :
    ∃ r : R, r ≠ 0 ∧ ∀ (B : Type w) [CommRing B] [Algebra R B],
      IsUnit (algebraMap R B r) → Smooth B (B ⊗[R] A) := by
  obtain ⟨r, hr, _⟩ := exists_ne_zero_smooth_localizationAway_algebraMap R A K
  exact ⟨r, hr, fun B _ _ hu ↦ .of_equiv
    (IsLocalization.Away.tensorProductEquivOfIsUnit B A hu (Localization.Away (algebraMap R A r)))⟩

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Smooth surjections spread out from the generic fibre, for a homomorphism to a finitely presented
algebra. -/
private theorem exists_ne_zero_forall_smooth_and_faithfullyFlat_lTensor_of_finitePresentation
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [FiniteType R A] [FinitePresentation R B] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (f : A →ₐ[R] B)
    (hs : (Algebra.TensorProduct.lTensor (S := K) K f).toRingHom.Smooth)
    (hf : (Algebra.TensorProduct.lTensor (S := K) K f).toRingHom.FaithfullyFlat) :
    ∃ r : R, r ≠ 0 ∧ ∀ (S : Type w) [CommRing S] [Algebra R S], IsUnit (algebraMap R S r) →
      (Algebra.TensorProduct.lTensor (S := S) S f).toRingHom.Smooth ∧
        (Algebra.TensorProduct.lTensor (S := S) S f).toRingHom.FaithfullyFlat := by
  have : IsDomain R := (IsFractionRing.injective R K).isDomain
  algebraize [f.toRingHom, (Algebra.TensorProduct.lTensor (S := K) K f).toRingHom]
  have : FinitePresentation A B := .of_restrict_scalars_finitePresentation R A B
  let : Algebra A (K ⊗[R] B) := ((algebraMap B (K ⊗[R] B)).comp f.toRingHom).toAlgebra
  have : IsScalarTower A B (K ⊗[R] B) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A (K ⊗[R] A) (K ⊗[R] B) := .of_algebraMap_eq fun a ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have : IsLocalization (algebraMapSubmonoid B (algebraMapSubmonoid A (nonZeroDivisors R)))
      (K ⊗[R] B) := by
    rw [algebraMapSubmonoid_map_map]
    infer_instance
  -- Over `A`, the generic fibres are the localizations at the nonzero elements of `R`.
  obtain ⟨_, ⟨r, hr, rfl⟩, h⟩ := exists_mem_forall_smooth_and_faithfullyFlat_tensorProduct (A := B)
    (algebraMapSubmonoid A (nonZeroDivisors R)) (K ⊗[R] A) (K ⊗[R] B)
  refine ⟨r, nonZeroDivisors.ne_zero hr, fun S _ _ hS ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := h (S ⊗[R] A) <| by
    rw [← IsScalarTower.algebraMap_apply R A, IsScalarTower.algebraMap_apply R S]
    exact hS.map _
  algebraize [(Algebra.TensorProduct.lTensor (S := S) S f).toRingHom]
  let e : S ⊗[R] B ≃ₐ[S ⊗[R] A] (S ⊗[R] A) ⊗[A] B := .ofCommutes
      (Algebra.IsPushout.cancelBaseChangeAlg ..).symm.toRingEquiv
    fun x ↦ congr($(Algebra.IsPushout.cancelBaseChange_symm_comp_lTensor R A B S) x)
  exact ⟨.of_equiv e.symm, .of_linearEquiv _ _ e.toLinearEquiv⟩

/-- If `r : R` is a unit in `S` and `B' = B[1/r]`, then a homomorphism `A → B` and its composition
with `B → B'` have the same base change to `S`, up to the isomorphism `S ⊗[R] B' ≃ S ⊗[R] B`. -/
private theorem lTensor_toAlgHom_comp {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A]
    [CommRing B] [Algebra R S] [Algebra R A] [Algebra R B] {r : R} (B' : Type*) [CommRing B']
    [Algebra R B'] [Algebra B B'] [IsScalarTower R B B']
    [IsLocalization.Away (algebraMap R B r) B'] (f : A →ₐ[R] B) (hr : IsUnit (algebraMap R S r)) :
    (Algebra.TensorProduct.lTensor (S := S) S ((IsScalarTower.toAlgHom R B B').comp f)).toRingHom =
      ((IsLocalization.Away.tensorProductEquivOfIsUnit S B hr B').symm :
        S ⊗[R] B →+* S ⊗[R] B').comp (Algebra.TensorProduct.lTensor (S := S) S f).toRingHom := by
  ext <;> simp

/-- **Smooth surjections spread out from the generic fibre.** Let `f : A → B` be a homomorphism of
algebras of finite type over a domain `R` with fraction field `K`. If `f` is smooth and faithfully
flat on the generic fibres, then there is a nonzero `r : R` such that the base change of `f` to
every `R`-algebra `S` in which `r` is a unit is smooth and faithfully flat. -/
theorem _root_.AlgHom.exists_ne_zero_forall_smooth_and_faithfullyFlat_lTensor {R A B : Type*}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [FiniteType R A] [FiniteType R B] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (f : A →ₐ[R] B)
    (hs : (Algebra.TensorProduct.lTensor (S := K) K f).toRingHom.Smooth)
    (hf : (Algebra.TensorProduct.lTensor (S := K) K f).toRingHom.FaithfullyFlat) :
    ∃ r : R, r ≠ 0 ∧ ∀ (S : Type w) [CommRing S] [Algebra R S], IsUnit (algebraMap R S r) →
      (Algebra.TensorProduct.lTensor (S := S) S f).toRingHom.Smooth ∧
        (Algebra.TensorProduct.lTensor (S := S) S f).toRingHom.FaithfullyFlat := by
  have : IsDomain R := (IsFractionRing.injective R K).isDomain
  -- Replace `B` by `B' = B[1/s]`, which is finitely presented and has the same base changes.
  obtain ⟨s, hs0, _⟩ := exists_finitePresentation_away_of_finiteType (R := R) (S := B)
  let B' := Localization.Away (algebraMap R B s)
  have hK : IsUnit (algebraMap R K s) := by simpa using hs0
  let e := IsLocalization.Away.tensorProductEquivOfIsUnit K B hK B'
  obtain ⟨r, hr, h⟩ := exists_ne_zero_forall_smooth_and_faithfullyFlat_lTensor_of_finitePresentation
    K ((IsScalarTower.toAlgHom R B B').comp f)
    (by
      rw [lTensor_toAlgHom_comp B' f hK]
      exact hs.comp (.of_bijective e.symm.bijective))
    (by
      rw [lTensor_toAlgHom_comp B' f hK]
      exact .comp hf (.of_bijective e.symm.bijective))
  refine ⟨r * s, mul_ne_zero hr hs0, fun S _ _ hS ↦ ?_⟩
  rw [map_mul, IsUnit.mul_iff] at hS
  obtain ⟨h₁, h₂⟩ := h S hS.1
  let e := IsLocalization.Away.tensorProductEquivOfIsUnit S B hS.2 B'
  have he : (Algebra.TensorProduct.lTensor (S := S) S f).toRingHom =
      (e : S ⊗[R] B' →+* S ⊗[R] B).comp (Algebra.TensorProduct.lTensor (S := S) S
        ((IsScalarTower.toAlgHom R B B').comp f)).toRingHom := by
    rw [lTensor_toAlgHom_comp B' f hS.2]
    exact RingHom.ext fun x ↦ (e.apply_symm_apply _).symm
  rw [he]
  exact ⟨h₁.comp (.of_bijective e.bijective), .comp h₂ (.of_bijective e.bijective)⟩

end TauCeti
