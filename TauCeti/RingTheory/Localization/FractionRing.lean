/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.LocalizationLocalization

import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination

/-!
# Fraction rings of a localization, the base ring, and fields

Let `S` be the localization of `R` at a submonoid `M`, and let `T` receive compatible algebra maps
from `R` and `S` (`IsScalarTower R S T`). This file compares total rings of fractions of `R` and
of `S`, one direction per theorem, and records a criterion for when a field is the fraction field
of a commutative ring via injectivity and field generation. It also shows that a ring homomorphism
from a commutative ring to a field extends to the fraction field exactly when it is injective.

## Main results

* `TauCeti.IsFractionRing.iff_injective_and_closure_range`: a field is the fraction field of
  a ring exactly when the algebra map is injective and its image generates the field.
* `TauCeti.IsFractionRing.of_isLocalization_of_isFractionRing`: for commutative rings and
  `M ≤ nonZeroDivisors R`, a total ring of fractions of `S` is one of `R`. The bound on `M` is a
  hypothesis here. The proof uses that `R → S` is injective, which needs commutative rings: in a
  commutative semiring a non-zero-divisor need not be cancellative, so localizing at
  non-zero-divisors need not be injective. This reduces a statement about the fraction field of a
  localization of a domain to the fraction field of the domain itself; the bound on `M` holds
  whenever a domain is localized to a nontrivial ring
  (`TauCeti.IsLocalization.le_nonZeroDivisors_of_nontrivial`, in
  `TauCeti.RingTheory.Localization.Defs`).
* `TauCeti.IsFractionRing.of_forall_maximalSpectrum`: if compatible localizations of a commutative
  ring at all its maximal ideals have the same total ring of fractions `T`, then `T` is also the
  total ring of fractions of the ring itself.
* `Submonoid.isFractionRing_of_isLocalization`: for commutative semirings and any `M`, a total
  ring of fractions of `R` is one of `S`. It needs no bound on `M`: `M ≤ nonZeroDivisors R`
  follows from the other hypotheses, since the elements of `M` become units in `T`. It
  generalizes Mathlib's `IsFractionRing.isFractionRing_of_isLocalization`, which is stated for
  commutative rings and takes that bound as a hypothesis.
* `TauCeti.IsFractionRing.surjective_smul_quotient_one`: a nonzero element of a domain acts
  surjectively on the quotient `K/R` of its fraction field, by division on representatives.
* `TauCeti.IsFractionRing.mem_span_singleton_of_forall_smul_eq_zero`: over a principal ideal
  domain `R`, if every scalar that kills `q : K/R` also kills `q'`, then `q'` is a multiple of `q`.
* `TauCeti.IsFractionRing.map_eq_algebraMap`: for a tower `A ⊆ B`, `K ⊆ L` of rings and fraction
  rings, the map of fraction rings induced by `A → B` is `algebraMap K L`.
* `IsFractionRing.exists_comp_algebraMap_eq_iff_injective`: a ring homomorphism from `A` to a field
  extends to the fraction field of `A` exactly when it is injective. The extension is Mathlib's
  `IsFractionRing.lift`, and it is unique by `IsFractionRing.ringHom_ext`.
* `IsFractionRing.quotientEquivOfRingEquiv`: a ring isomorphism `A ≃+* B` induces a semilinear
  equivalence `K ⧸ A ≃ L ⧸ B` of the quotients of the total rings of fractions.

The file also records how a ring isomorphism acts on fraction rings of quotients:

* `RingEquiv.fractionRingQuotientComap`: a ring isomorphism `f : A ≃+* B` identifies the fraction
  rings of `A ⧸ p.comap f` and `B ⧸ p`.
-/

public section

namespace TauCeti.IsFractionRing

/-- A field is the fraction field of a commutative ring exactly when the algebra map is
injective and its image generates the field. -/
theorem iff_injective_and_closure_range (R F : Type*) [CommRing R] [Field F] [Algebra R F] :
    IsFractionRing R F ↔
      Function.Injective (algebraMap R F) ∧ Subfield.closure (Set.range (algebraMap R F)) = ⊤ := by
  constructor
  · intro h
    exact ⟨IsFractionRing.injective R F, IsFractionRing.closure_range_algebraMap R F⟩
  · rintro ⟨hinj, hgen⟩
    let : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective R F).2 hinj
    apply IsFractionRing.of_field
    intro z
    have hz : z ∈ Subfield.closure (Set.range (algebraMap R F)) := hgen ▸ Subfield.mem_top z
    rw [Subfield.mem_closure_iff, ← (algebraMap R F).coe_range, Subring.closure_eq] at hz
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩ := hz
    exact ⟨a, b, hab.symm⟩

variable {R : Type*} [CommRing R] (M : Submonoid R) (S T : Type*) [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- If `S` is the localization of `R` at a submonoid `M` of non-zero-divisors, then a total ring of
fractions of `S` is a total ring of fractions of `R`. -/
theorem of_isLocalization_of_isFractionRing [IsLocalization M S] [IsFractionRing S T]
    (hM : M ≤ nonZeroDivisors R) : IsFractionRing R T := by
  -- `T` is the localization of `R` at the preimage of the non-zero-divisors of `S`, which are
  -- exactly the non-zero-divisors of `R`, since `R ⟶ S` is injective and localization maps
  -- non-zero-divisors to non-zero-divisors
  have := IsLocalization.localization_localization_isLocalization_of_has_all_units M
    (nonZeroDivisors S) T fun _ hx ↦ hx.mem_nonZeroDivisors
  rwa [le_antisymm (comap_nonZeroDivisors_le_of_injective (IsLocalization.injective S hM))
    (IsLocalization.nonZeroDivisors_le_comap M S)] at this

/-- Let `R` be a commutative ring, `S m` a localization of `R` at each maximal ideal `m`, and `T`
an `R`-algebra. If `T` is the total ring of fractions of every `S m`, compatibly with the
maps from `R`, then it is the total ring of fractions of `R`. -/
theorem of_forall_maximalSpectrum {R : Type*} [CommRing R] (S : MaximalSpectrum R → Type*)
    (T : Type*) [∀ m, CommRing (S m)] [CommRing T] [∀ m, Algebra R (S m)] [Algebra R T]
    [∀ m, Algebra (S m) T] [∀ m, IsScalarTower R (S m) T]
    [∀ m, IsLocalization.AtPrime (S m) m.asIdeal] [∀ m, IsFractionRing (S m) T] :
    IsFractionRing R T := by
  cases subsingleton_or_nontrivial R
  · have : Subsingleton T := (algebraMap R T).codomain_trivial
    exact (isLocalization_iff _ _).mpr ⟨fun _ ↦ isUnit_of_subsingleton _,
      fun _ ↦ ⟨(0, 1), Subsingleton.elim _ _⟩, fun _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩
  -- An element of `R` that vanishes in `T` vanishes in each `S m`, so `R` embeds in `T`.
  have hinj {x : R} (hx : algebraMap R T x = 0) : x = 0 :=
    eq_zero_of_localization x fun J hJ ↦ by
      let m : MaximalSpectrum R := ⟨J, hJ⟩
      have h : algebraMap R (S m) x = 0 := IsFractionRing.injective (S m) T <| by
        rw [← IsScalarTower.algebraMap_apply, hx, map_zero]
      rw [IsLocalization.map_eq_zero_iff m.asIdeal.primeCompl] at h
      rwa [IsLocalization.map_eq_zero_iff J.primeCompl]
  obtain ⟨J, hJ⟩ := Ideal.exists_maximal R
  let m : MaximalSpectrum R := ⟨J, hJ⟩
  -- The elements outside `m` become units in `S m`, hence in `T`, so they are not zero divisors.
  refine of_isLocalization_of_isFractionRing m.asIdeal.primeCompl (S m) T fun s hs ↦
    mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ hinj ?_
  apply ((IsLocalization.map_units (S m) ⟨s, hs⟩).map (algebraMap (S m) T)).mul_left_inj.mp
  simp [← IsScalarTower.algebraMap_apply, ← map_mul, hx]

/-- A nonzero element `a` of `R` acts surjectively on the quotient `K/R` of a fraction field `K`
of `R`: a representative `v` is the image of `v / a`. -/
theorem surjective_smul_quotient_one {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {a : R} (ha : a ≠ 0) :
    Function.Surjective fun x : K ⧸ (1 : Submodule R K) ↦ a • x := by
  have ha' : algebraMap R K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha
  intro x
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨Submodule.Quotient.mk ((algebraMap R K a)⁻¹ * v), ?_⟩
  dsimp only
  rw [← Submodule.Quotient.mk_smul, Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ ha', one_mul]

/-- **Cyclic submodules of `K ⧸ R` are determined by annihilators.**
Let `R` be a principal ideal domain with fraction field `K`. If every scalar that kills
`q : K ⧸ R` also kills `q'`, then `q' ∈ R ∙ q`. -/
theorem mem_span_singleton_of_forall_smul_eq_zero {R K : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {q q' : K ⧸ (1 : Submodule R K)}
    (h : ∀ r : R, r • q = 0 → r • q' = 0) : q' ∈ Submodule.span R {q} := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
  obtain ⟨u, v, huv⟩ := (IsFractionRing.num_den_reduced R x).isCoprime
  have hd := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K)
    (IsFractionRing.den R x).prop
  have hx := (div_eq_iff hd).mp (IsFractionRing.mk'_num_den' R x)
  have hy : (IsFractionRing.den R x : R) •
      Submodule.Quotient.mk (p := (1 : Submodule R K)) y = 0 := h _ <| by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_one,
      Algebra.smul_def]
    exact ⟨_, hx.trans (mul_comm _ _)⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_one,
    Algebra.smul_def] at hy
  obtain ⟨e, he⟩ := hy
  have huv' := congr(algebraMap R K $huv)
  rw [map_add, map_mul, map_mul, map_one] at huv'
  refine Submodule.mem_span_singleton.mpr ⟨e * u, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_one]
  refine ⟨-(e * v), mul_left_cancel₀ hd ?_⟩
  rw [Algebra.smul_def, map_neg, map_mul, map_mul]
  linear_combination -algebraMap R K e * huv' - he + algebraMap R K e * algebraMap R K u * hx

/-- The induced map of fraction rings agrees with the original map on integral inputs. -/
@[simp]
theorem map_algebraMap {A B K L : Type*} [CommRing A] [CommRing B]
    [IsDomain B] [CommRing K] [Algebra A K] [IsFractionRing A K]
    [CommRing L] [Algebra B L] [IsFractionRing B L] {j : A →+* B}
    (hj : Function.Injective j) (a : A) :
    IsFractionRing.map hj (algebraMap A K a) = algebraMap B L (j a) := by
  simp only [IsFractionRing.map, IsLocalization.map_eq]

/-- Let `A ⊆ B` be commutative rings with `B` a domain, and let `K` and `L` be fraction rings of `A`
and `B`, with `L` an algebra over `K` compatibly with the maps from `A` and `B`. The map of fraction
rings induced by the inclusion `A → B` is `algebraMap K L`. -/
theorem map_eq_algebraMap {A B K L : Type*} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B]
    [FaithfulSMul A B] [CommRing K] [Algebra A K] [IsFractionRing A K] [CommRing L] [Algebra B L]
    [IsFractionRing B L] [Algebra K L] [Algebra A L] [IsScalarTower A B L] [IsScalarTower A K L] :
    IsFractionRing.map (K := K) (L := L) (FaithfulSMul.algebraMap_injective A B) =
      algebraMap K L :=
  IsLocalization.ringHom_ext (nonZeroDivisors A) <| RingHom.ext fun a ↦ by
    simp [← IsScalarTower.algebraMap_apply]

end TauCeti.IsFractionRing

namespace IsFractionRing

/-- A ring homomorphism from a commutative ring `A` to a field extends to the fraction field `F` of
`A` if and only if it is injective. -/
theorem exists_comp_algebraMap_eq_iff_injective {A F K : Type*} [CommRing A] [Field F] [Algebra A F]
    [IsFractionRing A F] [Field K] (φ : A →+* K) :
    (∃ g : F →+* K, g.comp (algebraMap A F) = φ) ↔ Function.Injective φ := by
  constructor
  · rintro ⟨g, rfl⟩
    exact g.injective.comp (IsFractionRing.injective A F)
  · exact fun h => ⟨lift h, IsLocalization.lift_comp _⟩

section QuotientEquivOfRingEquiv

variable {A B : Type*} (K L : Type*) [CommRing A] [CommRing B] [CommRing K] [CommRing L]
  [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L] (f : A ≃+* B)

local instance : RingHomInvPair (f : A →+* B) f.symm := .of_ringEquiv f

local instance : RingHomInvPair (f.symm : B →+* A) f := .of_ringEquiv_symm f

/-- Let `K` and `L` be total rings of fractions of `A` and `B`. An isomorphism `f : A ≃+* B`
induces an `f`-semilinear equivalence `K ⧸ A ≃ L ⧸ B`, the reduction of Mathlib's
`IsFractionRing.semilinearEquivOfRingEquiv`. -/
noncomputable def quotientEquivOfRingEquiv :
    (K ⧸ LinearMap.range (Algebra.linearMap A K)) ≃ₛₗ[(f : A →+* B)]
      L ⧸ LinearMap.range (Algebra.linearMap B L) :=
  Submodule.Quotient.equiv _ _ (semilinearEquivOfRingEquiv K L f) <| by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, Algebra.linearMap_apply,
      exists_exists_eq_and, LinearEquiv.coe_toLinearMap, semilinearEquivOfRingEquiv_algebraMap]
    exact (f.surjective.exists (p := fun b ↦ algebraMap B L b = y)).symm

@[simp]
theorem quotientEquivOfRingEquiv_mk (x : K) :
    quotientEquivOfRingEquiv K L f (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (ringEquivOfRingEquiv f x) := by
  simp [quotientEquivOfRingEquiv, semilinearEquivOfRingEquiv_apply]

@[simp]
theorem quotientEquivOfRingEquiv_symm_mk (x : L) :
    (quotientEquivOfRingEquiv K L f).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((ringEquivOfRingEquiv (K := K) f).symm x) := by
  simp [quotientEquivOfRingEquiv, semilinearEquivOfRingEquiv_symm_apply]

end QuotientEquivOfRingEquiv

end IsFractionRing

namespace Submonoid

variable {R : Type*} [CommSemiring R] (M : Submonoid R) (S T : Type*) [CommSemiring S]
  [CommSemiring T] [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- If `S` is the localization of a commutative semiring `R` at a submonoid `M`, then a total ring
of fractions `T` of `R` receiving a compatible map from `S` is a total ring of fractions of `S`.
This is Mathlib's `IsFractionRing.isFractionRing_of_isLocalization` for commutative semirings,
without its hypothesis `M ≤ nonZeroDivisors R`, which follows from the others. -/
theorem isFractionRing_of_isLocalization [IsLocalization M S] [IsFractionRing R T] :
    IsFractionRing S T := by
  -- `M` consists of non-zero-divisors, since its elements become units in `T`.
  have hM : M ≤ nonZeroDivisors R := fun m hm ↦ mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ by
    apply (IsLocalization.to_map_eq_zero_iff T le_rfl).mp
    apply ((IsLocalization.map_units S ⟨m, hm⟩).map (algebraMap S T)).mul_left_inj.mp
    simp [← IsScalarTower.algebraMap_apply, ← map_mul, hx]
  -- `T` localizes `S` at the image of `nonZeroDivisors R`; every non-zero-divisor `x` of `S`
  -- divides an element of that image, the numerator `y` of `x = y / s`.
  have := IsLocalization.isLocalization_of_submonoid_le S T M _ hM
  refine IsLocalization.isLocalization_of_is_exists_mul_mem T _ _
    (IsLocalization.map_nonZeroDivisors_le M S) fun ⟨x, hx⟩ ↦ ?_
  obtain ⟨⟨y, s⟩, e⟩ := IsLocalization.surj M x
  refine ⟨algebraMap R S s, y, ?_, by simp [mul_comm, e]⟩
  -- `y` is a non-zero-divisor: `z * y = 0` gives `z * x = 0` in `S`, so `z` maps to zero there.
  rw [SetLike.mem_coe, mem_nonZeroDivisors_iff_right]
  intro z hz
  apply (IsLocalization.to_map_eq_zero_iff S hM).mp
  apply mem_nonZeroDivisors_iff_right.mp hx
  apply (IsLocalization.map_units S s).mul_left_inj.mp
  simp [mul_assoc, e, ← map_mul, hz]

end Submonoid

namespace RingEquiv

variable {A B : Type*} [CommRing A] [CommRing B]

/-- A ring isomorphism `f : A ≃+* B` identifies the fraction rings of `A ⧸ p.comap f` and
`B ⧸ p`. -/
noncomputable def fractionRingQuotientComap (f : A ≃+* B) (p : Ideal B) :
    FractionRing (A ⧸ p.comap (f : A →+* B)) ≃+* FractionRing (B ⧸ p) :=
  IsFractionRing.ringEquivOfRingEquiv
    (Ideal.quotientEquiv (p.comap (f : A →+* B)) p f
      (Ideal.map_comap_of_surjective (f : A →+* B) f.surjective p).symm)

/-- The identification of fraction rings reduces `f`. -/
@[simp]
theorem fractionRingQuotientComap_algebraMap_mk (f : A ≃+* B) (p : Ideal B) (a : A) :
    f.fractionRingQuotientComap p (algebraMap _ _ (Ideal.Quotient.mk (p.comap (f : A →+* B)) a)) =
      algebraMap _ _ (Ideal.Quotient.mk p (f a)) := by
  rw [fractionRingQuotientComap, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  exact congrArg _ (Ideal.quotientEquiv_mk _ _ _ _ a)

end RingEquiv
