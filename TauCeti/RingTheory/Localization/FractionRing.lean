/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Fraction rings of a localization, the base ring, and fields

Let `S` be the localization of `R` at a submonoid `M`, and let `T` receive compatible algebra maps
from `R` and `S` (`IsScalarTower R S T`). This file compares total rings of fractions of `R` and
of `S`, one direction per theorem, and records a criterion for when a field is the fraction field
of a commutative ring via injectivity and field generation.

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
* `Submonoid.isFractionRing_of_isLocalization`: for commutative semirings and any `M`, a total
  ring of fractions of `R` is one of `S`. It needs no bound on `M`: `M ≤ nonZeroDivisors R`
  follows from the other hypotheses, since the elements of `M` become units in `T`. It
  generalizes Mathlib's `IsFractionRing.isFractionRing_of_isLocalization`, which is stated for
  commutative rings and takes that bound as a hypothesis.
* `TauCeti.IsFractionRing.inv_mul_mem_bot_iff_dvd`: a fraction `s⁻¹ c` lies in the coefficient
  ring exactly when `s ∣ c`, for nonzero `s`.
* `TauCeti.IsFractionRing.surjective_smul_quotient_one`: a nonzero element of a domain acts
  surjectively on the quotient `K/R` of its fraction field, by division on representatives.
* `TauCeti.IsFractionRing.map_eq_algebraMap`: for a tower `A ⊆ B`, `K ⊆ L` of rings and fraction
  rings, the map of fraction rings induced by `A → B` is `algebraMap K L`.

The file also records how a ring isomorphism acts on fraction rings of quotients:

* `RingEquiv.fractionRingQuotientComap`: a ring isomorphism `f : A ≃+* B` identifies the fraction
  rings of `A ⧸ p.comap f` and `B ⧸ p`.

An involution of an extension `A` of `R`, for instance of a fraction ring, that maps `R` into itself
restricts to an automorphism of `R`, so it preserves irreducibility:

* `Irreducible.exists_algebraMap_eq_of_involutive`: such an involution maps irreducible elements
  of `R` to irreducible elements of `R`.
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

/-- For `s ≠ 0`, `s⁻¹ c` lies in `A` exactly when `s ∣ c`. -/
theorem inv_mul_mem_bot_iff_dvd {A K : Type*} [CommRing A] [Field K] [Algebra A K]
    [IsFractionRing A K] {s : A} (hs : algebraMap A K s ≠ 0) (c : A) :
    (algebraMap A K s)⁻¹ * algebraMap A K c ∈ (⊥ : Subalgebra A K) ↔ s ∣ c := by
  rw [Algebra.mem_bot]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, IsFractionRing.injective A K ?_⟩
    rw [map_mul, ha]
    simp [hs]
  · rintro ⟨a, rfl⟩
    exact ⟨a, by rw [map_mul]; simp [hs]⟩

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

/-- An involution `σ` of an extension `A` of `R`, for instance of a fraction ring of `R`, that maps
`R` into itself sends irreducible elements of `R` to irreducible elements of `R`, since it
restricts to an automorphism of `R`. -/
theorem Irreducible.exists_algebraMap_eq_of_involutive {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [FaithfulSMul R A] {σ : A →+* A}
    (hσ : ∀ r, σ (algebraMap R A r) ∈ Set.range (algebraMap R A)) (hσ₂ : Function.Involutive σ)
    {t : R} (ht : Irreducible t) :
    ∃ t' : R, Irreducible t' ∧ algebraMap R A t' = σ (algebraMap R A t) := by
  choose f hf using hσ
  have hinj := FaithfulSMul.algebraMap_injective R A
  have hff (r : R) : f (f r) = r := hinj (by rw [hf, hf, hσ₂])
  let φ : R ≃* R :=
    { toFun := f
      invFun := f
      left_inv := hff
      right_inv := hff
      map_mul' := fun r s ↦ hinj (by rw [map_mul, hf, hf, hf, map_mul, map_mul]) }
  exact ⟨f t, ht.map φ, hf t⟩
