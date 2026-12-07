/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.Localization.Integer
public import TauCeti.GroupTheory.MonoidLocalization.Basic
import Mathlib.Algebra.Algebra.Tower

/-!
# Basic facts about localizations of commutative semirings

For a localization `S` of a commutative semiring `R` at a submonoid `M`, a ring homomorphism
`g : R →+* P` that maps `M` into the units of `P` extends to `IsLocalization.lift hg : S →+* P`.
Complementing Mathlib's `IsLocalization.lift_injective_iff` and `IsLocalization.eq_of_eq`, this file
records that `IsLocalization.lift hg` is injective whenever `g` is injective
(`IsLocalization.lift_injective_of_injective`), and that its image consists of the `v ∈ P`
with `g m * v` in the image of `g` for some `m ∈ M` (`IsLocalization.mem_range_lift_iff`).
An element `x` of an `S`-algebra with `x * β` in the image of `R` for some `β ∈ M` lies in the
image of `S` (`IsLocalization.isInteger_of_mul_algebraMap_eq`).
Likewise, an injective ring homomorphism of commutative rings that carries `M` into a submonoid
of non-zero-divisors induces an injective map of localizations
(`IsLocalization.map_injective_of_injective_of_le_nonZeroDivisors`), with no domain hypothesis;
for instance, one carrying non-zero-divisors to non-zero-divisors induces an injective map of
total rings of fractions.

It also records that a localization of a commutative semiring in which sums vanish only when
every summand does inherits this property (`IsLocalization.subsingleton_addUnits`), and that a
submonoid along which a semiring without zero divisors localizes to a nontrivial semiring consists
of non-zero-divisors (`TauCeti.IsLocalization.le_nonZeroDivisors_of_nontrivial`).

Finally, if a localization `Rₘ` of `C` acts by monoid actions on `S` and on `E`, `S` acts on `E`,
and `C` acts on `S` and `E` so that `C, Rₘ, S`, `C, Rₘ, E` and `C, S, E` are scalar towers, then
`IsScalarTower Rₘ S E` (`IsLocalization.isScalarTower_of_isScalarTower`, the case of
`Submonoid.LocalizationMap.isScalarTower` for localizations of commutative semirings).
-/

public section

namespace IsLocalization

/-- A localization of a commutative semiring in which sums vanish only when every summand does
has the same property. -/
theorem subsingleton_addUnits {R : Type*} [CommSemiring R] (M : Submonoid R) (S : Type*)
    [CommSemiring S] [Algebra R S] [IsLocalization M S] [Subsingleton (AddUnits R)] :
    Subsingleton (AddUnits S) :=
  Subsingleton.addUnits_of_isAddUnit fun a ha ↦ by
    obtain ⟨b, h⟩ := ha.exists_neg
    obtain ⟨⟨r, s⟩, rfl⟩ := mk'_surjective M a
    obtain ⟨⟨u, v⟩, rfl⟩ := mk'_surjective M b
    rw [← mk'_add, mk'_eq_zero_iff] at h
    obtain ⟨m, hm⟩ := h
    rw [mul_add, add_eq_zero] at hm
    exact (mk'_eq_zero_iff (S := S) r s).mpr
      ⟨m * v, by simpa [mul_assoc, mul_comm (v : R)] using hm.1⟩

section Lift

variable {R : Type*} [CommSemiring R] {M : Submonoid R} {S : Type*} [CommSemiring S]
  [Algebra R S] [IsLocalization M S] {P : Type*} [CommSemiring P] {g : R →+* P}

/-- If an injective ring homomorphism `g : R →+* P` sends every element of `M` to a unit, then its
lift `S →+* P` out of a localization `S` of `R` at `M` is injective. -/
theorem lift_injective_of_injective (hg : ∀ y : M, IsUnit (g y)) (hinj : Function.Injective g) :
    Function.Injective (lift (M := M) (S := S) hg) :=
  (lift_injective_iff hg).mpr fun _ _ ↦
    ⟨eq_of_eq (S := S) hg, fun h ↦ congrArg (algebraMap R S) (hinj h)⟩

/-- An element `v` of `P` is in the image of the lift `S →+* P` of `g` out of a localization `S`
of `R` at `M` exactly when `g m * v` is in the image of `g` for some `m ∈ M`. -/
theorem mem_range_lift_iff (hg : ∀ y : M, IsUnit (g y)) {v : P} :
    v ∈ Set.range (lift (M := M) (S := S) hg) ↔ ∃ m : M, g m * v ∈ Set.range g := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, m⟩, hz⟩ := surj M z
    refine ⟨m, a, ?_⟩
    have := congrArg (lift (M := M) (S := S) hg) hz
    rw [map_mul, lift_eq, lift_eq] at this
    rw [← this, mul_comm]
  · rintro ⟨m, a, ha⟩
    exact ⟨mk' S a m, (lift_mk'_spec _ _ _ _).2 ha⟩

end Lift

/-- Let `S` be a localization of `R` at `M` and `K` an `S`-algebra. If `x * β` is the image of
some `γ ∈ R` in `K` for some `β ∈ M`, then `x` lies in the image of `S`: it is the image of
`γ / β`. -/
theorem isInteger_of_mul_algebraMap_eq {R : Type*} [CommSemiring R] (M : Submonoid R)
    (S : Type*) [CommSemiring S] [Algebra R S] [IsLocalization M S] {K : Type*} [CommSemiring K]
    [Algebra R K] [Algebra S K] [IsScalarTower R S K] {x : K} {β γ : R} (hβ : β ∈ M)
    (h : x * algebraMap R K β = algebraMap R K γ) : IsInteger S x := by
  refine ⟨mk' S γ ⟨β, hβ⟩, ?_⟩
  have hu : IsUnit (algebraMap R K β) := by
    rw [IsScalarTower.algebraMap_apply R S K]
    exact (map_units S ⟨β, hβ⟩).map _
  apply hu.mul_right_cancel
  rw [h, IsScalarTower.algebraMap_apply R S K β, ← map_mul, mk'_spec,
    ← IsScalarTower.algebraMap_apply]

open scoped nonZeroDivisors

/-- Let `f : R →+* S` be injective, carrying a submonoid `M` into a submonoid `T` of
non-zero-divisors of `S`. Then the induced map from the localization of `R` at `M` to that of `S`
at `T` is injective. Unlike `IsLocalization.map_injective_of_injective'`, `S` need not be a domain;
the main case is the induced map of total quotient rings, `M = R⁰` and `T = S⁰`. -/
theorem map_injective_of_injective_of_le_nonZeroDivisors {R S : Type*} [CommRing R] [CommRing S]
    {M : Submonoid R} {T : Submonoid S} (Rₘ Sₘ : Type*) [CommRing Rₘ] [CommRing Sₘ]
    [Algebra R Rₘ] [Algebra S Sₘ] [IsLocalization M Rₘ] [IsLocalization T Sₘ] {f : R →+* S}
    (hf : Function.Injective f) (hMT : M ≤ T.comap f) (hT : T ≤ S⁰) :
    Function.Injective (map Sₘ f hMT : Rₘ →+* Sₘ) :=
  injective_of_map_algebraMap_zero (M := M) Rₘ _ fun x hx ↦ by
    rw [map_eq, to_map_eq_zero_iff Sₘ hT, _root_.map_eq_zero_iff f hf] at hx
    rw [hx, map_zero]

/-- **Scalar towers through a localization.** Let `Rₘ` be a localization of `C` at `M` that acts
on `S` and on `E` by monoid actions, and let `S` act on `E`. If `C` also acts on `S` and `E` so
that `C, Rₘ, S`, `C, Rₘ, E` and `C, S, E` are scalar towers, then `IsScalarTower Rₘ S E`. This is
the case of `Submonoid.LocalizationMap.isScalarTower` for `IsLocalization.toLocalizationMap`. -/
theorem isScalarTower_of_isScalarTower {C : Type*} [CommSemiring C] (M : Submonoid C)
    (Rₘ S E : Type*) [CommSemiring Rₘ] [Algebra C Rₘ] [IsLocalization M Rₘ]
    [SMul C S] [MulAction Rₘ S] [IsScalarTower C Rₘ S]
    [SMul C E] [MulAction Rₘ E] [IsScalarTower C Rₘ E]
    [SMul S E] [IsScalarTower C S E] :
    IsScalarTower Rₘ S E :=
  (toLocalizationMap M Rₘ).isScalarTower fun c s e ↦ by
    rw [toLocalizationMap_apply, IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul,
      smul_assoc]

end IsLocalization

namespace TauCeti.IsLocalization

/-- A submonoid of a commutative semiring without zero divisors along which the semiring localizes
to a nontrivial semiring consists of non-zero-divisors. -/
theorem le_nonZeroDivisors_of_nontrivial {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    (M : Submonoid R) (S : Type*) [CommSemiring S] [Nontrivial S] [Algebra R S]
    [IsLocalization M S] : M ≤ nonZeroDivisors R :=
  le_nonZeroDivisors_of_noZeroDivisors fun h ↦
    not_subsingleton S (_root_.IsLocalization.subsingleton h)

end TauCeti.IsLocalization
