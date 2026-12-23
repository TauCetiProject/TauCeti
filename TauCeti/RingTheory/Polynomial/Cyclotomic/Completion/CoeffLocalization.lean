/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Map
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.ValuationClass

/-!
# Cyclotomic completion does not commute with localizing the coefficients

Let `M` be a submonoid of `R`. Coefficient change `R[q]^S → (M⁻¹R)[q]^S` inverts the elements of
`M`, so it factors through the localization `M⁻¹(R[q]^S)` of the completed ring:
`TauCeti.CycloCompletion.coeffLocalizationMap`. Its image consists of the elements with a common
denominator in `M`, and it is injective when `R → M⁻¹R` is.

It is far from surjective. Suppose that the completion `R[q]^{n > 0}` at the positive orders is a
domain, as for `R = ℤ`, and that `M⁻¹R` is not zero and has an integer `Δ > 1` as a unit. The
localization of a domain is a domain, but `(M⁻¹R)[q]^{n > 0}` is a nontrivial product
(`TauCeti.CycloCompletion.not_isDomain_of_isUnit`), and its idempotents have no common denominator.
In particular `H[1/Δ] → ℤ[1/Δ][q]^{n > 0}`, for `H = ℤ[q]^{n > 0}` and `Δ > 1`, and
`H ⊗ ℚ → ℚ[q]^{n > 0}` are injective but not surjective.

## Main definitions

* `TauCeti.CycloCompletion.coeffLocalizationMap`: the map `M⁻¹(R[q]^S) → (M⁻¹R)[q]^S`.

## Main results

* `TauCeti.CycloCompletion.coeffLocalizationMap_mk'_eq_iff`: its value on a fraction.
* `TauCeti.CycloCompletion.mem_range_coeffLocalizationMap_iff`: its image consists of the elements
  with a common denominator in `M`.
* `TauCeti.CycloCompletion.coeffLocalizationMap_injective`: it is injective when `R → M⁻¹R` is.
* `TauCeti.CycloCompletion.coeffLocalizationMap_not_surjective`: at the positive orders, it is not
  surjective when `R[q]^{n > 0}` is a domain and an integer `Δ > 1` is a unit of `M⁻¹R ≠ 0`.
-/

public section

open Polynomial Algebra

namespace TauCeti.CycloCompletion

variable {R : Type*} [CommRing R] (M : Submonoid R) (R' : Type*) [CommRing R'] [Algebra R R']
  [IsLocalization M R'] (S : Set ℕ) (A : Type*) [CommRing A] [Algebra (CycloCompletion R S) A]
  [IsLocalization (algebraMapSubmonoid (CycloCompletion R S) M) A]

include M in
/-- Coefficient change to a localization at `M` inverts the elements of `M`. -/
private theorem isUnit_map_algebraMap (m : algebraMapSubmonoid (CycloCompletion R S) M) :
    IsUnit (map (algebraMap R R') S m) := by
  obtain ⟨_, m, hm, rfl⟩ := m
  rw [map_algebraMap]
  exact (IsLocalization.map_units R' ⟨m, hm⟩).map _

/-- The comparison `M⁻¹(R[q]^S) → (M⁻¹R)[q]^S` of the localization of a cyclotomic completion at
`M` with the completion over the localized coefficient ring, induced by coefficient change. Here
`R'` and `A` are any localizations of `R` and of `R[q]^S` at `M`. -/
noncomputable def coeffLocalizationMap : A →+* CycloCompletion R' S :=
  IsLocalization.lift (isUnit_map_algebraMap M R' S)

/-- On the image of `R[q]^S` the comparison is coefficient change. -/
@[simp]
theorem coeffLocalizationMap_algebraMap (x : CycloCompletion R S) :
    coeffLocalizationMap M R' S A (algebraMap _ A x) = map (algebraMap R R') S x :=
  IsLocalization.lift_eq _ x

/-- The comparison extends coefficient change `R[q]^S → R'[q]^S`. By `IsLocalization.ringHom_ext`
it is the only ring homomorphism that does. -/
@[simp]
theorem coeffLocalizationMap_comp_algebraMap :
    (coeffLocalizationMap M R' S A).comp (algebraMap _ A) = map (algebraMap R R') S :=
  IsLocalization.lift_comp _

/-- The value of the comparison on a fraction `x / m` is the unique `y` with `x = m * y` in
`R'[q]^S`. -/
theorem coeffLocalizationMap_mk'_eq_iff (x : CycloCompletion R S)
    (m : algebraMapSubmonoid (CycloCompletion R S) M) {y : CycloCompletion R' S} :
    coeffLocalizationMap M R' S A (IsLocalization.mk' A x m) = y ↔
      map (algebraMap R R') S x = map (algebraMap R R') S m * y :=
  IsLocalization.lift_mk'_spec _ _ _ _

/-- An element of `(M⁻¹R)[q]^S` comes from the localization of `R[q]^S` at `M` exactly when it has a
common denominator in `M`. -/
theorem mem_range_coeffLocalizationMap_iff {x : CycloCompletion R' S} :
    x ∈ Set.range (coeffLocalizationMap M R' S A) ↔
      ∃ m ∈ M, ∃ y, algebraMap R R' m • x = map (algebraMap R R') S y := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨y, _, m, hm, rfl⟩, h⟩ :=
      IsLocalization.surj (algebraMapSubmonoid (CycloCompletion R S) M) z
    refine ⟨m, hm, y, ?_⟩
    simpa [Algebra.smul_def, mul_comm] using congrArg (coeffLocalizationMap M R' S A) h
  · rintro ⟨m, hm, y, h⟩
    exact ⟨IsLocalization.mk' A y ⟨algebraMap R _ m, mem_algebraMapSubmonoid_of_mem ⟨m, hm⟩⟩,
      (coeffLocalizationMap_mk'_eq_iff M R' S A _ _).2
        (by rw [← h, map_algebraMap, Algebra.smul_def])⟩

/-- If `R` embeds in its localization at `M`, the comparison is injective. -/
theorem coeffLocalizationMap_injective (h : Function.Injective (algebraMap R R')) :
    Function.Injective (coeffLocalizationMap M R' S A) :=
  (IsLocalization.lift_injective_iff _).2 fun x y ↦
    ⟨fun hxy ↦ by simpa using congrArg (coeffLocalizationMap M R' S A) hxy,
      fun hxy ↦ congrArg _ (map_injective h S hxy)⟩

/-- **Completion does not commute with inverting coefficients.** Suppose that `R[q]^{n > 0}` is a
domain, as for `R = ℤ`, and that some natural number `Δ ≠ 1` is a unit of the localization
`R' ≠ 0` of `R` at `M`. Then the comparison `M⁻¹(R[q]^{n > 0}) → R'[q]^{n > 0}` is not
surjective. -/
theorem coeffLocalizationMap_not_surjective [IsDomain (CycloCompletion R {n | 0 < n})]
    [Nontrivial R'] {Δ : ℕ} (hΔ : IsUnit (Δ : R')) (h1 : Δ ≠ 1) (A : Type*) [CommRing A]
    [Algebra (CycloCompletion R {n | 0 < n}) A]
    [IsLocalization (algebraMapSubmonoid (CycloCompletion R {n | 0 < n}) M) A] :
    ¬Function.Surjective (coeffLocalizationMap M R' {n | 0 < n} A) := by
  intro hsurj
  have hRH : Function.Injective (algebraMap R (CycloCompletion R {n | 0 < n})) := fun x y h ↦
    C_injective (fromPoly_injective_of_nontrivial (by simpa [fromPoly_C] using h))
  have := hRH.isDomain
  have hM : (0 : R) ∉ M := fun h ↦ not_isUnit_zero (M₀ := R')
    (by simpa using IsLocalization.map_units R' (⟨0, h⟩ : M))
  -- The source is a domain, as a localization of a domain; the target is not.
  have : IsDomain A := by
    refine IsLocalization.isDomain_of_le_nonZeroDivisors
      (M := algebraMapSubmonoid (CycloCompletion R {n | 0 < n}) M) A
      (le_nonZeroDivisors_of_noZeroDivisors ?_)
    rintro ⟨m, hm, h⟩
    exact hM ((map_eq_zero_iff _ hRH).1 h ▸ hm)
  have hinj := coeffLocalizationMap_injective M R' {n | 0 < n} A
    (IsLocalization.injective R' (le_nonZeroDivisors_of_noZeroDivisors hM))
  have hΔ0 : Δ ≠ 0 := by
    rintro rfl
    simp at hΔ
  exact not_isDomain_of_isUnit hΔ (by omega)
    ((RingEquiv.ofBijective _ ⟨hinj, hsurj⟩).symm.toMulEquiv.isDomain A)

end TauCeti.CycloCompletion
