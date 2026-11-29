module

public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.Algebra.Ring.Pi
import Mathlib.RingTheory.Coprime.Basic

/-!
# Residue places of a ring homomorphism

For a ring homomorphism `α : D →+* P` between commutative rings, a *residue place* of `α` is a
prime ideal `q` of `P` together with a valuation subring `O` of the residue field `κ(q)` that
contains the image of `D`.

## Main definitions

* `ResiduePlace`: a prime ideal of `P` together with a valuation subring of its residue field
  containing the image of `D` under `α`.
* `ResiduePlace.denominator`, `ResiduePlace.numerator`: for `t : P` and a residue place `j`,
  elements of `j.valuationSubring` whose quotient in the residue field is the image of `t`, with
  at least one of them equal to `1`.

## Main results

* `ResiduePlace.coe_numerator`: in the residue field of `j`, the numerator equals the image of `t`
  times the denominator.
* `ResiduePlace.isCoprime_denominator_numerator`: across the product of all valuation subrings of
  residue places, the denominator and numerator of `t` are coprime, and hence remain coprime under
  any ring homomorphism out of that product.
* `ResiduePlace.isUnit_denominator_iff_dvd_numerator`: the image of the denominator is a unit if
  and only if it divides the image of the numerator.

## Provenance

Extracted and generalized from the proper-base-change place-space development in `grh-lean`.
-/

public section

/-- For a ring homomorphism `α : D →+* P`, a residue place is a prime ideal `q` of `P` together
with a valuation subring `O` of the residue field `κ(q)` containing the image of `D`. -/
structure ResiduePlace {D P : Type*} [CommRing D] [CommRing P] (α : D →+* P) where
  /-- A prime ideal of `P`. -/
  prime : PrimeSpectrum P
  /-- A valuation subring of the residue field of `prime`. -/
  valuationSubring : ValuationSubring prime.asIdeal.ResidueField
  /-- The valuation subring contains the image of `D` under `α`. -/
  base_mem (d : D) : algebraMap P prime.asIdeal.ResidueField (α d) ∈ valuationSubring

namespace ResiduePlace

variable {D P C : Type*} [CommRing D] [CommRing P] [CommRing C] {α : D →+* P}

/-- The residue field at the prime ideal of a residue place `j`. -/
abbrev PlaceField (j : ResiduePlace α) : Type _ := j.prime.asIdeal.ResidueField

/-- Any element of `P` whose image in the residue field of `j` lies outside `j.valuationSubring`
has nonzero image in `j.PlaceField`. -/
theorem algebraMap_ne_zero_of_notMem (j : ResiduePlace α) {t : P}
    (ht : algebraMap P j.PlaceField t ∉ j.valuationSubring) :
    algebraMap P j.PlaceField t ≠ 0 :=
  fun h ↦ ht (h ▸ j.valuationSubring.zero_mem)

open scoped Classical in
/-- For `t : P` and a residue place `j`, the element of `j.valuationSubring` equal to `1` if the
image of `t` lies in `j.valuationSubring`, and to its inverse otherwise. -/
noncomputable def denominator (j : ResiduePlace α) (t : P) : j.valuationSubring :=
  if h : algebraMap P j.PlaceField t ∈ j.valuationSubring then 1
  else ⟨(algebraMap P j.PlaceField t)⁻¹,
    (j.valuationSubring.mem_or_inv_mem' (algebraMap P j.PlaceField t)).resolve_left h⟩

open scoped Classical in
/-- For `t : P` and a residue place `j`, the element of `j.valuationSubring` given by the image of
`t` in `j.PlaceField` times `j.denominator t`. -/
noncomputable def numerator (j : ResiduePlace α) (t : P) : j.valuationSubring :=
  ⟨algebraMap P j.PlaceField t * (j.denominator t : j.PlaceField), by
    by_cases h : algebraMap P j.PlaceField t ∈ j.valuationSubring
    · simp [denominator, h]
    · simp [denominator, h, mul_inv_cancel₀ (j.algebraMap_ne_zero_of_notMem h)]⟩

@[simp]
theorem coe_numerator (j : ResiduePlace α) (t : P) :
    (j.numerator t : j.PlaceField) =
      algebraMap P j.PlaceField t * (j.denominator t : j.PlaceField) := by
  rfl

theorem denominator_eq_one_of_mem (j : ResiduePlace α) {t : P}
    (ht : algebraMap P j.PlaceField t ∈ j.valuationSubring) :
    j.denominator t = 1 := by
  simp [denominator, ht]

theorem numerator_eq_one_of_notMem (j : ResiduePlace α) {t : P}
    (ht : algebraMap P j.PlaceField t ∉ j.valuationSubring) :
    j.numerator t = 1 := by
  ext
  simp [numerator, denominator, ht, mul_inv_cancel₀ (j.algebraMap_ne_zero_of_notMem ht)]

/-- In the product of valuation subrings over all residue places of `α`, the denominator and
numerator families of any `t : P` are coprime. -/
theorem isCoprime_pi_denominator_numerator (t : P) :
    IsCoprime (fun j : ResiduePlace α ↦ j.denominator t)
      (fun j : ResiduePlace α ↦ j.numerator t) := by
  refine ⟨1 - fun j ↦ j.numerator t, 1, ?_⟩
  ext j
  by_cases h : algebraMap P j.PlaceField t ∈ j.valuationSubring
  · simp [denominator_eq_one_of_mem j h]
  · simp [numerator_eq_one_of_notMem j h]

/-- Under any ring homomorphism `f` out of the product of all valuation subrings of residue places,
the images of the denominator and numerator of `t` are coprime. -/
theorem isCoprime_map_denominator_numerator (f : (∀ j : ResiduePlace α, j.valuationSubring) →+* C)
    (t : P) :
    IsCoprime (f fun j ↦ j.denominator t) (f fun j ↦ j.numerator t) :=
  (isCoprime_pi_denominator_numerator (α := α) t).map f

/-- The image of the denominator family under `f` is a unit if and only if it divides the image of
the numerator family. -/
theorem isUnit_map_denominator_iff_dvd_numerator
    (f : (∀ j : ResiduePlace α, j.valuationSubring) →+* C) (t : P) :
    IsUnit (f fun j ↦ j.denominator t) ↔
      f (fun j ↦ j.denominator t) ∣ f (fun j ↦ j.numerator t) :=
  ⟨IsUnit.dvd, (isCoprime_map_denominator_numerator f t).isUnit_of_dvd⟩

end ResiduePlace

end
