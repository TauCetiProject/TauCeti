/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import TauCeti.RingTheory.LocalRing.Localization
public import TauCeti.RingTheory.Node.Localization
public import TauCeti.RingTheory.RegularLocalRing.Basic
public import TauCeti.RingTheory.Smooth.Regular
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Regularity of the local model `xy = πⁿ` of a node

Let `R` be a regular local ring with maximal ideal `𝔪_R`, for instance a discrete valuation ring,
and let `π ∈ 𝔪_R \ 𝔪_R²`, for instance a uniformizer. The ring `R[x, y] ⧸ (xy - πⁿ)` is the local
model of a node in a family of curves over `R`: its special fibre `xy = 0` is the union of two
lines meeting transversally at the origin, while for `n ≥ 1` its generic fibre over a discrete
valuation ring is smooth. This file determines when its total space is regular at the singular
point `(𝔪_R, x, y)` of the special fibre: exactly when `n = 1`.

Write `P = R[x, y]` and `𝔪 = (𝔪_R, x, y)`, the ideal of polynomials whose constant coefficient
lies in `𝔪_R`. The localization `P_𝔪` is a regular local ring, and the local ring in question is
`P_𝔪 ⧸ (xy - πⁿ)`. For `n ≥ 1` the equation lies in `𝔪`, and a quotient of a regular local ring
by a nonzero element of its maximal ideal is regular exactly when the element does not lie in the
square of the maximal ideal (`TauCeti.IsRegularLocalRing.quotient_span_singleton_iff`). For
`n ≥ 2` the equation lies in `𝔪²`, so the quotient is not regular. For `n = 1` its constant
coefficient `-π` does not lie in `𝔪_R²`, so the quotient is regular. For `n = 0`
the point `(𝔪_R, x, y)` does not lie on the model at all, since `xy = 1` there.

Away from the origin, that is at a prime not containing both coordinates, the model is smooth over
`R`, hence regular whenever `R` is a regular ring. Over a discrete valuation ring with uniformizer
`π`, the origin is the only prime of `R[x, y] ⧸ (xy - πⁿ)` containing both coordinates. So the
model is regular away from its origin, and the whole ring `R[x, y] ⧸ (xy - πⁿ)` is regular
exactly when `n ≤ 1`.

This is the regularity statement behind the resolution of the singularities of a nodal model of a
curve over a discrete valuation ring by repeated blowups, each of which replaces `n` by `n - 2`,
until the thickness of every node is at most one.

## Main results

* `TauCeti.isRegularLocalRing_quotient_X_mul_X_sub_C_pow_iff`: the ring
  `R[x, y]_𝔪 ⧸ (xy - πⁿ)` is a regular local ring exactly when `n = 1`.
* `TauCeti.isRegularLocalRing_localization_quotient_X_mul_X_sub_C_pow_iff`: the local ring of
  `R[x, y] ⧸ (xy - πⁿ)` at the image of `𝔪` is regular exactly when `n = 1`.
* `TauCeti.isRegularLocalRing_localization_quotient_X_mul_X_sub_C_pow_iff_of_irreducible`: the
  same statement for a uniformizer `π` of a discrete valuation ring.
* `TauCeti.NodeAlgebra.isRegularLocalRing_localization_of_coord_notMem`: over a regular ring,
  `R[x, y] ⧸ (xy - a)` is regular at every prime not containing both coordinates.
* `TauCeti.NodeAlgebra.isRegularLocalRing_localization_of_ne`: for a uniformizer `π` of a
  discrete valuation ring, `R[x, y] ⧸ (xy - πⁿ)` is regular at every prime other than the origin;
  for `n ≥ 2` it is singular exactly at the origin
  (`TauCeti.NodeAlgebra.isRegularLocalRing_localization_iff_ne`).
* `TauCeti.NodeAlgebra.isRegularRing_of_isUnit`: over a regular ring, `R[x, y] ⧸ (xy - a)` is a
  regular ring when `a` is a unit.
* `TauCeti.NodeAlgebra.isRegularRing_pow_iff`: for a uniformizer `π` of a discrete valuation
  ring, `R[x, y] ⧸ (xy - πⁿ)` is a regular ring exactly when `n ≤ 1`.

## Implementation notes

The base ring `R` is assumed to be a local ring satisfying `IsRegularRing`. This gives regularity
of `R[x, y]` via `MvPolynomial.isRegularRing_of_isRegularRing`, and hence of its localization
`R[x, y]_𝔪`. Discrete valuation rings satisfy this hypothesis through the Dedekind-domain
instance. The point `(𝔪_R, x, y)` is written as the preimage of `𝔪_R` under the constant
coefficient, so that it is visibly a prime ideal of `R[x, y]`.

## References

* [The Stacks Project, Example 55.14.1](https://stacks.math.columbia.edu/tag/0CDC)
-/

public section

namespace TauCeti

open _root_.IsLocalRing _root_.Ideal MvPolynomial

section IsRegularRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

variable [IsRegularRing R] {π : R}

/-- **The local model `xy = πⁿ` of a node is regular at the origin exactly when `n = 1`.**
For `π ∈ 𝔪_R \ 𝔪_R²` in a regular local ring `R` and `𝔪 = (𝔪_R, x, y)`, the ring
`R[x, y]_𝔪 ⧸ (xy - πⁿ)` is a regular local ring exactly when `n = 1`. For `n = 0` it is the zero
ring. -/
theorem isRegularLocalRing_quotient_X_mul_X_sub_C_pow_iff (hπ : π ∈ maximalIdeal R)
    (hπ2 : π ∉ maximalIdeal R ^ 2) (n : ℕ) :
    IsRegularLocalRing (Localization.AtPrime ((maximalIdeal R).comap (constantCoeff (σ := Fin 2))) ⧸
      span {(algebraMap (MvPolynomial (Fin 2) R)
        (Localization.AtPrime ((maximalIdeal R).comap (constantCoeff (σ := Fin 2))))
        (X 0 * X 1 - C π ^ n))}) ↔ n = 1 := by
  have := IsRegularLocalRing.of_isRegularRing_of_isLocalRing R
  set 𝔪 := (maximalIdeal R).comap (constantCoeff : MvPolynomial (Fin 2) R →+* R)
  set B := Localization.AtPrime 𝔪
  set ι := algebraMap (MvPolynomial (Fin 2) R) B
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `xy - 1` is a unit of `B`, so the quotient is the zero ring
    have hu : IsUnit (ι (X 0 * X 1 - C π ^ 0)) :=
      IsLocalization.map_units B (⟨_, by simp [𝔪]⟩ : 𝔪.primeCompl)
    simp only [zero_ne_one, iff_false]
    intro h
    exact Ideal.Quotient.nontrivial_iff.mp inferInstance (span_singleton_eq_top.mpr hu)
  have hfm : ι (X 0 * X 1 - C π ^ n) ∈ maximalIdeal B := by
    rw [← C_pow]
    exact algebraMap_X_mul_X_sub_C_mem_maximalIdeal (pow_mem_of_mem _ hπ n hn)
  have hf0 : ι (X 0 * X 1 - C π ^ n) ≠ 0 := by
    rw [Ne, IsLocalization.to_map_eq_zero_iff B (primeCompl_le_nonZeroDivisors 𝔪)]
    intro h
    have h' := congrArg constantCoeff h
    simp only [map_sub, map_mul, constantCoeff_X, map_pow, constantCoeff_C, zero_mul, zero_sub,
      neg_eq_zero, map_zero] at h'
    exact hπ2 (pow_eq_zero_iff hn.ne' |>.mp h' ▸ zero_mem _)
  rw [TauCeti.IsRegularLocalRing.quotient_span_singleton_iff hfm hf0]
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- for `n ≥ 2` both `xy` and `πⁿ` lie in the square of the maximal ideal
    by_contra hn1
    refine h ?_
    rw [← C_pow]
    exact algebraMap_X_mul_X_sub_C_mem_maximalIdeal_sq
      (pow_le_pow_right (by omega) (pow_mem_pow hπ n))
  · -- for `n = 1` the constant coefficient `-π` of the equation does not lie in `𝔪_R²`
    rintro rfl
    exact algebraMap_notMem_maximalIdeal_pow (f := constantCoeff) (by simpa using hπ2)

/-- **The local ring of `R[x, y] ⧸ (xy - πⁿ)` at the origin of its special fibre is regular exactly
when `n = 1`.** Here `π ∈ 𝔪_R \ 𝔪_R²` for a regular local ring `R`, and the origin is the image of
`𝔪 = (𝔪_R, x, y)`, which is a prime ideal exactly when `n ≠ 0`
(`TauCeti.isPrime_map_quotient_X_mul_X_sub_C_pow_iff`). -/
theorem isRegularLocalRing_localization_quotient_X_mul_X_sub_C_pow_iff
    (hπ2 : π ∉ maximalIdeal R ^ 2) (n : ℕ)
    [(((maximalIdeal R).comap (constantCoeff : MvPolynomial (Fin 2) R →+* R)).map
      (RingHomClass.toRingHom (NodeAlgebra.mk (π ^ n)))).IsPrime] :
    IsRegularLocalRing (Localization.AtPrime
      (((maximalIdeal R).comap (constantCoeff : MvPolynomial (Fin 2) R →+* R)).map
        (RingHomClass.toRingHom (NodeAlgebra.mk (π ^ n))))) ↔ n = 1 := by
  rw [← isRegularLocalRing_quotient_X_mul_X_sub_C_pow_iff
    ((maximalIdeal.isMaximal R).isPrime.mem_of_pow_mem n
      mem_maximalIdeal_of_isPrime_map_quotient_X_mul_X_sub_C) hπ2 n, ← C_pow]
  constructor
  · intro h
    exact .of_ringEquiv (localizationQuotientXMulXSubCEquiv (π ^ n))
  · intro h
    let B := Localization.AtPrime
      ((maximalIdeal R).comap (constantCoeff : MvPolynomial (Fin 2) R →+* R))
    exact .of_ringEquiv
      (R := B ⧸ span {algebraMap (MvPolynomial (Fin 2) R) B (X 0 * X 1 - C (π ^ n))})
      (localizationQuotientXMulXSubCEquiv (π ^ n)).symm

end IsRegularRing

section IsDiscreteValuationRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}

/-- **The local model `xy = πⁿ` of a node over a discrete valuation ring is regular at the origin
exactly when `n = 1`.** For a uniformizer `π` of a discrete valuation ring `R`, the local ring of
`R[x, y] ⧸ (xy - πⁿ)` at the image of `(π, x, y)` is regular exactly when `n = 1`. -/
theorem isRegularLocalRing_localization_quotient_X_mul_X_sub_C_pow_iff_of_irreducible
    (hπ : Irreducible π) (n : ℕ)
    [(((maximalIdeal R).comap (constantCoeff : MvPolynomial (Fin 2) R →+* R)).map
      (RingHomClass.toRingHom (NodeAlgebra.mk (π ^ n)))).IsPrime] :
    IsRegularLocalRing (Localization.AtPrime
      (((maximalIdeal R).comap (constantCoeff : MvPolynomial (Fin 2) R →+* R)).map
        (RingHomClass.toRingHom (NodeAlgebra.mk (π ^ n))))) ↔ n = 1 := by
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  refine isRegularLocalRing_localization_quotient_X_mul_X_sub_C_pow_iff
    (fun h ↦ hπ.not_isUnit ?_) n
  rw [hm, span_singleton_pow, mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  exact IsUnit.of_mul_eq_one c
    (mul_left_cancel₀ hπ.ne_zero (by rw [← mul_assoc, ← pow_two, ← hc, mul_one]))

end IsDiscreteValuationRing

/-! ### Regularity of the whole node -/

namespace NodeAlgebra

section IsRegularRing

variable {R : Type*} [CommRing R] [IsRegularRing R]

/-- **The node `xy = a` is regular away from its origin.** Over a regular ring `R`, the local ring
of `R[x, y] ⧸ (xy - a)` at a prime not containing both coordinates is regular, since `xy = a` is
smooth over `R` there. -/
theorem isRegularLocalRing_localization_of_coord_notMem (a : R) (p : Ideal (NodeAlgebra R a))
    [p.IsPrime] (h : ∃ i, coord a i ∉ p) : IsRegularLocalRing (Localization.AtPrime p) :=
  have := isSmoothAt_of_coord_notMem a p h
  isRegularLocalRing_localization_of_isSmoothAt (R := R) p

/-- If `a` is a unit of a regular ring `R`, then `R[x, y] ⧸ (xy - a)` is a regular ring, since it
is smooth over `R`. -/
theorem isRegularRing_of_isUnit {a : R} (ha : IsUnit a) : IsRegularRing (NodeAlgebra R a) :=
  have := (isStandardSmoothOfRelativeDimension_of_isUnit a ha).isStandardSmooth
  IsRegularRing.of_smooth (R := R)

end IsRegularRing

section IsDiscreteValuationRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}

/-- Over a discrete valuation ring with uniformizer `π`, the only prime of `R[x, y] ⧸ (xy - πⁿ)`
containing both coordinates is the origin, the image of `(π, x, y)`. -/
private theorem map_eq_of_coord_mem (hπ : Irreducible π) {n : ℕ}
    (P : Ideal (NodeAlgebra R (π ^ n))) [hP : P.IsPrime] (h : ∀ i, coord (π ^ n) i ∈ P) :
    ((maximalIdeal R).comap (constantCoeff : MvPolynomial (Fin 2) R →+* R)).map
      (NodeAlgebra.mk (π ^ n)) = P := by
  set 𝔪 := (maximalIdeal R).comap (constantCoeff : MvPolynomial (Fin 2) R →+* R)
  set q := NodeAlgebra.mk (π ^ n)
  -- `πⁿ = xy` lies in `P`, hence so does `π`, and `πⁿ` is not a unit
  have hπnP : algebraMap R (NodeAlgebra R (π ^ n)) (π ^ n) ∈ P := by
    rw [← coord_zero_mul_coord_one]
    exact P.mul_mem_right _ (h 0)
  have hπP : algebraMap R (NodeAlgebra R (π ^ n)) π ∈ P :=
    hP.mem_of_pow_mem n (by rwa [map_pow] at hπnP)
  have hπn : π ^ n ∈ maximalIdeal R := (mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr
    fun hu ↦ hP.ne_top (P.eq_top_of_isUnit_mem hπnP (hu.map _)))
  have hle : 𝔪.map q ≤ P := by
    rw [map_le_iff_le_comap]
    intro p hp
    rw [mem_comap, RingHom.coe_coe]
    have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
    obtain ⟨r, hr⟩ := mem_span_singleton'.mp (hm ▸ (show constantCoeff p ∈ maximalIdeal R from hp))
    -- `p - C (p(0, 0))` lies in the ideal of the variables, which lies in `P`
    have hX : p - C (constantCoeff p) ∈ idealOfVars (Fin 2) R := by
      rw [← pow_one (idealOfVars (Fin 2) R), mem_pow_idealOfVars_iff']
      intro x hx
      obtain rfl : x = 0 := (Finsupp.degree_eq_zero_iff x).mp (by omega)
      simp [constantCoeff_eq]
    have hvars : idealOfVars (Fin 2) R ≤ P.comap q :=
      span_le.mpr (Set.range_subset_iff.mpr fun i ↦ by simpa [q] using h i)
    -- `p(0, 0) = rπ` lies in `P`
    have hC : q (C (constantCoeff p)) = algebraMap R _ r * algebraMap R _ π := by
      rw [← hr, ← map_mul]
      simp [q, ← algebraMap_eq]
    rw [← sub_add_cancel p (C (constantCoeff p)), map_add, hC]
    exact add_mem (hvars hX) (P.mul_mem_left _ hπP)
  exact (isMaximal_map_quotient_X_mul_X_sub_C hπn).eq_of_le hP.ne_top hle

/-- **The node `xy = πⁿ` is regular away from its origin.** For a uniformizer `π` of a discrete
valuation ring `R`, the local ring of `R[x, y] ⧸ (xy - πⁿ)` at every prime other than the origin,
the image of `(π, x, y)`, is regular. -/
theorem isRegularLocalRing_localization_of_ne (hπ : Irreducible π) (n : ℕ)
    (P : Ideal (NodeAlgebra R (π ^ n))) [P.IsPrime]
    (hP : P ≠ ((maximalIdeal R).comap (constantCoeff : MvPolynomial (Fin 2) R →+* R)).map
      (NodeAlgebra.mk (π ^ n))) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  by_cases h : ∃ i, coord (π ^ n) i ∉ P
  · exact isRegularLocalRing_localization_of_coord_notMem _ P h
  -- a prime containing both coordinates is the origin
  simp only [not_exists, not_not] at h
  exact absurd (map_eq_of_coord_mem hπ P h).symm hP

/-- **The singular locus of the node `xy = πⁿ` is its origin for `n ≥ 2`.** For a uniformizer `π`
of a discrete valuation ring `R` and `n ≥ 2`, the local ring of `R[x, y] ⧸ (xy - πⁿ)` at a prime
is regular exactly when the prime is not the origin, the image of `(π, x, y)`. -/
theorem isRegularLocalRing_localization_iff_ne (hπ : Irreducible π) {n : ℕ} (hn : 2 ≤ n)
    (P : Ideal (NodeAlgebra R (π ^ n))) [P.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime P) ↔
      P ≠ ((maximalIdeal R).comap (constantCoeff : MvPolynomial (Fin 2) R →+* R)).map
        (NodeAlgebra.mk (π ^ n)) := by
  refine ⟨?_, isRegularLocalRing_localization_of_ne hπ n P⟩
  rintro h rfl
  have := (isRegularLocalRing_localization_quotient_X_mul_X_sub_C_pow_iff_of_irreducible hπ n).mp h
  omega

/-- **The node `xy = πⁿ` over a discrete valuation ring is regular exactly when `n ≤ 1`.** For a
uniformizer `π` of a discrete valuation ring `R`, every local ring of `R[x, y] ⧸ (xy - πⁿ)` is
regular exactly when `n ≤ 1`; for `n ≥ 2` the local ring at the origin `(π, x, y)` is not
regular. -/
theorem isRegularRing_pow_iff (hπ : Irreducible π) (n : ℕ) :
    IsRegularRing (NodeAlgebra R (π ^ n)) ↔ n ≤ 1 := by
  have hπm : π ∈ maximalIdeal R := hπ.not_isUnit
  have : IsNoetherianRing (NodeAlgebra R (π ^ n)) := Algebra.FiniteType.isNoetherianRing R _
  refine ⟨fun h ↦ ?_, fun hn ↦ ?_⟩
  · -- for `n ≥ 2`, the local ring at the origin is not regular
    by_contra! hn
    have := (isPrime_map_quotient_X_mul_X_sub_C_pow_iff hπm n).mpr (by omega)
    have := (isRegularLocalRing_localization_quotient_X_mul_X_sub_C_pow_iff_of_irreducible hπ n).mp
      ((isRegularRing_iff.mp h) _)
    omega
  interval_cases n
  · rw [pow_zero]
    exact isRegularRing_of_isUnit isUnit_one
  refine isRegularRing_iff.mpr fun P _ ↦ ?_
  by_cases hP : P = ((maximalIdeal R).comap (constantCoeff : MvPolynomial (Fin 2) R →+* R)).map
    (NodeAlgebra.mk (π ^ 1))
  · subst hP
    exact (isRegularLocalRing_localization_quotient_X_mul_X_sub_C_pow_iff_of_irreducible hπ 1).mpr
      rfl
  · exact isRegularLocalRing_localization_of_ne hπ 1 P hP

end IsDiscreteValuationRing

end NodeAlgebra

end TauCeti
