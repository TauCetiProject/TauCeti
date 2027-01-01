/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Localizing a prime that survives in a localization

Let `S` be a localization of a commutative semiring `R` at a submonoid `M`. If `P` is a prime of
`S` lying over a prime `q` of `R` (in particular, `P = q S` when `q` is disjoint from `M`), then
any localization `U` of `S` at `P` fitting into a scalar tower `R → S → U` is also a localization
of `R` at `q`, hence canonically `R`-algebra isomorphic to any localization `T` of `R` at `q`.
Mathlib records the contraction-indexed formulation where `q` is syntactically
`p.comap (algebraMap R S)` for a prime `p` of `S` as
`IsLocalization.isLocalization_isLocalization_atPrime_isLocalization`, and the case
`S = Localization M` as `IsLocalization.localizationLocalizationAtPrimeIsoLocalization`; here `q`
is given in advance, and `P` is either assumed to lie over `q` or constructed as `q S`.

## Main results

Here `S` is a localization of `R` at `M`, and in the first two results `U` is a localization of `S`
at `P` forming a scalar tower `R → S → U`.

* `Submonoid.isLocalization_atPrime_of_liesOver`: if a prime `P` of `S` lies over a prime `q` of
  `R`, then `U` is a localization of `R` at `q`.
* `Submonoid.algEquivAtPrimeOfLiesOver`: if a prime `P` of `S` lies over a prime `q` of `R` and
  `T` is a localization of `R` at `q`, then `T ≃ₐ[R] U` canonically. It is the map of localizations
  induced by `R → S` (`Submonoid.algEquivAtPrimeOfLiesOver_toRingHom`).
* `Submonoid.exists_algEquiv_localization_atPrime`: for a prime `q` of `R` disjoint from `M` and
  any localization `T` of `R` at `q`, there is a prime `P` of `S` lying over `q` with
  `T ≃ₐ[R] Localization.AtPrime P`.
-/

public section

open IsLocalization

namespace Submonoid

variable {R : Type*} [CommSemiring R] (M : Submonoid R) {S : Type*} [CommSemiring S]
  [Algebra R S] [IsLocalization M S]

include M in
/-- If `S` is a localization of `R` at `M`, `P` is a prime of `S` lying over a prime `q` of `R`,
and `U` is a localization of `S` at `P` compatibly with the `R`-algebra structure, then `U` is a
localization of `R` at `q`. -/
theorem isLocalization_atPrime_of_liesOver (U : Type*) [CommSemiring U] [Algebra R U]
    [Algebra S U] [IsScalarTower R S U] (q : Ideal R) [q.IsPrime] (P : Ideal S) [P.IsPrime]
    [P.LiesOver q] [IsLocalization.AtPrime U P] :
    IsLocalization.AtPrime U q := by
  have h : (P.comap (algebraMap R S)).primeCompl = q.primeCompl := by
    ext x
    simp [← Ideal.over_def P q]
  rw [IsLocalization.AtPrime, ← h]
  exact isLocalization_isLocalization_atPrime_isLocalization M U P

include M in
/-- If `S` is a localization of `R` at `M`, `P` is a prime of `S` lying over a prime `q` of `R`,
`T` is a localization of `R` at `q`, and `U` is a localization of `S` at `P` compatibly with the
`R`-algebra structure, then `T` and `U` are canonically isomorphic as `R`-algebras. -/
noncomputable def algEquivAtPrimeOfLiesOver (T U : Type*) [CommSemiring T] [Algebra R T]
    [CommSemiring U] [Algebra R U] [Algebra S U] [IsScalarTower R S U]
    (q : Ideal R) [q.IsPrime] [IsLocalization.AtPrime T q]
    (P : Ideal S) [P.IsPrime] [P.LiesOver q] [IsLocalization.AtPrime U P] :
    T ≃ₐ[R] U :=
  haveI := M.isLocalization_atPrime_of_liesOver U q P
  IsLocalization.algEquiv q.primeCompl T U

/-- As a ring homomorphism, `Submonoid.algEquivAtPrimeOfLiesOver` is the map of localizations
induced by `algebraMap R S`. -/
theorem algEquivAtPrimeOfLiesOver_toRingHom (T U : Type*) [CommSemiring T] [Algebra R T]
    [CommSemiring U] [Algebra R U] [Algebra S U] [IsScalarTower R S U]
    (q : Ideal R) [q.IsPrime] [IsLocalization.AtPrime T q]
    (P : Ideal S) [P.IsPrime] [P.LiesOver q] [IsLocalization.AtPrime U P] :
    ((M.algEquivAtPrimeOfLiesOver T U q P : T ≃ₐ[R] U) : T →+* U) =
      IsLocalization.map U (algebraMap R S)
        (Localization.le_comap_primeCompl_iff.mpr (Ideal.over_def P q).ge) :=
  (map_unique _ _ fun r ↦ by simp [← IsScalarTower.algebraMap_apply R S U]).symm

/-- `Submonoid.algEquivAtPrimeOfLiesOver` sends a fraction `x / y` of `T` to the fraction in `U` of
the images of `x` and `y` in `S`. -/
@[simp]
theorem algEquivAtPrimeOfLiesOver_mk' (T U : Type*) [CommSemiring T] [Algebra R T]
    [CommSemiring U] [Algebra R U] [Algebra S U] [IsScalarTower R S U]
    (q : Ideal R) [q.IsPrime] [IsLocalization.AtPrime T q]
    (P : Ideal S) [P.IsPrime] [P.LiesOver q] [IsLocalization.AtPrime U P]
    (x : R) (y : q.primeCompl) :
    M.algEquivAtPrimeOfLiesOver T U q P (mk' T x y) =
      mk' U (algebraMap R S x) (⟨algebraMap R S y,
        by simpa only [Ideal.mem_primeCompl_iff, ← Ideal.mem_under, ← Ideal.over_def P q]
          using y.property⟩ : P.primeCompl) :=
  congr($(M.algEquivAtPrimeOfLiesOver_toRingHom T U q P) (mk' T x y)).trans (map_mk' _ x y)

/-- The inverse of `Submonoid.algEquivAtPrimeOfLiesOver` sends the fraction in `U` of the images in
`S` of `x` and `y` to the fraction `x / y` of `T`. -/
@[simp]
theorem algEquivAtPrimeOfLiesOver_symm_mk' (T U : Type*) [CommSemiring T] [Algebra R T]
    [CommSemiring U] [Algebra R U] [Algebra S U] [IsScalarTower R S U]
    (q : Ideal R) [q.IsPrime] [IsLocalization.AtPrime T q]
    (P : Ideal S) [P.IsPrime] [P.LiesOver q] [IsLocalization.AtPrime U P]
    (x : R) (y : q.primeCompl) :
    (M.algEquivAtPrimeOfLiesOver T U q P).symm
        (mk' U (algebraMap R S x) (⟨algebraMap R S y,
          by simpa only [Ideal.mem_primeCompl_iff, ← Ideal.mem_under, ← Ideal.over_def P q]
            using y.property⟩ : P.primeCompl)) =
      mk' T x y := by
  rw [AlgEquiv.symm_apply_eq, algEquivAtPrimeOfLiesOver_mk']

variable (S) in
/-- If `S` is a localization of `R` at `M`, `q` is a prime of `R` disjoint from `M`, and `T` is a
localization of `R` at `q`, then there is a prime `P` of `S` lying over `q` (namely `q S`) such
that `T` is isomorphic to `S_P` as an `R`-algebra. -/
theorem exists_algEquiv_localization_atPrime (T : Type*) [CommSemiring T] [Algebra R T]
    (q : Ideal R) [q.IsPrime] [IsLocalization.AtPrime T q] (hq : Disjoint (M : Set R) q) :
    ∃ (P : Ideal S) (_ : P.IsPrime), P.under R = q ∧
      Nonempty (T ≃ₐ[R] Localization.AtPrime P) := by
  let P := q.map (algebraMap R S)
  have : P.IsPrime := isPrime_of_isPrime_disjoint M S q ‹_› hq
  have : P.LiesOver q := liesOver_map_of_isPrime_disjoint M S hq
  exact ⟨P, inferInstance, under_map_of_isPrime_disjoint M S ‹_› hq,
    ⟨M.algEquivAtPrimeOfLiesOver T (Localization.AtPrime P) q P⟩⟩

end Submonoid
