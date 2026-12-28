/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Localizing a prime that survives in a localization

Let `S` be a localization of `R` at a submonoid `M`. If `P` is a prime of `S` lying over a prime
`q` of `R` (in particular, `P = q S` when `q` is disjoint from `M`), then any localization of `S`
at `P` is also a localization of `R` at `q`, compatibly with the `R`-algebra structure. Mathlib
records the converse direction, starting from a prime `p` of `S` and its contraction
`p.comap (algebraMap R S)`, as `IsLocalization.isLocalization_isLocalization_atPrime_isLocalization`
and `IsLocalization.localizationLocalizationAtPrimeIsoLocalization`.

## Main results

* `IsLocalization.isLocalization_atPrime_of_liesOver`: if `P` is a prime of `S` lying over `q`,
  then any localization of `S` at `P` is a localization of `R` at `q`.
* `IsLocalization.isLocalization_atPrime_of_atPrime_map`: if `q S` is prime in `S`, then any
  localization of `S` at `q S` is a localization of `R` at `q`.
* `IsLocalization.exists_algEquiv_localization_atPrime`: for a prime `q` of `R` disjoint from `M`
  and any localization `T` of `R` at `q`, there is a prime `P` of `S` lying over `q` with
  `T ≃ₐ[R] S_P`.
-/

public section

namespace IsLocalization

variable {R : Type*} [CommSemiring R] (M : Submonoid R) {S : Type*} [CommSemiring S]
  [Algebra R S] [IsLocalization M S] (T : Type*) [CommSemiring T] [Algebra R T]

include M in
/-- If `S` is a localization of `R` at `M`, `P` is a prime of `S` lying over a prime `q` of `R`,
and `T` is a localization of `S` at `P` compatibly with the `R`-algebra structure, then `T` is a
localization of `R` at `q`. -/
theorem isLocalization_atPrime_of_liesOver [Algebra S T] [IsScalarTower R S T]
    (q : Ideal R) [q.IsPrime] (P : Ideal S) [P.IsPrime] [P.LiesOver q]
    [IsLocalization.AtPrime T P] :
    IsLocalization.AtPrime T q := by
  have h : (P.comap (algebraMap R S)).primeCompl = q.primeCompl := by
    ext x
    simp [← Ideal.over_def P q]
  rw [IsLocalization.AtPrime, ← h]
  exact isLocalization_isLocalization_atPrime_isLocalization M T P

variable (S)

include M in
/-- If `S` is a localization of `R` at `M`, `q` is a prime of `R` whose extension `q S` is prime,
and `T` is a localization of `S` at `q S` compatibly with the `R`-algebra structure, then `T` is a
localization of `R` at `q`. -/
theorem isLocalization_atPrime_of_atPrime_map [Algebra S T] [IsScalarTower R S T]
    (q : Ideal R) [q.IsPrime] [(q.map (algebraMap R S)).IsPrime]
    [IsLocalization.AtPrime T (q.map (algebraMap R S))] :
    IsLocalization.AtPrime T q := by
  have hq : Disjoint (M : Set R) q :=
    ((isPrime_iff_isPrime_disjoint M S _).mp ‹_›).2.mono_right Ideal.le_comap_map
  have := liesOver_map_of_isPrime_disjoint M S hq
  exact isLocalization_atPrime_of_liesOver M T q (q.map (algebraMap R S))

/-- If `S` is a localization of `R` at `M`, `q` is a prime of `R` disjoint from `M`, and `T` is a
localization of `R` at `q`, then there is a prime `P` of `S` lying over `q` (namely `q S`) such
that `T` is isomorphic to `S_P` as an `R`-algebra. -/
theorem exists_algEquiv_localization_atPrime (q : Ideal R) [q.IsPrime]
    [IsLocalization.AtPrime T q] (hq : Disjoint (M : Set R) q) :
    ∃ (P : Ideal S) (_ : P.IsPrime), P.under R = q ∧
      Nonempty (T ≃ₐ[R] Localization.AtPrime P) := by
  let P := q.map (algebraMap R S)
  have : P.IsPrime := isPrime_of_isPrime_disjoint M S q ‹_› hq
  have : IsLocalization.AtPrime (Localization.AtPrime P) q :=
    isLocalization_atPrime_of_atPrime_map M S (Localization.AtPrime P) q
  exact ⟨P, inferInstance, under_map_of_isPrime_disjoint M S ‹_› hq,
    ⟨algEquiv q.primeCompl T (Localization.AtPrime P)⟩⟩

end IsLocalization
