/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Nagata
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Localization.Algebra
import TauCeti.RingTheory.IntegralClosure.MvPolynomial
import TauCeti.RingTheory.Japanese.QuasiFinite
import TauCeti.RingTheory.Polynomial.ContentIdeal
import TauCeti.RingTheory.Polynomial.Primitive
import TauCeti.RingTheory.QuasiFinite.Polynomial
import TauCeti.RingTheory.UniversallyJapanese

/-!
# Polynomial rings over Japanese principal ideal domains are Nagata

Let `R` be a principal ideal domain which is Japanese, for instance `ℤ`.
Then `R[X]` is a Nagata ring (`TauCeti.Ring.IsNagata.polynomial_of_isPrincipalIdealRing`): the
quotient `R[X] ⧸ P` by every prime ideal `P` is a Japanese domain. There are three cases.

* If `P = 0`, the quotient is `R[X]`, which is Japanese because `R` is.
* If `P` meets `R` in a nonzero ideal `q`, then `q` is maximal and `R[X] ⧸ P` is a domain of finite
  type over the field `R ⧸ q`.
* Otherwise `P` contains a primitive polynomial. It does not vanish modulo any prime of `R`, so
  `R[X] ⧸ P` is quasi-finite over `R`, and it contains `R`.

The property passes from `R` to its localizations
(`TauCeti.Ring.IsNagata.polynomial_of_isLocalization`).

The conclusion holds for every Nagata ring `R`, but the general statement needs that Nagata rings
are universally Japanese, which is not used here.

## References

* [Stacks Project, Section 10.162 (032E)](https://stacks.math.columbia.edu/tag/032E)
-/

public section

open Polynomial

universe u

namespace TauCeti.Ring

variable {R : Type u} [CommRing R]

/-- If `R[X]` is Nagata, then so is the polynomial ring over every localization `S` of `R`. -/
theorem IsNagata.polynomial_of_isLocalization [IsNagata R[X]] (M : Submonoid R) (S : Type*)
    [CommRing S] [Algebra R S] [IsLocalization M S] : IsNagata S[X] :=
  let _ : Algebra R[X] S[X] := Polynomial.algebra R S
  have := Polynomial.isLocalization M S
  .of_isLocalization (M.map C) _

/-- If `R[X]` is Nagata, then so is the polynomial ring over `Localization M`. -/
instance IsNagata.polynomial_localization [IsNagata R[X]] (M : Submonoid R) :
    IsNagata (Localization M)[X] :=
  .polynomial_of_isLocalization M _

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- **The polynomial ring over a Japanese principal ideal domain is Nagata.** This applies to `ℤ`,
to its localizations, and to every principal ideal domain with perfect fraction field. -/
instance (priority := 100) IsNagata.polynomial_of_isPrincipalIdealRing [IsJapanese R] :
    IsNagata R[X] where
  isJapanese_quotient P hP := by
    by_cases h0 : P = ⊥
    · subst h0
      exact (RingEquiv.quotientBot R[X]).symm.isJapanese
    by_cases hR : P.under R = ⊥
    · obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid R) := inferInstance
      obtain ⟨f, hfP, hf⟩ := Ideal.exists_isPrimitive_mem h0 (by rwa [← algebraMap_eq])
      have : Algebra.QuasiFinite R (R[X] ⧸ P) :=
        .quotient_of_forall_map_residueField_ne_zero hfP fun _ _ ↦
          map_ne_zero_of_contentIdeal_eq_top (isPrimitive_iff_contentIdeal_eq_top f |>.mp hf) _
      have : FaithfulSMul R (R[X] ⧸ P) := by
        rw [faithfulSMul_iff_algebraMap_injective, injective_iff_map_eq_zero]
        intro a ha
        rw [IsScalarTower.algebraMap_apply R R[X] (R[X] ⧸ P), Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem] at ha
        rwa [← Ideal.mem_bot, ← hR, Ideal.mem_comap]
      exact .of_quasiFinite R _
    · have hq : (P.under R).IsMaximal := IsPrime.to_maximal_ideal hR
      have : IsUniversallyJapanese (R ⧸ P.under R) :=
        letI := Ideal.Quotient.field (P.under R)
        .of_field _
      have : Algebra.FiniteType (R ⧸ P.under R) (R[X] ⧸ P) :=
        .of_restrictScalars_finiteType R _ _
      exact IsUniversallyJapanese.isJapanese (R ⧸ P.under R) (R[X] ⧸ P)

end TauCeti.Ring
