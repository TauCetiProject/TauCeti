/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.Algebra.Module.DiscreteValuationRing.Basic

/-!
# Localization of a domain at a prime element

Let `ϖ` be a prime element of a domain `A` such that every nonzero element of `A` is divisible by
only finitely many powers of `ϖ`. Then the localization of `A` at the prime ideal `(ϖ)` is a
discrete valuation ring with uniformizer `ϖ`: a nonzero element is `ϖ ^ n y` with `ϖ ∤ y`, and `y`
becomes a unit. No finiteness condition is imposed on `A`; for a Noetherian `A` the hypothesis on
powers of `ϖ` is automatic, and Mathlib has the case of Dedekind domains
(`IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain`).

The hypothesis cannot be dropped. In a valuation ring of rank two whose maximal ideal is generated
by `ϖ`, the localization at `(ϖ)` is the ring itself, which is not a discrete valuation ring.

It follows that a finitely generated `A`-module on which `ϖ` is a nonzerodivisor becomes free after
localization at `(ϖ)`.

## Main results

* `IsLocalization.AtPrime.irreducible_algebraMap_of_prime`: `ϖ` is irreducible in the localization
  at `(ϖ)`.
* `IsLocalization.AtPrime.isDiscreteValuationRing_of_prime`: the localization at `(ϖ)` is a discrete
  valuation ring.
* `IsLocalizedModule.free_of_isSMulRegular_of_prime`: a finitely generated module without
  `ϖ`-torsion becomes free at `(ϖ)`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, proof of Lemma 4.10, where
  `A = A_inf` and `ϖ = p`.
-/

public section

open IsLocalRing

variable {A : Type*} [CommRing A] [IsDomain A] {ϖ : A} [(Ideal.span {ϖ}).IsPrime]
  (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.AtPrime S (Ideal.span {ϖ})]

namespace IsLocalization.AtPrime

/-- A nonzero element `ϖ` generating a prime ideal of a domain is irreducible in the localization at
that ideal. -/
theorem irreducible_algebraMap_of_prime (hϖ : ϖ ≠ 0) : Irreducible (algebraMap A S ϖ) := by
  have hle := (Ideal.span {ϖ}).primeCompl_le_nonZeroDivisors
  have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hle
  have : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S (Ideal.span {ϖ})
  refine IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _
    ((map_ne_zero_iff _ (IsLocalization.injective S hle)).mpr hϖ) ?_
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {ϖ}) S, Ideal.map_span,
    Set.image_singleton]

/-- **Localization at a prime element.** If every nonzero element of a domain `A` is divisible by
only finitely many powers of a nonzero `ϖ` generating a prime ideal, then the localization of `A`
at `(ϖ)` is a discrete valuation ring. The ring `A` need not be Noetherian. -/
theorem isDiscreteValuationRing_of_prime [IsDomain S] (hϖ : ϖ ≠ 0)
    (hfin : ∀ x : A, x ≠ 0 → FiniteMultiplicity ϖ x) : IsDiscreteValuationRing S := by
  refine .ofHasUnitMulPowIrreducibleFactorization
    ⟨algebraMap A S ϖ, irreducible_algebraMap_of_prime S hϖ, fun {x} hx ↦ ?_⟩
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (Ideal.span {ϖ}).primeCompl x
  have ha : a ≠ 0 := by rintro rfl; exact hx (IsLocalization.mk'_zero _)
  -- `a = ϖ ^ n y` with `ϖ ∤ y`, so `y` is a unit of `S`
  obtain ⟨y, hy, hn⟩ := (hfin a ha).exists_eq_pow_mul_and_not_dvd
  have hu : IsUnit (algebraMap A S y) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff S (Ideal.span {ϖ}) y).mpr
      (mt Ideal.mem_span_singleton.mp hn)
  refine ⟨multiplicity ϖ a, (associated_mul_unit_right _ _ hu).trans ?_⟩
  rw [← map_pow, ← map_mul, ← hy, ← IsLocalization.mk'_spec S a s]
  exact associated_mul_unit_left _ _ (IsLocalization.map_units S s)

end IsLocalization.AtPrime

/-- Let `ϖ` be an element of a domain `A` generating a prime ideal, such that every nonzero
element of `A` is divisible by only finitely many powers of `ϖ`. A finitely generated `A`-module on
which `ϖ` is a nonzerodivisor becomes free after localization at `(ϖ)`. -/
theorem IsLocalizedModule.free_of_isSMulRegular_of_prime {M M' : Type*} [AddCommGroup M]
    [Module A M] [Module.Finite A M] [AddCommGroup M'] [Module A M'] [Module S M']
    [IsScalarTower A S M'] (f : M →ₗ[A] M') [IsLocalizedModule (Ideal.span {ϖ}).primeCompl f]
    (hfin : ∀ x : A, x ≠ 0 → FiniteMultiplicity ϖ x) (hM : IsSMulRegular M ϖ) :
    Module.Free S M' := by
  rcases eq_or_ne ϖ 0 with rfl | hϖ
  · -- Multiplication by `0` is injective only on the zero module.
    have : Subsingleton M := ⟨fun x y ↦ hM (by simp)⟩
    have : Subsingleton M' := (IsLocalizedModule.subsingleton_iff
      (Ideal.span {(0 : A)}).primeCompl f).mpr fun m ↦
      ⟨1, one_mem _, Subsingleton.elim _ _⟩
    infer_instance
  have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S
    (Ideal.span {ϖ}).primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing S :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_prime S hϖ hfin
  have : Module.Finite S M' := .of_isLocalizedModule (Ideal.span {ϖ}).primeCompl f
  have : Module.IsTorsionFree S M' :=
    (TauCeti.Module.isTorsionFree_iff_isSMulRegular_of_irreducible
      (IsLocalization.AtPrime.irreducible_algebraMap_of_prime S hϖ)).mpr
      (hM.of_isLocalizedModule S (Ideal.span {ϖ}).primeCompl f)
  infer_instance

end
