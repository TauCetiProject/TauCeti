/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Iwasawa.Char.Divisorial

import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# Specializing principal majorants of characteristic ideals

Characteristic ideals do not commute with base change: for `A = ℤ_p⟦T⟧` and the residue field
`M = A ⧸ (p, T)`, the module `M` is pseudo-null, so `Ch_A(M) = A`, while `M ⧸ T M = 𝔽_p` has
characteristic ideal `(p)` over `A ⧸ (T) = ℤ_p`. What does survive specialization is a principal
majorant. If `(f) ⊇ Ch_A(M)` and `A → B` is a map to a noetherian normal domain over which
`N = B ⊗_A M` is torsion, then `(f_B) ⊇ Ch_B(N)`, where `f_B` is the image of `f` in `B`: the
image of `f` divides the characteristic ideal of the specialized module.

The proof runs through Fitting ideals. Over a noetherian normal domain `Ch_A(M)` is the divisorial
hull of `Fitt₀(M)` (`TauCeti.Iwasawa.divisorialCharIdeal_eq_iInf_comap_map_fittingIdeal`), so
`Fitt₀(M) ≤ Ch_A(M) ≤ (f)`. Fitting ideals commute with base change, giving
`Fitt₀(N) = Fitt₀(M) B ≤ (f_B)`. Finally a nonzero principal ideal of the noetherian normal domain
`B` is divisorial (`TauCeti.span_singleton_eq_iInf_comap_map`), so it contains the divisorial hull
`Ch_B(N)` of `Fitt₀(N)`. Torsion of `N` forces `Fitt₀(N) ≠ 0`, hence `f_B ≠ 0`.

A specialization at which `f` vanishes is excluded by the torsion hypothesis on `N` and gives no
information. Over a unique factorization domain `Ch_A(M)` is itself principal, so in that case
`Ch_B(N) ≤ Ch_A(M) B`.

## Main results

* `TauCeti.Iwasawa.divisorialCharIdeal_le_span_singleton_iff`: over a noetherian normal domain,
  a principal ideal contains `Ch_A(M)` exactly when it contains `Fitt₀(M)`.
* `IsBaseChange.divisorialCharIdeal_le_span_singleton`: the principal majorant `(f) ⊇ Ch_A(M)`
  specializes to `(f_B) ⊇ Ch_B(B ⊗_A M)`.
* `IsBaseChange.divisorialCharIdeal_le_map_divisorialCharIdeal`: over a unique factorization
  domain, `Ch_B(B ⊗_A M) ≤ Ch_A(M) B`.
* `TauCeti.Iwasawa.divisorialCharIdeal_quotient_smul_top_le_span_singleton` and
  `TauCeti.Iwasawa.divisorialCharIdeal_quotient_smul_top_le_map`: the same for the specialization
  `M ⧸ 𝔞 M` along a prime `𝔞` with normal quotient `A ⧸ 𝔞`.

## References

* C. Skinner and E. Urban, *The Iwasawa main conjectures for GL₂*, Invent. Math. 195 (2014),
  Corollary 3.2.9 and Proposition 3.2.11.
-/

public section

open Ideal Module

namespace TauCeti.Iwasawa

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]

/-- Over a noetherian normal domain, a principal ideal contains the divisorial characteristic
ideal of a finitely generated torsion module exactly when it contains its zeroth Fitting ideal. -/
theorem divisorialCharIdeal_le_span_singleton_iff [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (hM : IsTorsion A M) {f : A} :
    divisorialCharIdeal A M ≤ span {f} ↔ fittingIdeal A M 0 ≤ span {f} := by
  refine ⟨fittingIdeal_le_divisorialCharIdeal.trans, fun h ↦ ?_⟩
  -- a torsion module has nonzero `Fitt₀`, so `f ≠ 0` and `(f)` is divisorial
  have hf : f ≠ 0 := by
    rintro rfl
    exact (fittingIdeal_zero_ne_bot_iff_isTorsion.mpr hM) (le_bot_iff.mp (by simpa using h))
  exact divisorialCharIdeal_le_of_fittingIdeal_le hM (span_singleton_eq_iInf_comap_map hf).ge h

end TauCeti.Iwasawa

namespace IsBaseChange

open TauCeti TauCeti.Iwasawa

variable {A B M N : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsDomain B]
  [IsNoetherianRing B] [IsIntegrallyClosed B] [AddCommGroup M] [Module A M] [Module.Finite A M]
  [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] {φ : M →ₗ[A] N}

/-- **Principal majorants of the Fitting ideal specialize to the characteristic ideal.** Let
`φ : M → N` exhibit `N` as the base change of a finite `A`-module `M` to a noetherian normal
domain `B`, with `N` torsion over `B`. If `Fitt₀(M) ≤ (f)`, then `Ch_B(N) ≤ (f_B)`, where `f_B` is
the image of `f` in `B`. -/
theorem divisorialCharIdeal_le_span_singleton_of_fittingIdeal_le (hφ : IsBaseChange B φ)
    (hN : IsTorsion B N) {f : A} (hf : fittingIdeal A M 0 ≤ span {f}) :
    divisorialCharIdeal B N ≤ span {algebraMap A B f} := by
  have : Module.Finite B N := Module.Finite.equiv hφ.equiv
  rw [divisorialCharIdeal_le_span_singleton_iff hN, hφ.fittingIdeal_eq_map,
    ← Set.image_singleton, ← map_span]
  exact map_mono hf

/-- **Specialization of a principal majorant of the characteristic ideal.** Let `φ : M → N`
exhibit `N` as the base change of a finitely generated module `M` over a noetherian normal domain
`A` to a noetherian normal domain `B`, with `N` torsion over `B`. If `Ch_A(M) ≤ (f)`, then
`Ch_B(N) ≤ (f_B)`: the image of `f` divides the characteristic ideal of `N`. Skinner–Urban,
Corollary 3.2.9. -/
theorem divisorialCharIdeal_le_span_singleton [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (hφ : IsBaseChange B φ) (hN : IsTorsion B N) {f : A}
    (hf : divisorialCharIdeal A M ≤ span {f}) :
    divisorialCharIdeal B N ≤ span {algebraMap A B f} :=
  hφ.divisorialCharIdeal_le_span_singleton_of_fittingIdeal_le hN
    (fittingIdeal_le_divisorialCharIdeal.trans hf)

/-- **Specialization of characteristic ideals over a unique factorization domain.** Let
`φ : M → N` exhibit `N` as the base change of a finitely generated module `M` over a noetherian
unique factorization domain `A` to a noetherian normal domain `B`, with `N` torsion over `B`.
Then `Ch_B(N) ≤ Ch_A(M) B`: the image of a characteristic generator of `M` divides the
characteristic ideal of `N`. -/
theorem divisorialCharIdeal_le_map_divisorialCharIdeal [IsDomain A] [IsNoetherianRing A]
    [UniqueFactorizationMonoid A] (hφ : IsBaseChange B φ) (hN : IsTorsion B N) :
    divisorialCharIdeal B N ≤ (divisorialCharIdeal A M).map (algebraMap A B) := by
  obtain ⟨_, -, hchar⟩ := exists_prime_charIdeal_eq_span_prod (A := A) (M := M)
  rw [divisorialCharIdeal_eq_charIdeal (A := A), hchar, map_span, Set.image_singleton]
  exact hφ.divisorialCharIdeal_le_span_singleton hN
    (divisorialCharIdeal_eq_charIdeal.trans hchar).le

end IsBaseChange

namespace TauCeti.Iwasawa

variable {A M : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [AddCommGroup M]
  [Module A M] [Module.Finite A M] (𝔞 : Ideal A) [𝔞.IsPrime] [IsIntegrallyClosed (A ⧸ 𝔞)]

/-- **Specializing a principal majorant along a prime.** Let `M` be a finitely generated module
over a noetherian normal domain `A` and `𝔞` a prime of `A` with `A ⧸ 𝔞` normal and `M ⧸ 𝔞 M`
torsion over `A ⧸ 𝔞`. If `Ch_A(M) ≤ (f)`, then `Ch_{A ⧸ 𝔞}(M ⧸ 𝔞 M) ≤ (f mod 𝔞)`.
Skinner–Urban, Corollary 3.2.9. -/
theorem divisorialCharIdeal_quotient_smul_top_le_span_singleton [IsIntegrallyClosed A]
    (hM : IsTorsion (A ⧸ 𝔞) (M ⧸ 𝔞 • (⊤ : Submodule A M))) {f : A}
    (hf : divisorialCharIdeal A M ≤ span {f}) :
    divisorialCharIdeal (A ⧸ 𝔞) (M ⧸ 𝔞 • (⊤ : Submodule A M)) ≤
      span {Ideal.Quotient.mk 𝔞 f} :=
  (𝔞.isBaseChange_mkQ_smul_top M).divisorialCharIdeal_le_span_singleton hM hf

/-- **Specializing the characteristic ideal along a prime of a unique factorization domain.**
Let `M` be a finitely generated module over a noetherian unique factorization domain `A` and `𝔞`
a prime of `A` with `A ⧸ 𝔞` normal and `M ⧸ 𝔞 M` torsion over `A ⧸ 𝔞`. Then
`Ch_{A ⧸ 𝔞}(M ⧸ 𝔞 M) ≤ Ch_A(M) mod 𝔞`. Skinner–Urban, Corollary 3.2.9. -/
theorem divisorialCharIdeal_quotient_smul_top_le_map [UniqueFactorizationMonoid A]
    (hM : IsTorsion (A ⧸ 𝔞) (M ⧸ 𝔞 • (⊤ : Submodule A M))) :
    divisorialCharIdeal (A ⧸ 𝔞) (M ⧸ 𝔞 • (⊤ : Submodule A M)) ≤
      (divisorialCharIdeal A M).map (Ideal.Quotient.mk 𝔞) :=
  (𝔞.isBaseChange_mkQ_smul_top M).divisorialCharIdeal_le_map_divisorialCharIdeal hM

end TauCeti.Iwasawa
