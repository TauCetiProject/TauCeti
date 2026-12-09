/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.GoingDown

/-!
# Going down for torsion-free integral algebras

Mathlib proves going down for an integral extension `R ⊆ S` of an integrally closed domain `R`
when `S` is a domain (Stacks, Proposition 10.38.7 (00H8)). This file removes the requirement that
`S` be a domain, replacing injectivity of `R → S` by torsion-freeness of `S` as an `R`-module.

A prime `Q` of `S` contains a minimal prime `𝔭` of `S`. Elements of a minimal prime are zero
divisors, while torsion-freeness makes the image of every nonzero element of `R` a
non-zero-divisor, so `𝔭` lies over the zero ideal of `R`. Thus `S ⧸ 𝔭` is an integral extension
domain of `R`, Mathlib's theorem applies to it, and primes of `S ⧸ 𝔭` pull back to primes of `S`
below `Q`.

Torsion-freeness cannot be dropped. Over an integrally closed local domain `(R, 𝔪)` of
positive dimension, the finite algebra `R × R ⧸ 𝔪` has the prime `R × 0` lying over `𝔪`, and no
smaller prime of `R × R ⧸ 𝔪` lies over `0`. This is the closed-point factor that finite normal
algebras over a local ring must exclude when studying finite étale covers of punctured spectra.

## Main results

* `Algebra.HasGoingDown.of_isIntegral_of_isTorsionFree`: an integral, torsion-free algebra over an
  integrally closed domain satisfies going down.

## References

* [Stacks Project, Proposition 10.38.7](https://stacks.math.columbia.edu/tag/00H8), going down
  for integral extensions of a normal domain.
-/

public section

namespace Algebra.HasGoingDown

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- An integral algebra `S` over an integrally closed domain `R` satisfies going down as soon as
`S` is torsion free as an `R`-module. This generalizes Stacks, Proposition 10.38.7 (00H8), where
`S` is a domain containing `R`. -/
@[stacks 00H8 "for a torsion-free integral algebra, not necessarily a domain"]
instance of_isIntegral_of_isTorsionFree [IsDomain R] [IsIntegrallyClosed R]
    [Algebra.IsIntegral R S] [Module.IsTorsionFree R S] : Algebra.HasGoingDown R S where
  exists_ideal_le_liesOver_of_lt {p} _ Q _ hlt := by
    obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (J := Q) bot_le
    have : P.IsPrime := hP.1.1
    -- The minimal prime `P` lies over `0`: its elements are zero divisors of `S`, while the
    -- nonzero elements of `R` act injectively on `S`.
    have : FaithfulSMul R (S ⧸ P) := (faithfulSMul_iff_algebraMap_injective R _).mpr <|
      (injective_iff_map_eq_zero _).mpr fun r hr ↦ by
        rw [IsScalarTower.algebraMap_apply R S, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem] at hr
        by_contra hr0
        obtain ⟨s, hs, hrs⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hP hr
        exact hs <| (smul_eq_zero_iff_right hr0).mp (by simpa [Algebra.smul_def] using hrs)
    -- Going down holds for the integral extension domain `S ⧸ P`; pull the prime back to `S`.
    let Q' := Q.map (Ideal.Quotient.mk P)
    have : Q'.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hPQ
    have hQ' : Q'.under S = Q := by
      rw [Ideal.under_def, Ideal.Quotient.algebraMap_eq]
      exact Ideal.comap_map_mk hPQ
    have : Q'.LiesOver Q := ⟨hQ'.symm⟩
    obtain ⟨P', hP'Q', _, _⟩ := Ideal.exists_ideal_le_liesOver_of_le (q := Q.under R) Q' hlt.le
    exact ⟨P'.under S, (Ideal.comap_mono hP'Q').trans_eq hQ', inferInstance, inferInstance⟩

end Algebra.HasGoingDown
