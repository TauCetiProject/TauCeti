/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Integrality of scaled roots

If `x` is a root of a monic polynomial `p = ∑ aᵢ Xⁱ` of degree `d` over `R`, then `r x` is a root of
the monic polynomial `∑ aᵢ rᵈ⁻ⁱ Xⁱ`, obtained from `p` by scaling its roots by `r`. Hence `r x` is
integral over any ring `A` over which every coefficient `aᵢ rᵈ⁻ⁱ` with `i < d` is integral
(`Polynomial.isIntegral_algebraMap_mul_of_aeval_eq_zero`).

For the element `r = tⁿ` of `R[t]` this says that `x tⁿ` is integral over `A` if all `aᵢ tⁿ⁽ᵈ⁻ⁱ⁾`
are (`Polynomial.isIntegral_monomial_of_eval_eq_zero`). For the Rees algebra `A = R[It]` this is the
easy half of the description of the integral closure of `R[It]` in `R[t]`.

The roots of a monic polynomial are integral, so a monic polynomial over `R` that splits in an
`R`-algebra `S` already splits over the integral closure of `R` in `S`
(`Polynomial.Splits.map_integralClosure`).

The coefficients of a monic polynomial over a domain that divides a nonzero, not necessarily monic,
polynomial over `R` are algebraic over `R` (`Polynomial.Monic.isAlgebraic_coeff_of_dvd`). The same
argument, for algebraic power series, is `COMB.PowerSeries.coeff_mem_of_dvd` in B. Braams,
`lean-COMB` (<https://github.com/bjbraams/lean-COMB>, commit
`8341dccc7961c058876b8a833a1184b43e45faef`, Apache 2.0), file `COMB/DFinite/Diagonal.lean`.
-/

public section

namespace Polynomial

/-- Let `x` be a root in an `R`-algebra `B` of a monic polynomial `p` of degree `d` over `R`, and
let `r ∈ R`. If `aᵢ r ^ (d - i)` is integral over `A` for every `i < d`, where `aᵢ` is the
coefficient of `X ^ i` in `p`, then `r x` is integral over `A`. -/
theorem isIntegral_algebraMap_mul_of_aeval_eq_zero {A R B : Type*} [CommRing A] [CommRing R]
    [Ring B] [Algebra A R] [Algebra R B] [Algebra A B] [IsScalarTower A R B] {p : R[X]}
    (hp : p.Monic) {x : B} (hx : aeval x p = 0) {r : R}
    (hcoeff : ∀ i < p.natDegree, IsIntegral A (p.coeff i * r ^ (p.natDegree - i))) :
    IsIntegral A (algebraMap R B r * x) := by
  have hint (i : ℕ) : IsIntegral A ((p.scaleRoots r).coeff i) := by
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i p.natDegree with hi | rfl | hi
    · exact hcoeff i hi
    · simpa [hp.coeff_natDegree] using isIntegral_one
    · simpa [coeff_eq_zero_of_natDegree_lt hi] using isIntegral_zero
  -- the scaled polynomial has coefficients in the integral closure of `A` in `R`, whose
  -- `algebraMap` to `R` is by definition the inclusion
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic
    (f := algebraMap (integralClosure A R) R)
    ((lifts_iff_coeff_lifts _).2 fun i ↦ ⟨⟨_, hint i⟩, rfl⟩)
    ((monic_scaleRoots_iff r).2 hp)
  refine isIntegral_trans (A := integralClosure A R) _ ⟨q, hqm, ?_⟩
  rw [← aeval_def, ← aeval_map_algebraMap R, hq]
  exact scaleRoots_aeval_eq_zero hx

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra A R[X]]

/-- If `x` is a root of a monic polynomial `p` of degree `d` and each `aᵢ tⁿ⁽ᵈ⁻ⁱ⁾` is integral
over `A`, where `aᵢ` is the coefficient of `X ^ i` in `p`, then `x tⁿ` is integral over `A`: it is
a root of the monic polynomial obtained from `p` by scaling its roots by `tⁿ`. -/
theorem isIntegral_monomial_of_eval_eq_zero {x : R} {n : ℕ} {p : R[X]} (hp : p.Monic)
    (hx : p.eval x = 0)
    (hcoeff : ∀ i, IsIntegral A (monomial (n * (p.natDegree - i)) (p.coeff i))) :
    IsIntegral A (monomial n x : R[X]) := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim (0 : R[X]) (monomial n x) ▸ isIntegral_zero
  have h := isIntegral_algebraMap_mul_of_aeval_eq_zero (A := A) (B := R[X]) (hp.map C)
    (x := C x) (r := X ^ n) (by simp [aeval_def, eval₂_map, eval₂_at_apply, hx]) fun i _ ↦ by
      rw [hp.natDegree_map, coeff_map, ← pow_mul, C_mul_X_pow_eq_monomial]
      exact hcoeff i
  rwa [Algebra.algebraMap_self_apply, X_pow_mul_C, C_mul_X_pow_eq_monomial] at h

/-- **A monic polynomial that splits splits over the integral closure.** If a monic polynomial `q`
over `R` splits in an `R`-algebra `S`, it splits over the integral closure of `R` in `S`, since the
roots of its linear factors are integral over `R`. -/
theorem Splits.map_integralClosure {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {q : R[X]}
    (hq : q.Monic) (hqs : (q.map (algebraMap R S)).Splits) :
    (q.map (algebraMap R (integralClosure R S))).Splits := by
  obtain ⟨m, hm⟩ := splits_iff_exists_multiset.mp hqs
  rw [(hq.map _).leadingCoeff, C_1, one_mul] at hm
  have hint (a : S) (ha : a ∈ m) : IsIntegral R a := ⟨q, hq, by
    rw [← eval_map, hm, eval_multiset_prod]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨_, Multiset.mem_map_of_mem _ ha, by simp⟩)⟩
  refine splits_iff_exists_multiset.mpr
    ⟨m.attach.map fun a : {x // x ∈ m} ↦ ⟨a.val, hint a.val a.property⟩, ?_⟩
  rw [(hq.map _).leadingCoeff, C_1, one_mul]
  refine map_injective _ (FaithfulSMul.algebraMap_injective (integralClosure R S) S) ?_
  rw [map_map, ← IsScalarTower.algebraMap_eq, hm, Polynomial.map_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  conv_lhs => rw [← Multiset.attach_map_val m, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a _ ↦ ?_
  simp

/-- **The coefficients of a monic factor are algebraic.** Let `S` be a domain and an `R`-algebra. If
a monic polynomial `q` over `S` divides the image of a nonzero polynomial `p` over `R`, then the
coefficients of `q` are algebraic over `R`. If `p` is monic they are integral, by Mathlib's
`Polynomial.isIntegral_coeff_of_dvd`. -/
theorem Monic.isAlgebraic_coeff_of_dvd {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain S] [Algebra R S] {p : R[X]} {q : S[X]} (hq : q.Monic) (hp : p ≠ 0)
    (h : q ∣ p.map (algebraMap R S)) (i : ℕ) : IsAlgebraic R (q.coeff i) := by
  by_cases hinj : Function.Injective (algebraMap R S)
  · have := hinj.isDomain
    have := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
    let K := FractionRing R
    let L := FractionRing S
    let : Algebra K L := FractionRing.liftAlgebra R L
    have hp' : p.map (algebraMap R K) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective R K)).mpr hp
    have hdvd : q.map (algebraMap S L) ∣
        (p.map (algebraMap R K) * C (p.map (algebraMap R K)).leadingCoeff⁻¹).map
          (algebraMap K L) := by
      rw [Polynomial.map_mul, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
        IsScalarTower.algebraMap_eq R S L, ← Polynomial.map_map]
      exact (Polynomial.map_dvd _ h).mul_right _
    have hint := isIntegral_coeff_of_dvd _ _ (monic_mul_leadingCoeff_inv hp') (hq.map _) hdvd i
    rw [coeff_map] at hint
    exact (isAlgebraic_algebraMap_iff (IsFractionRing.injective S L)).mp
      ((IsFractionRing.isAlgebraic_iff R K L).mpr hint.isAlgebraic)
  · have := Algebra.isAlgebraic_of_not_injective hinj
    exact Algebra.IsAlgebraic.isAlgebraic _

end Polynomial
