/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import TauCeti.RingTheory.Ideal.IntegralClosure
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import TauCeti.RingTheory.Polynomial.IsIntegral

/-!
# Integral closure of ideals along integral extensions

Let `S` be an integral algebra over a commutative ring `R` and `I` an ideal of `R`. The integral
closure of the extended ideal `I S` consists of the `x ∈ S` satisfying an equation
`x ^ d + a₁ x ^ (d - 1) + ⋯ + a_d = 0` whose coefficients `aᵢ ∈ I ^ i` lie in the base ring `R`
(`Ideal.mem_integralClosure_map_algebraMap_iff`). So the two natural readings of "`x` is integral
over `I`" agree for `x ∈ S`. Consequently, if moreover `R → S` is injective, then
`(I S)‾ ∩ R = I‾` and `√(I S) ∩ R = √I`.

The proof is transitivity of integrality for Rees algebras: `S[(I S)t]` is integral over `R[It]`.
It extends the result for elements of `I S`, Mathlib's
`Polynomial.exists_monic_aeval_eq_zero_forall_mem_pow_of_mem_map` (Andrew Yang, in
`Mathlib/RingTheory/IntegralClosure/Algebra/Ideal.lean`), to elements integral over `I S`, and
follows the proof given there.

## Main results

* `Ideal.mem_integralClosure_map_algebraMap_iff`: integral dependence on `I S` has coefficients in
  the powers of `I`.
* `Ideal.comap_integralClosure_map_of_isIntegral`: `(I S)‾ ∩ R = I‾`.
* `Ideal.comap_radical_map_of_isIntegral`: `√(I S) ∩ R = √I`.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Proposition 1.6.1.
-/

public section

open Polynomial

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {I : Ideal R}

attribute [local instance] Polynomial.algebra in
/-- For an integral `R`-algebra `S`, an element `x ∈ S` is integral over the extended ideal `I S`
if and only if it is a root of a monic polynomial over `R` whose coefficient of `X ^ i` lies in
`I ^ (natDegree - i)`. -/
theorem mem_integralClosure_map_algebraMap_iff [Algebra.IsIntegral R S] {x : S} :
    x ∈ (I.map (algebraMap R S)).integralClosure ↔
      ∃ p : R[X], p.Monic ∧ (∀ i, p.coeff i ∈ I ^ (p.natDegree - i)) ∧ aeval x p = 0 := by
  refine ⟨fun hx ↦ ?_, fun ⟨p, hp, hpI, hpx⟩ ↦ ?_⟩
  · obtain ⟨q, hq, hqI, hqx⟩ := isIntegralElem_iff.mp (mem_integralClosure_iff.mp hx)
    -- `A` is the Rees algebra `R[It]`; the monomials `y tᵏ` with `y ∈ I ^ k S` are integral
    -- over it.
    let A : Subalgebra R R[X] := Algebra.adjoin R {C r * X | r ∈ I}
    have hA : A = reesAlgebra I := by
      rw [← adjoin_monomial_eq_reesAlgebra]
      exact congrArg (Algebra.adjoin R) (by ext f; simp [C_mul_X_eq_monomial])
    have hmon (k : ℕ) (y : S) (hy : y ∈ (I ^ k).map (algebraMap R S)) :
        IsIntegral A (monomial k y : S[X]) := by
      obtain ⟨p, hp, hpy, hpI⟩ := exists_monic_aeval_eq_zero_forall_mem_pow_of_mem_map hy
      cases subsingleton_or_nontrivial S
      · simp [Subsingleton.elim y 0, isIntegral_zero]
      refine isIntegral_monomial_of_eval_eq_zero (hp.map (algebraMap R S))
        (by rwa [eval_map_algebraMap]) fun i ↦ ?_
      rw [hp.natDegree_map, coeff_map]
      simpa using isIntegral_algebraMap (R := A) (A := S[X])
        (x := ⟨monomial (k * (p.natDegree - i)) (p.coeff i),
          hA ▸ reesAlgebra.monomial_mem.mpr (pow_mul I k _ ▸ hpI i)⟩)
    obtain ⟨p, hp, hpx, hpI⟩ := exists_monic_aeval_eq_zero_forall_mem_pow_of_isIntegral (I := I)
      (x := x) (by
        rw [C_mul_X_eq_monomial]
        exact isIntegral_monomial_of_eval_eq_zero hq hqx fun i ↦
          hmon _ _ (by simpa [Ideal.map_pow] using hqI i))
    exact ⟨p, hp, hpI, hpx⟩
  · cases subsingleton_or_nontrivial S
    · exact mem_integralClosure_iff.mpr (isIntegralElem_of_subsingleton _ _)
    refine mem_integralClosure_iff.mpr (isIntegralElem_iff.mpr ⟨p.map (algebraMap R S), hp.map _,
      fun i ↦ ?_, by rw [eval_map_algebraMap, hpx]⟩)
    rw [coeff_map, hp.natDegree_map, ← Ideal.map_pow]
    exact mem_map_of_mem _ (hpI i)

/-- **Contraction of integral closure along integral extensions.** If `R → S` is
injective and integral, then `(I S)‾ ∩ R = I‾` (Huneke–Swanson, Proposition 1.6.1). -/
@[simp]
theorem comap_integralClosure_map_of_isIntegral [Algebra.IsIntegral R S] [FaithfulSMul R S]
    (I : Ideal R) :
    (I.map (algebraMap R S)).integralClosure.comap (algebraMap R S) = I.integralClosure := by
  ext r
  rw [mem_comap, mem_integralClosure_map_algebraMap_iff, mem_integralClosure_iff,
    isIntegralElem_iff]
  simp only [aeval_algebraMap_eq_zero_iff_of_injective (FaithfulSMul.algebraMap_injective R S),
    coe_aeval_eq_eval]

/-- If `R → S` is injective and integral, then `√(I S) ∩ R = √I`. -/
@[simp]
theorem comap_radical_map_of_isIntegral [Algebra.IsIntegral R S] [FaithfulSMul R S]
    (I : Ideal R) :
    (I.map (algebraMap R S)).radical.comap (algebraMap R S) = I.radical := by
  refine le_antisymm (fun r ⟨n, hn⟩ ↦ ?_) (map_le_iff_le_comap.mp (map_radical_le _))
  rw [← map_pow] at hn
  have := le_integralClosure _ hn
  rw [← mem_comap, comap_integralClosure_map_of_isIntegral] at this
  exact mem_radical_of_pow_mem (integralClosure_le_radical I this)

end Ideal

end
