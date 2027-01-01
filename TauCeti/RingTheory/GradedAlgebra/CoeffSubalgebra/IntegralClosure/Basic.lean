/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.IsIntegral
public import TauCeti.RingTheory.GradedAlgebra.CoeffSubalgebra.Basic

import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.Polynomial.IsIntegral
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic

/-!
# Integral closure of a graded subalgebra of `B[t]`

Let `B` be a commutative `R`-algebra and `M : ℕ → Submodule R B` a graded family, so that
`TauCeti.coeffSubalgebra M = ⨁ₙ Mₙ tⁿ` is a graded subalgebra of `B[t]`. This file shows that the
integral closure of `⨁ₙ Mₙ tⁿ` in `B[t]` is again graded: a polynomial is integral over it exactly
when each of its monomials `bₙ tⁿ` is. An element `b tⁿ` is integral over `⨁ₙ Mₙ tⁿ` exactly when
`b` satisfies a *homogeneous* equation `bᵈ + a₁ bᵈ⁻¹ + ⋯ + a_d = 0` with `aᵢ ∈ M (n i)`.

For the Rees algebra `M n = Iⁿ` of an ideal these are the descriptions of the integral closure of
`R[It]` in `R[t]` by the integral closures of the powers of `I`
(`Ideal.mem_integralClosure_reesAlgebra_iff`); for a general graded family they are the input to
the valuative description of the integral closure of `⨁ₙ Iₙ tⁿ`
(`TauCeti.isIntegral_coeffSubalgebra_iff`), on which the idealistic exponents of weighted
resolution rest.

## Main results

* `TauCeti.coeffSubalgebra.isIntegral_monomial_coeff`: if `f` is integral over `⨁ₙ Mₙ tⁿ`, so is
  each monomial `fₙ tⁿ` of `f`.
* `TauCeti.coeffSubalgebra.isIntegral_iff_forall_isIntegral_monomial_coeff`: `f` is integral over
  `⨁ₙ Mₙ tⁿ` if and only if every monomial of `f` is.
* `TauCeti.coeffSubalgebra.isIntegral_monomial_iff`: `b tⁿ` is integral over `⨁ₙ Mₙ tⁿ` if and
  only if `b` is a root of a monic polynomial whose coefficient of `Xⁱ` lies in `M (n (d - i))`,
  where `d` is its degree.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Theorem 2.3.2 (the integral closure of a
  graded subring is graded) and Proposition 5.2.1 (the case of the Rees algebra).
-/

public section

open Polynomial

namespace TauCeti.coeffSubalgebra

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {M : ℕ → Submodule R B}
  [SetLike.GradedMonoid M]

attribute [local instance] Polynomial.algebra in
/-- **The integral closure of a graded subalgebra of `B[t]` is graded.** If `f` is integral over
`⨁ₙ Mₙ tⁿ`, then so is each of its monomials `fₙ tⁿ`. -/
theorem isIntegral_monomial_coeff {f : B[X]} (hf : IsIntegral (coeffSubalgebra M) f) (n : ℕ) :
    IsIntegral (coeffSubalgebra M) (Polynomial.monomial n (f.coeff n)) := by
  -- Substitute `t ↦ t Y`: `f (t Y) = ∑ fₙ tⁿ Yⁿ` is integral over `(⨁ₙ Mₙ tⁿ)[Y]`, so each of its
  -- coefficients `fₙ tⁿ` is integral over `⨁ₙ Mₙ tⁿ`.
  let φ : B[X] →ₐ[B] B[X][X] := aeval (C Polynomial.X * Polynomial.X)
  let ψ : coeffSubalgebra M →+* B[X][X] := (φ : B[X] →+* B[X][X]).comp (algebraMap _ _)
  have hψ (a : coeffSubalgebra M) : IsIntegral (coeffSubalgebra M)[X] (ψ a) := by
    obtain ⟨b, hb⟩ := (mem_lifts (f := algebraMap (coeffSubalgebra M) B[X]) _).mp <|
      (lifts_iff_coeff_lifts (ψ a)).mpr fun n ↦
        ⟨⟨_, monomial_coeff_mem a n⟩, (coeff_aeval_C_X_mul_Y _ n).symm⟩
    rw [← hb]
    exact isIntegral_algebraMap
  -- Pass `ψ.toAlgebra` explicitly: the instance on `B[X][X]` found by synthesis is through `C`.
  have hφf : IsIntegral (coeffSubalgebra M)[X] (φ f) :=
    @TauCeti.isIntegral_trans_common _ _ _ _ _ _ _ ψ.toAlgebra hψ _
      (RingHom.IsIntegralElem.map hf φ.toRingHom)
  simpa [φ] using isIntegral_iff_isIntegral_coeff.mp hφf n

/-- A polynomial is integral over `⨁ₙ Mₙ tⁿ` if and only if each of its monomials `fₙ tⁿ` is. -/
theorem isIntegral_iff_forall_isIntegral_monomial_coeff {f : B[X]} :
    IsIntegral (coeffSubalgebra M) f ↔
      ∀ n, IsIntegral (coeffSubalgebra M) (Polynomial.monomial n (f.coeff n)) := by
  refine ⟨isIntegral_monomial_coeff, fun hf ↦ ?_⟩
  rw [← f.sum_monomial_eq, Polynomial.sum_def]
  exact IsIntegral.sum _ fun n _ ↦ hf n

/-- If `b tⁿ` is integral over `⨁ₙ Mₙ tⁿ`, then `b` satisfies a homogeneous equation: keep the
coefficient of `t ^ (n * d)` in an integral equation of degree `d`. -/
private theorem exists_monic_of_isIntegral_monomial {n : ℕ} {b : B}
    (h : IsIntegral (coeffSubalgebra M) (Polynomial.monomial n b : B[X])) :
    ∃ p : B[X], p.Monic ∧ (∀ i, p.coeff i ∈ M (n * (p.natDegree - i))) ∧ p.eval b = 0 := by
  cases subsingleton_or_nontrivial B
  · exact ⟨1, monic_one, fun i ↦ Subsingleton.elim 0 ((1 : B[X]).coeff i) ▸ zero_mem _,
      Subsingleton.elim _ _⟩
  classical
  obtain ⟨q, hq, hqb⟩ := h
  set d := q.natDegree
  -- `a i` is the coefficient of `t ^ (n * (d - i))` in the coefficient of `X ^ i` of `q`.
  set a : ℕ → B := fun i ↦ ((q.coeff i : coeffSubalgebra M) : B[X]).coeff (n * (d - i)) with ha
  set p : B[X] := ofFn (d + 1) fun i ↦ a i
  have hpcoeff (i : ℕ) : p.coeff i = a i := by
    rcases lt_or_ge i (d + 1) with hi | hi
    · exact ofFn_coeff_eq_val_of_lt _ hi
    · rw [ofFn_coeff_eq_zero_of_ge _ hi]
      simp [ha, coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hi)]
  have had : a d = 1 := by simp [ha, d, hq.coeff_natDegree]
  have hpdeg : p.natDegree = d :=
    natDegree_eq_of_le_of_coeff_ne_zero (Nat.lt_succ_iff.mp (ofFn_natDegree_lt d.succ_pos _))
      (by simp [hpcoeff, had])
  refine ⟨p, ?_, fun i ↦ ?_, ?_⟩
  · exact monic_of_natDegree_le_of_coeff_eq_one d hpdeg.le (by rw [hpcoeff, had])
  · rw [hpcoeff, hpdeg]
    exact mem_coeffSubalgebra_iff.mp (q.coeff i).property _
  · -- the coefficient of `t ^ (n * d)` in `q (b tⁿ)` is `p b`
    have := congrArg (fun f : B[X] ↦ f.coeff (n * d)) hqb
    simp only [coeff_zero, eval₂_eq_sum_range, finsetSum_coeff, monomial_pow] at this
    rw [eval_eq_sum_range, hpdeg, ← this]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hpcoeff, ← Nat.sub_add_cancel hid, mul_add, coeff_mul_monomial]
    simp [ha]

/-- **Integrality of a monomial over a graded subalgebra of `B[t]`.** The monomial `b tⁿ` is
integral over `⨁ₙ Mₙ tⁿ` if and only if `b` is a root of a monic polynomial `p` whose coefficient
of `Xⁱ` lies in `M (n * (p.natDegree - i))`, that is, `b` satisfies an equation
`bᵈ + a₁ bᵈ⁻¹ + ⋯ + a_d = 0` with `aᵢ ∈ M (n i)`. -/
theorem isIntegral_monomial_iff {n : ℕ} {b : B} :
    IsIntegral (coeffSubalgebra M) (Polynomial.monomial n b : B[X]) ↔
      ∃ p : B[X], p.Monic ∧ (∀ i, p.coeff i ∈ M (n * (p.natDegree - i))) ∧ p.eval b = 0 := by
  refine ⟨exists_monic_of_isIntegral_monomial, fun ⟨p, hp, hcoeff, hb⟩ ↦
    isIntegral_monomial_of_eval_eq_zero hp hb fun i ↦ ?_⟩
  exact isIntegral_algebraMap
    (x := (⟨_, monomial_mem_coeffSubalgebra_iff.mpr (hcoeff i)⟩ : coeffSubalgebra M))

end TauCeti.coeffSubalgebra
