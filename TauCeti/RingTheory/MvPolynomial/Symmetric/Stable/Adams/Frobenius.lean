/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial
import TauCeti.RingTheory.MvPolynomial.Expand

/-!
# The Adams operations lift Frobenius

Over `ℤ`, the Adams operation `ψ_p` of `TauCeti.SymmetricFunction.adams` for a prime `p` lifts the
Frobenius of `Λ / p Λ`: `ψ_p f ≡ f^p` modulo `p Λ`. Every monomial coordinate of `ψ_p f - f^p` is
a coefficient of `expand p g - g^p` for the specialization `g` of `f` to a finite alphabet, and
these are divisible by `p`.

## Main results

* `TauCeti.SymmetricFunction.natCast_dvd_adams_sub_pow`: over `ℤ`, `ψ_p f - f^p` lies in `p Λ`
  for a prime `p`.

## References

* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, Exercises 2.9.9
  and 2.9.10: the congruence `ψ_p f ≡ f^p` modulo `p`.
-/

public section

namespace TauCeti

open _root_.MvPolynomial

namespace SymmetricFunction

/-- **The Adams operation lifts Frobenius**: over `ℤ`, `ψ_p f - f^p` lies in `p Λ` for every prime
`p` and every symmetric function `f`. -/
theorem natCast_dvd_adams_sub_pow (p : ℕ) [Fact p.Prime] (x : SymmetricFunction ℤ) :
    (p : SymmetricFunction ℤ) ∣ adams ℤ p x - x ^ p := by
  set y := adams ℤ p x - x ^ p
  -- every monomial coordinate of `y` is a coefficient of `expand p f - f ^ p` in some alphabet
  have h (μ : Σ k : ℕ, k.Partition) : (p : ℤ) ∣ (monomialBasis ℤ).repr y μ := by
    obtain ⟨g, hg⟩ := MvPolynomial.natCast_dvd_expand_sub_pow p
      (specialization ℤ μ.2.parts.card x)
    rw [monomialBasis_repr_eq_coeff_specialization y μ le_rfl, map_sub, map_pow,
      specialization_adams, hg, ← C_eq_natCast, coeff_C_mul]
    exact dvd_mul_right _ _
  choose c hc using h
  refine ⟨∑ μ ∈ ((monomialBasis ℤ).repr y).support, c μ • monomialBasis ℤ μ, ?_⟩
  conv_lhs => rw [← (monomialBasis ℤ).linearCombination_repr y]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hc, mul_smul, natCast_zsmul, nsmul_eq_mul]

end SymmetricFunction

end TauCeti
