/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Scale
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary.Monomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial

/-!
# Raising the variables of a monomial symmetric polynomial to a power

The monomials of the monomial symmetric polynomial `m_μ` are those whose nonzero exponents are the
parts of `μ`. The substitution `xᵢ ↦ xᵢⁿ` of `MvPolynomial.expand n` multiplies every exponent by
`n`, so for `n ≠ 0` it sends `m_μ` to `m_(nμ)`, where `nμ` is the partition
`Nat.Partition.scale n μ` obtained from `μ` by multiplying every part by `n`.

## Main results

* `TauCeti.expand_msymm`: `m_μ(x₀ⁿ, x₁ⁿ, …) = m_(nμ)(x₀, x₁, …)` for `n ≠ 0`.
* `TauCeti.expand_esymm`: `e_k(x₀ⁿ, x₁ⁿ, …) = m_(nᵏ)(x₀, x₁, …)` for `n ≠ 0`, the case `μ = (1ᵏ)`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2, for the monomial symmetric polynomials, and Section 8 for the substitution.
-/

public section

open MvPolynomial

namespace TauCeti

/-- **Raising the variables of a monomial symmetric polynomial to the `n`-th power multiplies the
parts of its partition by `n`**: `m_μ(x₀ⁿ, x₁ⁿ, …) = m_(nμ)(x₀, x₁, …)` for `n ≠ 0`. -/
@[simp]
theorem expand_msymm {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R] (n : ℕ) [NeZero n]
    {k : ℕ} (μ : k.Partition) :
    expand n (msymm σ R μ) = msymm σ R (μ.scale n) := by
  have hn : n ≠ 0 := NeZero.ne n
  ext d
  rw [coeff_msymm_eq_ite, Nat.Partition.parts_scale hn]
  by_cases hd : ∀ i, n ∣ d i
  · -- `d` is `n` times an exponent vector `e`, and `d` lists the parts of `nμ` when `e` lists
    -- those of `μ`.
    obtain ⟨e, rfl⟩ : ∃ e : σ →₀ ℕ, n • e = d :=
      ⟨Finsupp.equivFunOnFinite.symm fun i => d i / n,
        Finsupp.ext fun i => Nat.mul_div_cancel' (hd i)⟩
    have h : (n • e).support.val.map ⇑(n • e) = (e.support.val.map e).map (n * ·) := by
      rw [Finsupp.support_smul_eq hn, Multiset.map_map]
      exact Multiset.map_congr rfl fun i _ => by simp
    rw [coeff_expand_smul n hn, coeff_msymm_eq_ite, h]
    exact if_congr (Multiset.map_injective (mul_right_injective₀ hn)).eq_iff.symm rfl rfl
  · -- Some exponent of `d` is not divisible by `n`, unlike the parts of `nμ`.
    push Not at hd
    obtain ⟨i, hi⟩ := hd
    rw [coeff_expand_of_not_dvd _ hi, eq_comm, ite_eq_right_iff]
    intro h
    have hmem : d i ∈ d.support.val.map d :=
      Multiset.mem_map_of_mem d (Finsupp.mem_support_iff.2 fun h0 => hi (h0 ▸ dvd_zero n))
    rw [h] at hmem
    obtain ⟨r, -, hr⟩ := Multiset.mem_map.1 hmem
    exact absurd (hr ▸ dvd_mul_right n r) hi

/-- **Raising the variables of an elementary symmetric polynomial to the `n`-th power** gives the
monomial symmetric polynomial of the partition with `k` parts equal to `n`:
`e_k(x₀ⁿ, x₁ⁿ, …) = m_(nᵏ)(x₀, x₁, …)` for `n ≠ 0`. -/
@[simp]
theorem expand_esymm {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R] (n : ℕ) [NeZero n]
    (k : ℕ) : expand n (esymm σ R k) = msymm σ R ((Nat.Partition.ones k).scale n) := by
  rw [← msymm_ones, expand_msymm]

end TauCeti
