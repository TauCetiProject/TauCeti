/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Monomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Monomial
import TauCeti.Combinatorics.Enumerative.Composition

/-!
# Symmetric polynomials in the monomial quasisymmetric polynomials

Symmetric polynomials are quasisymmetric (`MvPolynomial.IsSymmetric.isQuasisymmetric`), so in a
finite linearly ordered alphabet they expand in the monomial quasisymmetric polynomials `M_α`.
This file computes that expansion for the monomial symmetric polynomials: for a partition `μ` of
`n`,

`m_μ = ∑_α M_α`,

the sum over the compositions `α` of `n` whose parts, rearranged, are the parts of `μ`
(`TauCeti.msymm_eq_sum_monomialQuasisymmetric`). A monomial of `m_μ` is
`∏ᵢ x_(φ i)^(aᵢ)` for a strictly increasing `φ` and a composition `α = (a_0, …, a_(k-1))`
rearranging `μ`, and that composition is determined by the monomial, so each monomial of `m_μ`
occurs in exactly one `M_α`.

Summing over all partitions of `n`, the complete homogeneous symmetric polynomial is the sum of all
the `M_α` with `α` a composition of `n` (`TauCeti.hsymm_eq_sum_monomialQuasisymmetric`).

These are the identities, in each finite alphabet, that describe the images `ι(m_μ)` and
`ι(h_n)` of the monomial and complete homogeneous symmetric functions under the inclusion `ι` of
the symmetric functions into the quasisymmetric functions. For example,
`m_((2,1)) = M_((2,1)) + M_((1,2))` and `h_2 = M_((2)) + M_((1,1))`.

## Main results

* `TauCeti.msymm_eq_sum_monomialQuasisymmetric`: `m_μ = ∑_α M_α` over the compositions `α` whose
  multiset of parts is that of `μ`.
* `TauCeti.hsymm_eq_sum_monomialQuasisymmetric`: `h_n = ∑_α M_α` over all compositions `α` of `n`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, §5.1.
-/

public section

namespace TauCeti

open Finsupp MvPolynomial

variable (σ R : Type*) [Fintype σ] [LinearOrder σ] [CommSemiring R] {n : ℕ}

/-- **The monomial symmetric polynomial in the monomial quasisymmetric polynomials**:
`m_μ = ∑_α M_α`, the sum over the compositions `α` of `n` whose multiset of parts is that of the
partition `μ`. -/
theorem msymm_eq_sum_monomialQuasisymmetric (μ : n.Partition) :
    msymm σ R μ =
      ∑ α : Composition n with (α.blocks : Multiset ℕ) = μ.parts,
        monomialQuasisymmetric σ R α := by
  classical
  ext t
  rw [coeff_msymm_eq_ite, coeff_sum]
  by_cases ht : t.degree = n
  · -- The only `M_α` with a monomial at `t` is that of the composition of `t`.
    have hcoeff (α : Composition n) : (monomialQuasisymmetric σ R α).coeff t =
        if α = Composition.ofFinsupp t ht then 1 else 0 := by
      conv_lhs => rw [← Composition.sum_single_ofFinsupp_blocksFun t ht]
      exact coeff_sum_single_monomialQuasisymmetric α _ (OrderEmbedding.strictMono _)
    simp only [hcoeff, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and,
      Composition.coe_ofFinsupp_blocks]
  · rw [ite_eq_right_iff.mpr fun h => absurd (degree_eq_of_map_support_eq μ h) ht]
    exact (Finset.sum_eq_zero fun α _ =>
      (isHomogeneous_monomialQuasisymmetric α).coeff_eq_zero ht).symm

/-- **The complete homogeneous symmetric polynomial in the monomial quasisymmetric polynomials**:
`h_n = ∑_α M_α`, the sum over all compositions `α` of `n`. -/
theorem hsymm_eq_sum_monomialQuasisymmetric (n : ℕ) :
    hsymm σ R n = ∑ α : Composition n, monomialQuasisymmetric σ R α := by
  classical
  -- Group the compositions of `n` by the partition formed by their parts.
  let toPartition (α : Composition n) : n.Partition :=
    ⟨α.blocks, fun hi => α.blocks_pos hi, by rw [Multiset.sum_coe, α.blocks_sum]⟩
  rw [hsymm_eq_sum_msymm, ← Finset.sum_fiberwise Finset.univ toPartition]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [msymm_eq_sum_monomialQuasisymmetric]
  refine Finset.sum_congr (Finset.filter_congr fun α _ => ?_) fun _ _ => rfl
  exact ⟨fun h => Nat.Partition.ext h, fun h => congrArg Nat.Partition.parts h⟩

end TauCeti
