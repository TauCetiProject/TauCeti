/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RepresentationTheory.Symmetric.ClassSize
import TauCeti.RepresentationTheory.Symmetric.Stable.HallInner
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.GeneratingSeries
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Specialization
import TauCeti.RingTheory.PowerSeries.Log.Basic

/-!
# The exponential formula for sums over partitions

For a sequence `a` in a commutative `ℚ`-algebra,

`exp (∑_{n ≥ 1} aₙ Xⁿ / n) = ∑ₙ (∑_{μ ⊢ n} z_μ⁻¹ ∏ᵢ a_{μᵢ}) Xⁿ`,

where `z_μ` is the order of the centralizer of a permutation of cycle type `μ`
(`TauCeti.zPart`). The coefficient of `Xⁿ` is the average of `∏ a_{length c}`, over the cycles `c`
of a permutation, over all permutations of `n` letters. This turns identities between generating
series that are products of exponentials into identities between sums over partitions, such as the
Cauchy kernels of the scalar products on symmetric functions that are diagonal in the power sums.

It is the formula `∑ₙ hₙ Xⁿ = exp (∑ pₙ Xⁿ / n)` with `hₙ = ∑_{μ ⊢ n} z_μ⁻¹ p_μ`, read through the
algebra map that sends the power sums, which are algebraically independent, to the elements `aₙ`.

## Main results

* `TauCeti.subst_exp_mk_inv_smul_eq_mk_sum_partition`: the exponential formula.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2, (2.10) and (2.14).
-/

public section

namespace TauCeti

open PowerSeries SymmetricFunction

/-- **The exponential formula for sums over partitions**: for a sequence `a` in a commutative
`ℚ`-algebra, `exp (∑ₙ aₙ Xⁿ / n) = ∑ₙ (∑_{μ ⊢ n} z_μ⁻¹ ∏ᵢ a_{μᵢ}) Xⁿ`. The value `a 0` is not used,
since `(0 : ℚ)⁻¹ = 0`. -/
theorem subst_exp_mk_inv_smul_eq_mk_sum_partition {A : Type*} [CommRing A] [Algebra ℚ A]
    (a : ℕ → A) :
    (exp A).subst (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • a n) =
      PowerSeries.mk fun n ↦ ∑ μ : n.Partition, (zPart μ : ℚ)⁻¹ • (μ.parts.map a).prod := by
  -- the algebra map sending the power sum `pₙ` to `aₙ` for `n ≥ 1`
  let φ : SymmetricFunction ℚ →ₐ[ℚ] A := liftPsum ℚ fun r ↦ a (r + 1)
  have hφ {n : ℕ} (hn : n ≠ 0) : φ (DirectSum.of _ n (stablePsum ℚ hn)) = a n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact liftPsum_apply_of_stablePsum _ k
  have hφ' {n : ℕ} (μ : n.Partition) :
      φ (DirectSum.of _ n (stablePsumPart ℚ μ)) = (μ.parts.map a).prod := by
    rw [of_stablePsumPart, map_multiset_prod, Multiset.map_pmap]
    simp only [hφ, Multiset.pmap_eq_map]
  have hL : HasSubst (PowerSeries.mk fun n ↦
      algebraMap ℚ ℚ (n : ℚ)⁻¹ • psumOrZero ℚ n : (SymmetricFunction ℚ)⟦X⟧) :=
    .of_constantCoeff_zero' (by simp [← coeff_zero_eq_constantCoeff_apply])
  have h := congrArg (PowerSeries.map (φ : SymmetricFunction ℚ →+* A))
    (hsymmSeries_eq_subst_exp (R := ℚ))
  rw [subst_exp_algebraMap hL, map_subst_exp _ hL] at h
  convert h.symm using 1
  · congr 1
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hφ hn, hn]
  · ext n
    simp only [coeff_mk, coeff_map, coeff_hsymmSeries, stableHsymm_eq_sum_smul_stablePsumPart,
      RingHom.coe_coe, ← DirectSum.lof_eq_of ℚ, map_sum, map_smul, Algebra.algebraMap_self,
      RingHom.id_apply]
    simp only [DirectSum.lof_eq_of, hφ']

end TauCeti
