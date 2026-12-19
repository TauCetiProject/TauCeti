/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Composition.Complement
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.HopfAlgebra
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The antipode of the quasisymmetric functions on the monomial and fundamental bases

Over a commutative ring `R`, the antipode `S` of the Hopf algebra `QSym_R` sends the monomial
quasisymmetric function of a composition `α = (a_0, …, a_(k-1))` of `n` to

`S(M_α) = (-1)^k ∑_γ M_γ`,

the sum over the compositions `γ` of `n` coarser than the reversed composition
`αʳ = (a_(k-1), …, a_0)`, that is, those whose boundaries are among the boundaries of `αʳ`
(`TauCeti.QuasisymmetricFunction.antipode_of_stableMonomialQuasisymmetric`). For instance
`S(M_((1,1))) = M_((1,1)) + M_((2))`, which is `S(e_2) = h_2` under the inclusion of the symmetric
functions.

The right-hand side defines a linear map `T` on the basis `M_α`. Since
`Δ M_α = ∑_(i = 0)^k M_((a_0, …, a_(i-1))) ⊗ M_((a_i, …, a_(k-1)))`, the convolution `T * id`
sends `M_α` to `∑_(i = 0)^k (-1)^i (∑_γ M_γ) M_((a_i, …, a_(k-1)))`, the inner sum over the
coarsenings `γ` of `(a_(i-1), …, a_0)`. In every finite alphabet this is `1` for `n = 0` and `0`
otherwise (`TauCeti.sum_neg_one_pow_smul_sum_monomialQuasisymmetric_mul_drop`), so `T` is a left
convolution inverse of the identity and hence the antipode
(`HopfAlgebra.eq_antipode_of_convMul_id_eq_one`).

On the fundamental basis the antipode is `S(F_α) = (-1)ⁿ F_(αᵗ)`, with `αᵗ` the conjugate of `α`
(`TauCeti.QuasisymmetricFunction.antipode_of_stableFundamentalQuasisymmetric`). For instance
`S(F_((2))) = F_((1,1))`, which is `S(h_2) = e_2`. Expanding `F_α = ∑ M_β` over the refinements `β`
of `α` and applying the formula for `S(M_β)`, the coefficient of `M_γ` is the signed count
`∑ (-1)^ℓ(β)` of the common refinements `β` of `α` and `γʳ`. This is `(-1)ⁿ` if `γʳ` refines the
complement `αᶜ`, that is, if `γ` refines `αᵗ = (αᶜ)ʳ`, and `0` otherwise
(`Composition.sum_neg_one_pow_length_common_refinement`).

## Main results

* `TauCeti.QuasisymmetricFunction.antipode_of_stableMonomialQuasisymmetric`: the antipode of
  `M_α`.
* `TauCeti.QuasisymmetricFunction.antipode_of_stableFundamentalQuasisymmetric`: the antipode of
  `F_α`.

## References

* C. Malvenuto and C. Reutenauer, *Duality between quasi-symmetric functions and the Solomon
  descent algebra*, J. Algebra 177 (1995), 967–982.
* R. Ehrenborg, *On posets and Hopf algebras*, Adv. Math. 119 (1996), 1–25.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356v7,
  Theorem 5.1.11 and Proposition 5.2.15.
-/

public section

open Finset

namespace TauCeti

namespace QuasisymmetricFunction

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **The antipode of a monomial quasisymmetric function**: for a composition `α` of `n` with `k`
parts, `S(M_α) = (-1)^k ∑_γ M_γ`, the sum over the compositions `γ` of `n` coarser than the
reversed composition `αʳ`, that is, those whose boundaries are among the boundaries of `αʳ`. -/
@[simp]
theorem antipode_of_stableMonomialQuasisymmetric (α : Composition n) :
    HopfAlgebraStruct.antipode R
        (DirectSum.of _ n (stableMonomialQuasisymmetric R α) : QuasisymmetricFunction R) =
      (-1 : ℤ) ^ α.length • ∑ γ with γ.boundaries ⊆ α.reverse.boundaries,
        (DirectSum.of _ n (stableMonomialQuasisymmetric R γ) : QuasisymmetricFunction R) := by
  classical
  -- The candidate antipode `T`, defined on the monomial basis.
  let T : QuasisymmetricFunction R →ₗ[R] QuasisymmetricFunction R :=
    (monomialBasis R).constr ℕ fun c => (-1 : ℤ) ^ c.2.length •
      ∑ γ with γ.boundaries ⊆ c.2.reverse.boundaries,
        (DirectSum.of _ c.1 (stableMonomialQuasisymmetric R γ) : QuasisymmetricFunction R)
  have hT {m : ℕ} (β : Composition m) :
      T (DirectSum.of _ m (stableMonomialQuasisymmetric R β)) = (-1 : ℤ) ^ β.length •
        ∑ γ with γ.boundaries ⊆ β.reverse.boundaries,
          (DirectSum.of _ m (stableMonomialQuasisymmetric R γ) : QuasisymmetricFunction R) := by
    rw [← monomialBasis_apply ⟨m, β⟩]
    exact (monomialBasis R).constr_basis ℕ _ _
  suffices hS : T = HopfAlgebraStruct.antipode R by rw [← hS, hT]
  refine HopfAlgebra.eq_antipode_of_convMul_id_eq_one
    (WithConv.ext ((monomialBasis R).ext fun ⟨m, β⟩ => ?_))
  -- `T * id` and `1` agree on `M_β`: compare their specializations to every finite alphabet.
  have hcounit : Coalgebra.counit (R := R)
      (DirectSum.of _ m (stableMonomialQuasisymmetric R β) : QuasisymmetricFunction R) =
        if m = 0 then 1 else 0 := by
    rcases eq_or_ne m 0 with rfl | hm
    · rw [of_stableMonomialQuasisymmetric_zero, Bialgebra.counit_one, ite_eq_left rfl]
    · rw [counit_of_ne_zero hm, ite_eq_right hm]
  rw [monomialBasis_apply, LinearMap.convMul_apply, LinearMap.convOne_apply,
    comul_of_stableMonomialQuasisymmetric, hcounit]
  refine ext_specialization fun d => ?_
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply, hT,
    map_mul, map_zsmul, specialization_of, stableQuasisymmetricProj_stableMonomialQuasisymmetric,
    Algebra.algebraMap_eq_smul_one, ite_smul, one_smul, zero_smul, apply_ite (specialization R d),
    map_one, map_zero]
  rw [← sum_neg_one_pow_smul_sum_monomialQuasisymmetric_mul_drop (Fin d) β]
  refine sum_congr rfl fun i hi => ?_
  rw [Composition.length_take, min_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hi)), smul_mul_assoc]

/-- **The antipode of a fundamental quasisymmetric function**: for a composition `α` of `n`,
`S(F_α) = (-1)ⁿ F_(αᵗ)`, where `αᵗ` is the conjugate of `α`, the reverse of its complement. -/
@[simp]
theorem antipode_of_stableFundamentalQuasisymmetric (α : Composition n) :
    HopfAlgebraStruct.antipode R
        (DirectSum.of _ n (stableFundamentalQuasisymmetric R α) : QuasisymmetricFunction R) =
      (-1 : ℤ) ^ n •
        (DirectSum.of _ n (stableFundamentalQuasisymmetric R α.conjugate) :
          QuasisymmetricFunction R) := by
  classical
  -- Expand `F_α = ∑ M_β` over the refinements `β` of `α` and apply the antipode to each `M_β`.
  simp only [stableFundamentalQuasisymmetric_eq_sum_stableMonomialQuasisymmetric, map_sum,
    antipode_of_stableMonomialQuasisymmetric, smul_sum]
  -- Collect the coefficient of each `M_γ`: a signed count of the common refinements of `α` and
  -- `γʳ`, since `γ` is coarser than `βʳ` exactly when `β` refines `γʳ`.
  rw [sum_comm' (t' := univ) (s' := fun γ => univ.filter fun β : Composition n =>
    α.boundaries ⊆ β.boundaries ∧ γ.reverse.boundaries ⊆ β.boundaries) fun β γ => by
      simp [← Composition.boundaries_reverse_subset_boundaries_reverse_iff (c := γ.reverse)]]
  simp_rw [← sum_smul, Composition.sum_neg_one_pow_length_common_refinement, ite_smul, zero_smul,
    ← sum_filter]
  -- `γʳ` refines `αᶜ` exactly when `γ` refines `(αᶜ)ʳ = αᵗ`.
  simp_rw [← Composition.boundaries_reverse_subset_boundaries_reverse_iff (c := α.complement),
    Composition.reverse_complement, Composition.reverse_reverse]

end QuasisymmetricFunction

end TauCeti
