/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import TauCeti.RingTheory.NoncommSymmetricFunction.Bialgebra
public import TauCeti.RingTheory.NoncommSymmetricFunction.Elementary
import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# The Hopf algebra of noncommutative symmetric functions

Over a commutative ring `R`, the bialgebra `NSym` of noncommutative symmetric functions is a Hopf
algebra. Its antipode `S` reverses products, and on the complete homogeneous functions it is
`S(H_n) = (-1)ⁿ E_n`, where `E_n` is the noncommutative elementary symmetric function: the
antipode identity `∑_{i + j = n} S(H_i) H_j = 0` for `n ≥ 1` is the defining relation
`∑_{i + j = n} (-1)^i E_i H_j = 0` of the `E_n`. Since `NSym` is cocommutative, `S` is an
involution, so `S(E_n) = (-1)ⁿ H_n`; and since `S` reverses the coproduct, the `E_n` have the same
coproduct as the `H_n`, `Δ(E_n) = ∑_{i + j = n} E_i ⊗ E_j`.

## Main definitions

* `TauCeti.NoncommSymmetricFunction.instHopfAlgebra`: the Hopf algebra structure on `NSym`.

## Main results

* `TauCeti.NoncommSymmetricFunction.antipode_hsymm`: `S(H_n) = (-1)ⁿ E_n`.
* `TauCeti.NoncommSymmetricFunction.antipode_esymm`: `S(E_n) = (-1)ⁿ H_n`.
* `TauCeti.NoncommSymmetricFunction.comul_esymm`: `Δ(E_n) = ∑_{i + j = n} E_i ⊗ E_j`.
* `TauCeti.NoncommSymmetricFunction.counit_esymm`: `ε(E_n)` is `1` for `n = 0` and `0`
  otherwise.

## References

* I. M. Gelfand, D. Krob, A. Lascoux, B. Leclerc, V. S. Retakh and J.-Y. Thibon,
  *Noncommutative symmetric functions*, Adv. Math. 112 (1995), 218–348, §3.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, §5.4.
* The Hopf algebra instance is built with Mathlib's `HopfAlgebra.ofAntipodeOfAdjoin`, which
  checks the antipode identities of an anti-homomorphism on algebra generators.
-/

public section

open Finset TensorProduct
open scoped RingTheory.LinearMap

namespace TauCeti

namespace NoncommSymmetricFunction

variable (R : Type*) [CommRing R]

/- The antipode is the anti-homomorphism prescribed on the generators by
`H_(r + 1) ↦ (-1)^(r + 1) E_(r + 1)`. It is written out in the statements below, rather than named
by a private definition, because the Hopf algebra instance must not refer to private
declarations. -/

private theorem lift_op_hsymm (n : ℕ) :
    (lift fun r => MulOpposite.op ((-1) ^ (r + 1) * esymm R (r + 1))) (hsymm R n) =
      MulOpposite.op ((-1) ^ n * esymm R n) := by
  cases n with
  | zero => simp
  | succ r => exact lift_hsymm_succ _ r

private theorem unop_lift_op_hsymm (n : ℕ) :
    ((MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ
        (lift fun r => MulOpposite.op ((-1) ^ (r + 1) * esymm R (r + 1))).toLinearMap)
        (hsymm R n) =
      (-1) ^ n * esymm R n := by
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, lift_op_hsymm, LinearEquiv.coe_toLinearMap,
    MulOpposite.coe_opLinearEquiv_symm, MulOpposite.unop_op]

/-- **The Hopf algebra of noncommutative symmetric functions**: the antipode reverses products
and sends `H_n` to `(-1)ⁿ E_n` (`TauCeti.NoncommSymmetricFunction.antipode_hsymm`). -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (NoncommSymmetricFunction R) :=
  .ofAntipodeOfAdjoin (lift fun r => MulOpposite.op ((-1) ^ (r + 1) * esymm R (r + 1)))
    (adjoin_range_hsymm_succ R)
    (by
      rintro _ ⟨r, rfl⟩
      rw [comul_hsymm, map_sum, map_sum]
      simp_rw [LinearMap.rTensor_tmul, LinearMap.mul'_apply, unop_lift_op_hsymm]
      simp [sum_antidiagonal_neg_one_pow_mul_esymm_mul_hsymm])
    (by
      rintro _ ⟨r, rfl⟩
      rw [comul_hsymm, map_sum, map_sum]
      simp_rw [LinearMap.lTensor_tmul, LinearMap.mul'_apply, unop_lift_op_hsymm]
      simp [sum_antidiagonal_hsymm_mul_neg_one_pow_mul_esymm])

/-- **The antipode of a complete homogeneous function**: `S(H_n) = (-1)ⁿ E_n`. -/
@[simp]
theorem antipode_hsymm (n : ℕ) :
    HopfAlgebra.antipode R (hsymm R n) = (-1) ^ n * esymm R n :=
  -- the antipode of `instHopfAlgebra` is by construction the linear map underlying the
  -- anti-homomorphism prescribed on the generators
  unop_lift_op_hsymm R n

private theorem neg_one_pow_mul_eq_smul (n : ℕ) (x : NoncommSymmetricFunction R) :
    (-1) ^ n * x = (-1 : R) ^ n • x := by
  rw [Algebra.smul_def, map_pow, map_neg, map_one]

/-- `E_n = (-1)ⁿ S(H_n)`, with the sign as a scalar. -/
private theorem esymm_eq_smul_antipode_hsymm (n : ℕ) :
    esymm R n = (-1 : R) ^ n • HopfAlgebra.antipode R (hsymm R n) := by
  rw [antipode_hsymm, neg_one_pow_mul_eq_smul, smul_smul, ← pow_add,
    (Even.add_self n).neg_one_pow, one_smul]

/-- **The antipode of an elementary function**: `S(E_n) = (-1)ⁿ H_n`. -/
@[simp]
theorem antipode_esymm (n : ℕ) :
    HopfAlgebra.antipode R (esymm R n) = (-1) ^ n * hsymm R n := by
  rw [esymm_eq_smul_antipode_hsymm, map_smul,
    TauCeti.HopfAlgebra.antipode_antipode_of_isCocomm, neg_one_pow_mul_eq_smul]

/-- **The coproduct of an elementary function**: `Δ(E_n) = ∑_{i + j = n} E_i ⊗ E_j`. -/
@[simp]
theorem comul_esymm (n : ℕ) :
    Coalgebra.comul (R := R) (esymm R n) =
      ∑ p ∈ antidiagonal n, esymm R p.1 ⊗ₜ[R] esymm R p.2 := by
  rw [esymm_eq_smul_antipode_hsymm, map_smul,
    TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, comul_hsymm, map_sum, map_sum,
    smul_sum, ← Nat.sum_antidiagonal_swap]
  refine sum_congr rfl fun p hp => ?_
  rw [Prod.fst_swap, Prod.snd_swap, TensorProduct.comm_tmul, TensorProduct.map_tmul,
    antipode_hsymm, antipode_hsymm, neg_one_pow_mul_eq_smul, neg_one_pow_mul_eq_smul,
    TensorProduct.smul_tmul_smul, smul_smul, ← pow_add, ← pow_add, (mem_antidiagonal.mp hp),
    (Even.add_self n).neg_one_pow, one_smul]

/-- **The counit of an elementary function**: `ε(E₀) = 1` and `ε(E_n) = 0` for `n ≥ 1`. -/
@[simp]
theorem counit_esymm (n : ℕ) :
    Coalgebra.counit (R := R) (esymm R n) = if n = 0 then 1 else 0 := by
  rw [esymm_eq_smul_antipode_hsymm, map_smul, HopfAlgebra.counit_antipode, counit_hsymm]
  split_ifs with hn <;> simp [hn]

end NoncommSymmetricFunction

end TauCeti
