/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.HopfAlgebra
public import TauCeti.RingTheory.NoncommSymmetricFunction.HopfAlgebra
import TauCeti.Algebra.HopfAlgebra.Basic
import TauCeti.Algebra.Ring.Parity

/-!
# The projection of the noncommutative symmetric functions onto the symmetric functions

Over a commutative ring `R`, sending the noncommutative complete homogeneous function `H_n` to the
complete homogeneous symmetric function `h_n` defines a surjective morphism of bialgebras
`π : NSym → Λ_R`, which forgets the order of the factors. It commutes with the antipodes, and so
sends the noncommutative elementary function `E_n` to the elementary symmetric function `e_n`.

## Main definitions

* `TauCeti.NoncommSymmetricFunction.toSymmetricFunction R`: the bialgebra morphism
  `π : NSym → Λ_R` with `π(H_n) = h_n`.

## Main results

* `TauCeti.NoncommSymmetricFunction.toSymmetricFunction_hsymm`: `π(H_n) = h_n`.
* `TauCeti.NoncommSymmetricFunction.toSymmetricFunction_esymm`: `π(E_n) = e_n`.
* `TauCeti.NoncommSymmetricFunction.toSymmetricFunction_hsymmComposition`: `π(H_α) = h_α`.
* `TauCeti.NoncommSymmetricFunction.toSymmetricFunction_surjective`: `π` is surjective.

## References

* I. M. Gelfand, D. Krob, A. Lascoux, B. Leclerc, V. S. Retakh and J.-Y. Thibon,
  *Noncommutative symmetric functions*, Adv. Math. 112 (1995), 218–348, §3.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, §5.4.
-/

public section

open Finset TensorProduct

namespace TauCeti

namespace NoncommSymmetricFunction

variable (R : Type*) [CommRing R]

private theorem lift_hsymm_eq_of_stableHsymm (n : ℕ) :
    (lift fun r => DirectSum.of _ (r + 1) (stableHsymm R (r + 1)) :
        NoncommSymmetricFunction R →ₐ[R] SymmetricFunction R) (hsymm R n) =
      DirectSum.of _ n (stableHsymm R n) :=
  lift_hsymm (fun n => DirectSum.of _ n (stableHsymm R n)) (by simp) n

/-- **The projection `π : NSym → Λ_R`**: the morphism of bialgebras sending the noncommutative
complete homogeneous function `H_n` to the complete homogeneous symmetric function `h_n`
(`TauCeti.NoncommSymmetricFunction.toSymmetricFunction_hsymm`). -/
noncomputable def toSymmetricFunction : NoncommSymmetricFunction R →ₐc[R] SymmetricFunction R :=
  .ofAlgHom (lift fun r => DirectSum.of _ (r + 1) (stableHsymm R (r + 1)))
    (algHom_ext fun r => by
      simp [lift_hsymm_succ, SymmetricFunction.counit_of_ne_zero])
    (algHom_ext fun r => by
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_hsymm, map_sum,
        Algebra.TensorProduct.map_tmul, lift_hsymm_eq_of_stableHsymm]
      exact (SymmetricFunction.comul_of_stableHsymm R (r + 1)).symm)

/-- **`π(H_n) = h_n`**, including `π(H₀) = 1`. -/
@[simp]
theorem toSymmetricFunction_hsymm (n : ℕ) :
    toSymmetricFunction R (hsymm R n) = DirectSum.of _ n (stableHsymm R n) :=
  lift_hsymm_eq_of_stableHsymm R n

/-- **`π(E_n) = e_n`**: the projection sends the noncommutative elementary function `E_n` to the
elementary symmetric function `e_n`. -/
@[simp]
theorem toSymmetricFunction_esymm (n : ℕ) :
    toSymmetricFunction R (esymm R n) = DirectSum.of _ n (stableEsymm R n) := by
  have h := BialgHomClass.map_antipode (toSymmetricFunction R) (hsymm R n)
  rw [antipode_hsymm, toSymmetricFunction_hsymm, SymmetricFunction.antipode_of_stableHsymm,
    map_mul, map_pow, map_neg, map_one] at h
  simpa only [neg_one_pow_mul_neg_one_pow_mul] using
    congrArg ((-1 : SymmetricFunction R) ^ n * ·) h

/-- **`π(H_α) = h_α`**: the projection sends the ordered product `H_α = H_(α₀) H_(α₁) ⋯` to the
product `h_α = h_(α₀) h_(α₁) ⋯` of complete homogeneous symmetric functions. -/
@[simp]
theorem toSymmetricFunction_hsymmComposition {n : ℕ} (α : Composition n) :
    toSymmetricFunction R (hsymmComposition R α) =
      ∏ i, DirectSum.of _ (α.blocksFun i) (stableHsymm R (α.blocksFun i)) := by
  rw [hsymmComposition_def, map_list_prod, List.map_map, ← α.ofFn_blocksFun, List.map_ofFn,
    List.prod_ofFn]
  simp [Function.comp_def]

/-- **The projection `π : NSym → Λ_R` is surjective**, since the `h_n` generate `Λ_R`. -/
theorem toSymmetricFunction_surjective : Function.Surjective (toSymmetricFunction R) := by
  have h := congrArg (Subalgebra.map (toSymmetricFunction R : NoncommSymmetricFunction R →ₐ[R]
      SymmetricFunction R))
    (adjoin_range_hsymm_succ R)
  rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top] at h
  have hs := SymmetricFunction.hsymmAlgHom_surjective R
  rw [MvPolynomial.aeval_unique (SymmetricFunction.hsymmAlgHom R), ← AlgHom.range_eq_top,
    ← Algebra.adjoin_range_eq_range_aeval] at hs
  simp only [Function.comp_def, SymmetricFunction.hsymmAlgHom_X] at hs
  simp only [Function.comp_def, BialgHom.coe_toAlgHom, toSymmetricFunction_hsymm] at h
  exact (AlgHom.range_eq_top _).1 (h ▸ hs)

end NoncommSymmetricFunction

end TauCeti
