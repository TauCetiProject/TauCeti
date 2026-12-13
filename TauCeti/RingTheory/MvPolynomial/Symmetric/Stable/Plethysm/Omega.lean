/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.Omega
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.PowerSum
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.PowerSum

/-!
# Plethysm and the involution `ω`

Let `f` and `g` be symmetric functions over `ℤ`, with `g` homogeneous of degree `d`, and let
`f[g]` be their plethysm, for the λ-operations `TauCeti.PreLambdaStructure.symmetricFunction` on
`Λ`. The involution `ω` interacts with plethysm according to the parity of `d`:

* `ω(f[g]) = f[ω g]` when `d` is even;
* `ω(f[g]) = (ω f)[ω g]` when `d` is odd.

In both cases the two sides are ring homomorphisms in `f`, and ring homomorphisms out of `Λ` into
the torsion-free ring `Λ` are determined by their values on the power sums `pₙ`, `n ≥ 1`. There
`pₙ[g] = ψ_n(g)`, and `ω(ψ_n g) = (-1)^((n - 1) d) ψ_n(ω g)`: for `d` even the sign is `1`, and for
`d` odd it is `(-1)^(n - 1)`, which is the sign in `ω(pₙ) = (-1)^(n + 1) pₙ`.

The plethysm with the negative alphabet `-X = -p₁` is the antipode `S` of the Hopf algebra `Λ`,
since `f[-g] = (S f)[g]` and `f[p₁] = f`. As `S f = (-1)ⁿ ω f` for `f` of degree `n`, this gives

`f[-X] = S f = (-1)ⁿ ω f`, `hₙ[-X] = (-1)ⁿ eₙ`, `pₙ[-X] = -pₙ` for `n ≥ 1`,

so that `ω f = (-1)ⁿ f[-X]`.

## Main results

* `TauCeti.SymmetricFunction.omega_plethysm_of_even`: `ω(f[g]) = f[ω g]` for `g` of even degree.
* `TauCeti.SymmetricFunction.omega_plethysm_of_odd`: `ω(f[g]) = (ω f)[ω g]` for `g` of odd degree.
* `TauCeti.SymmetricFunction.plethysm_neg_stablePsum_one`: `f[-X] = S f`.
* `TauCeti.SymmetricFunction.plethysm_neg_stablePsum_one_of`: `f[-X] = (-1)ⁿ ω f` for `f` of
  degree `n`.
* `TauCeti.SymmetricFunction.plethysm_neg_stablePsum_one_of_stableHsymm`,
  `TauCeti.SymmetricFunction.plethysm_neg_stablePsum_one_of_stablePsum`: `hₙ[-X] = (-1)ⁿ eₙ` and
  `pₙ[-X] = -pₙ`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*.
-/

public section

namespace TauCeti

open DirectSum PreLambdaStructure

namespace SymmetricFunction

variable {d : ℕ}

/-- `ω(pₙ[g]) = (-1)^((n - 1) d) pₙ[ω g]` for `g` of degree `d`, since `pₙ[g] = ψ_n(g)`. -/
private theorem omega_plethysm_of_stablePsum (x : stableSymmetricSubmodule ℤ d) (n : ℕ)
    [NeZero n] :
    omega ℤ (plethysm ℤ symmetricFunction (of _ d x) (of _ n (stablePsum ℤ (NeZero.ne n)))) =
      (-1) ^ ((n - 1) * d) * plethysm ℤ symmetricFunction (omega ℤ (of _ d x))
        (of _ n (stablePsum ℤ (NeZero.ne n))) := by
  rw [plethysm_symmetricFunction_of_stablePsum, plethysm_symmetricFunction_of_stablePsum,
    omega_adams_of]

/-- **`ω` and plethysm with an element of even degree**: `ω(f[g]) = f[ω g]` for symmetric
functions `f` and `g` over `ℤ` with `g` homogeneous of even degree. -/
theorem omega_plethysm_of_even (hd : Even d) (x : stableSymmetricSubmodule ℤ d)
    (f : SymmetricFunction ℤ) :
    omega ℤ (plethysm ℤ symmetricFunction (of _ d x) f) =
      plethysm ℤ symmetricFunction (omega ℤ (of _ d x)) f := by
  have h : (omega ℤ).toAlgHom.comp (plethysm ℤ symmetricFunction (of _ d x)) =
      plethysm ℤ symmetricFunction (omega ℤ (of _ d x)) :=
    algHom_ext_of_stablePsum_of_hasUniqueDiv fun r => by
      -- the sign `(-1)^(r d)` is `1` since `d` is even
      have hsign : (-1 : SymmetricFunction ℤ) ^ ((r + 1 - 1) * d) = 1 := by
        rw [Nat.add_sub_cancel]
        exact (hd.mul_left r).neg_one_pow
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, omega_plethysm_of_stablePsum, hsign, one_mul]
  exact DFunLike.congr_fun h f

/-- **`ω` and plethysm with an element of odd degree**: `ω(f[g]) = (ω f)[ω g]` for symmetric
functions `f` and `g` over `ℤ` with `g` homogeneous of odd degree. -/
theorem omega_plethysm_of_odd (hd : Odd d) (x : stableSymmetricSubmodule ℤ d)
    (f : SymmetricFunction ℤ) :
    omega ℤ (plethysm ℤ symmetricFunction (of _ d x) f) =
      plethysm ℤ symmetricFunction (omega ℤ (of _ d x)) (omega ℤ f) := by
  have h : (omega ℤ).toAlgHom.comp (plethysm ℤ symmetricFunction (of _ d x)) =
      (plethysm ℤ symmetricFunction (omega ℤ (of _ d x))).comp (omega ℤ).toAlgHom :=
    algHom_ext_of_stablePsum_of_hasUniqueDiv fun r => by
      -- the sign `(-1)^(r d)` is `(-1)^r`, the sign of `ω(p_(r + 1)) = (-1)^(r + 2) p_(r + 1)`
      have hsign : (-1 : SymmetricFunction ℤ) ^ ((r + 1 - 1) * d) = (-1) ^ (r + 1 + 1) := by
        rw [Nat.add_sub_cancel, mul_comm, pow_mul, hd.neg_one_pow]
        ring
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        omega_plethysm_of_stablePsum, hsign, omega_of_stablePsum]
      rw [map_mul, map_pow, map_neg, map_one]
  exact DFunLike.congr_fun h f

/-- **Plethysm with the negative alphabet is the antipode**: `f[-X] = S f`, for `X = p₁`. -/
theorem plethysm_neg_stablePsum_one (f : SymmetricFunction ℤ) :
    plethysm ℤ symmetricFunction (-of _ 1 (stablePsum ℤ one_ne_zero)) f =
      HopfAlgebraStruct.antipode ℤ f := by
  rw [plethysm_neg_apply, plethysm_stablePsum_one, AlgHom.id_apply]

/-- **The negative alphabet and `ω`**: `f[-X] = (-1)ⁿ ω f` for `f` of degree `n`, with `X = p₁`;
so `ω f = (-1)ⁿ f[-X]`. -/
theorem plethysm_neg_stablePsum_one_of {n : ℕ} (f : stableSymmetricSubmodule ℤ n) :
    plethysm ℤ symmetricFunction (-of _ 1 (stablePsum ℤ one_ne_zero)) (of _ n f) =
      (-1 : ℤ) ^ n • omega ℤ (of _ n f) := by
  rw [plethysm_neg_stablePsum_one, antipode_of]

/-- **`hₙ` of the negative alphabet**: `hₙ[-X] = (-1)ⁿ eₙ`, for `X = p₁`. -/
theorem plethysm_neg_stablePsum_one_of_stableHsymm (n : ℕ) :
    plethysm ℤ symmetricFunction (-of _ 1 (stablePsum ℤ one_ne_zero)) (of _ n (stableHsymm ℤ n)) =
      (-1) ^ n * of _ n (stableEsymm ℤ n) := by
  rw [plethysm_neg_stablePsum_one, antipode_of_stableHsymm]

/-- **`pₙ` of the negative alphabet**: `pₙ[-X] = -pₙ` for `n ≥ 1`, with `X = p₁`. -/
theorem plethysm_neg_stablePsum_one_of_stablePsum {n : ℕ} (hn : n ≠ 0) :
    plethysm ℤ symmetricFunction (-of _ 1 (stablePsum ℤ one_ne_zero)) (of _ n (stablePsum ℤ hn)) =
      -of _ n (stablePsum ℤ hn) := by
  rw [plethysm_neg_stablePsum_one, antipode_of_stablePsum]

end SymmetricFunction

end TauCeti
