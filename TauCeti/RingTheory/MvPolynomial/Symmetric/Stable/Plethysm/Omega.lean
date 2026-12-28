/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.Omega
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.PowerSum
import TauCeti.Algebra.Ring.Parity

/-!
# Plethysm and the involution `ω`

Let `f` and `g` be symmetric functions over `ℤ`, with `g` homogeneous of degree `d`, and let
`f[g]` be their plethysm, for the λ-operations `TauCeti.PreLambdaStructure.symmetricFunction` on
`Λ_ℤ` over the binomial structure of `ℤ`. Then `ω(f[g]) = (ωᵈ f)[ω g]`. As `ω` is an involution,
this depends on the parity of `d`:

* `ω(f[g]) = f[ω g]` when `d` is even;
* `ω(f[g]) = (ω f)[ω g]` when `d` is odd.

These rules move `ω` through plethysm in identities of Littlewood type. For instance, as `e₂` has
even degree and `ω e₂ = h₂`, the even rule gives `ω(hₙ[e₂]) = hₙ[h₂]`, so that `ω` exchanges the
generating series `∑ hₙ[e₂]` and `∑ hₙ[h₂]`.

## Main results

* `TauCeti.SymmetricFunction.omega_plethysm`: `ω(f[g]) = (ωᵈ f)[ω g]` for `g` of degree `d`.
* `TauCeti.SymmetricFunction.omega_plethysm_of_even`: `ω(f[g]) = f[ω g]` for `g` of even degree.
* `TauCeti.SymmetricFunction.omega_plethysm_of_odd`: `ω(f[g]) = (ω f)[ω g]` for `g` of odd degree.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8.
-/

public section

namespace TauCeti

open _root_.DirectSum PreLambdaStructure

namespace SymmetricFunction

variable {d : ℕ}

/-- `ω(pₙ[g]) = (-1)^((n - 1) d) pₙ[ω g]` for `n ≥ 1` and `g` homogeneous of degree `d`, since
`pₙ[g] = ψ_n(g)`. -/
private theorem omega_plethysm_of_stablePsum (x : stableSymmetricSubmodule ℤ d) (n : ℕ)
    [NeZero n] :
    omega ℤ (plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ d x)
        (of _ n (stablePsum ℤ (NeZero.ne n)))) =
      (-1) ^ ((n - 1) * d) * plethysm ℤ (symmetricFunction (binomial ℤ)) (omega ℤ (of _ d x))
        (of _ n (stablePsum ℤ (NeZero.ne n))) := by
  rw [plethysm_symmetricFunction_binomial_of_stablePsum,
    plethysm_symmetricFunction_binomial_of_stablePsum, omega_adams_of]

/-- **`ω` and plethysm**: `ω(f[g]) = (ωᵈ f)[ω g]` for symmetric functions `f` and `g` over `ℤ`
with `g` homogeneous of degree `d`. -/
theorem omega_plethysm (x : stableSymmetricSubmodule ℤ d) (f : SymmetricFunction ℤ) :
    omega ℤ (plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ d x) f) =
      plethysm ℤ (symmetricFunction (binomial ℤ)) (omega ℤ (of _ d x)) ((omega ℤ ^ d) f) := by
  have h : (omega ℤ).toAlgHom.comp (plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ d x)) =
      (plethysm ℤ (symmetricFunction (binomial ℤ)) (omega ℤ (of _ d x))).comp
        (omega ℤ ^ d).toAlgHom :=
    algHom_ext_of_stablePsum_of_hasUniqueDiv fun r => by
      -- the sign `(-1)^(r d)` of `ω(p_(r + 1)[g])` is the sign `((-1)^(r + 2))ᵈ` of `ωᵈ(p_(r + 1))`
      have hsign : (-1 : SymmetricFunction ℤ) ^ ((r + 1 - 1) * d) = ((-1) ^ (r + 1 + 1)) ^ d := by
        rw [show r + 1 + 1 = r + 2 * 1 by omega, neg_one_pow_add_two_mul, Nat.add_sub_cancel,
          pow_mul]
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, omega_plethysm_of_stablePsum, hsign,
        omega_pow_of_stablePsum, map_mul, map_pow, map_neg, map_one]
  exact DFunLike.congr_fun h f

/-- **`ω` and plethysm with an element of even degree**: `ω(f[g]) = f[ω g]` for symmetric
functions `f` and `g` over `ℤ` with `g` homogeneous of even degree. -/
theorem omega_plethysm_of_even (hd : Even d) (x : stableSymmetricSubmodule ℤ d)
    (f : SymmetricFunction ℤ) :
    omega ℤ (plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ d x) f) =
      plethysm ℤ (symmetricFunction (binomial ℤ)) (omega ℤ (of _ d x)) f := by
  rw [omega_plethysm, AlgEquiv.coe_pow, Function.Involutive.iterate_even (omega_omega ℤ) hd, id]

/-- **`ω` and plethysm with an element of odd degree**: `ω(f[g]) = (ω f)[ω g]` for symmetric
functions `f` and `g` over `ℤ` with `g` homogeneous of odd degree. -/
theorem omega_plethysm_of_odd (hd : Odd d) (x : stableSymmetricSubmodule ℤ d)
    (f : SymmetricFunction ℤ) :
    omega ℤ (plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ d x) f) =
      plethysm ℤ (symmetricFunction (binomial ℤ)) (omega ℤ (of _ d x)) (omega ℤ f) := by
  rw [omega_plethysm, AlgEquiv.coe_pow, Function.Involutive.iterate_odd (omega_omega ℤ) hd]

end SymmetricFunction

end TauCeti
