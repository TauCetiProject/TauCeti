/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.LambdaRing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Basic
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.PowerSum

/-!
# Plethysm of symmetric functions with power sums

Let `A` be a commutative ring with a pre-λ structure. The ring `Λ_A` of symmetric functions over
`A` carries the λ-operations `TauCeti.PreLambdaStructure.symmetricFunction`, so the plethysm `f[g]`
of two symmetric functions over `A` is defined: `f ↦ f[g]` is the `A`-algebra homomorphism sending
`eₙ` to `λⁿ(g)`. This file computes it on the power sums and proves that over `ℤ` these values
characterize it. Write `ψ_n` for the operation `xᵢ ↦ xᵢⁿ`.

* `ψ_n(f[g]) = f[ψ_n g]` for `n ≥ 1`, since `ψ_n` commutes with the λ-operations.
* If `1` is a line element of `A`, then `f[p₁] = f`, since `p₁ = e₁` and `λⁿ(e₁) = eₙ`; hence
  `f[pₙ] = ψ_n(f)` for `n ≥ 1`, since `pₙ = ψ_n(p₁)`. Moreover `pₙ[pₘ] = p_(nm)`.
* Over `ℤ`, with the binomial structure, also `pₙ[g] = ψ_n(g)`, because the Adams operations of
  `Λ_ℤ` are the `ψ_n`. Over a general `A` the operation `g ↦ pₙ[g]` acts on the coefficients too.
* Over `ℤ`, plethysm is the only operation `P` on `Λ_ℤ` such that `f ↦ P(f, g)` is a ring
  homomorphism for every `g`, `g ↦ P(pₙ, g)` is a ring homomorphism for every `n ≥ 1`, and
  `P(pₙ, pₘ) = p_(nm)`. The power sums do not generate `Λ_ℤ`, but ring homomorphisms out of `Λ_ℤ`
  into the torsion-free ring `Λ_ℤ` are still determined by their values on them, by Newton's
  identities.
* If `1` is a line element of `A`, then `f[-X] = S f = (-1)ⁿ ω f` for `f` of degree `n`, where
  `X = p₁` and `S` is the antipode of the Hopf algebra `Λ_A`, since `f[-g] = (S f)[g]`; so
  `ω f = (-1)ⁿ f[-X]`. In particular `hₙ[-X] = (-1)ⁿ eₙ` for all `n`, including `n = 0`, and
  `pₙ[-X] = -pₙ` for `n ≥ 1`, which `simp` proves from the antipode rules
  `TauCeti.SymmetricFunction.antipode_of_stableHsymm` and
  `TauCeti.SymmetricFunction.antipode_of_stablePsum`.

Here `P g f` stands for `P(f, g)`, as `TauCeti.SymmetricFunction.plethysm A Λ g f` stands for
`f[g]`.

## Main results

* `TauCeti.SymmetricFunction.plethysm_stablePsum_one`: `f[p₁] = f`.
* `TauCeti.SymmetricFunction.adams_plethysm`: `ψ_n(f[g]) = f[ψ_n g]`.
* `TauCeti.SymmetricFunction.plethysm_stablePsum`: `f[pₙ] = ψ_n(f)`.
* `TauCeti.SymmetricFunction.plethysm_symmetricFunction_of_stablePsum`: `pₙ[g] = ψ_n(g)` over
  `ℤ`.
* `TauCeti.SymmetricFunction.plethysm_stablePsum_of_stablePsum`: `pₙ[pₘ] = p_(nm)`.
* `TauCeti.SymmetricFunction.eq_plethysm`: uniqueness of plethysm over `ℤ`.
* `TauCeti.SymmetricFunction.plethysm_neg_stablePsum_one`: `f[-X] = S f`.
* `TauCeti.SymmetricFunction.plethysm_neg_stablePsum_one_of`: `f[-X] = (-1)ⁿ ω f` for `f` of
  degree `n`.
* `TauCeti.SymmetricFunction.omega_of_eq_smul_plethysm_neg_stablePsum_one`: `ω f = (-1)ⁿ f[-X]`
  for `f` of degree `n`.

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

variable {A : Type*} [CommRing A] {Λ : PreLambdaStructure A}

/-- **Plethysm with `p₁` is the identity**: `f[p₁] = f`, if `1` is a line element of the
coefficients. -/
theorem plethysm_stablePsum_one (h : Λ.IsLine 1) :
    plethysm A (symmetricFunction Λ) (of _ 1 (stablePsum A one_ne_zero)) = AlgHom.id A _ :=
  algHom_ext fun r => by
    rw [stablePsum_one_eq_stableEsymm, plethysm_of_stableEsymm,
      symmetricFunction_lambda_of_stableEsymm_one h, AlgHom.id_apply]

/-- **The operation `ψ_n` commutes with plethysm**: `ψ_n(f[g]) = f[ψ_n g]`. -/
theorem adams_plethysm (n : ℕ) [NeZero n] (f g : SymmetricFunction A) :
    adams A n (plethysm A (symmetricFunction Λ) g f) =
      plethysm A (symmetricFunction Λ) (adams A n g) f := by
  have h := (symmetricFunctionAdams Λ n).map_plethysm
    (fun r => by rw [coe_symmetricFunctionAdams, AlgHom.commutes]) g f
  rwa [coe_symmetricFunctionAdams] at h

/-- **Plethysm with `pₙ` is `ψ_n`**: `f[pₙ] = ψ_n(f)` for `n ≥ 1`, if `1` is a line element of the
coefficients. -/
@[simp]
theorem plethysm_stablePsum (h : Λ.IsLine 1) (n : ℕ) [NeZero n] :
    plethysm A (symmetricFunction Λ) (of _ n (stablePsum A (NeZero.ne n))) = adams A n := by
  refine AlgHom.ext fun f => ?_
  rw [← adams_of_stablePsum_one, ← adams_plethysm, plethysm_stablePsum_one h, AlgHom.id_apply]

/-- **The plethysm `pₙ[g]` is `ψ_n(g)`** for `g` over `ℤ` and `n ≥ 1`. -/
theorem plethysm_symmetricFunction_of_stablePsum (n : ℕ) [NeZero n] (g : SymmetricFunction ℤ) :
    plethysm ℤ (symmetricFunction (binomial ℤ)) g (of _ n (stablePsum ℤ (NeZero.ne n))) =
      adams ℤ n g := by
  rw [plethysm_of_stablePsum, symmetricFunction_binomial_int_adams_apply]

/-- **`pₙ[pₘ] = p_(nm)`** for `n, m ≥ 1`, if `1` is a line element of the coefficients. -/
theorem plethysm_stablePsum_of_stablePsum (h : Λ.IsLine 1) (n : ℕ) [NeZero n] {m : ℕ}
    (hm : m ≠ 0) :
    plethysm A (symmetricFunction Λ) (of _ m (stablePsum A hm))
        (of _ n (stablePsum A (NeZero.ne n))) =
      of _ (n * m) (stablePsum A (mul_ne_zero (NeZero.ne n) hm)) := by
  -- `pₘ` has integer coefficients, so `ψⁿ` of it is `ψ_n(pₘ)`
  have hψ := symmetricFunction_adams_smul_map (Λ := Λ) n 1 (of _ m (stablePsum ℤ hm))
  rw [h.adams_eq_pow (NeZero.ne n), one_pow, one_smul, one_smul, map_of,
    stableSymmetricMap_stablePsum] at hψ
  rw [plethysm_of_stablePsum, hψ, adams_of_stablePsum]

/-- **Uniqueness of plethysm**: let `P g f` be an operation on the symmetric functions over `ℤ`,
read as `P(f, g)`, such that `f ↦ P(f, g)` is a ring homomorphism for every `g`, `g ↦ P(pₙ, g)`
is a ring homomorphism for every `n ≥ 1`, and `P(pₙ, pₘ) = p_(nm)`. Then `P(f, g) = f[g]`. -/
theorem eq_plethysm (P : SymmetricFunction ℤ → SymmetricFunction ℤ →+* SymmetricFunction ℤ)
    (hP : ∀ {n : ℕ} (hn : n ≠ 0), ∃ φ : SymmetricFunction ℤ →+* SymmetricFunction ℤ,
      ∀ g, P g (of _ n (stablePsum ℤ hn)) = φ g)
    (hpp : ∀ {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0),
      P (of _ m (stablePsum ℤ hm)) (of _ n (stablePsum ℤ hn)) =
        of _ (n * m) (stablePsum ℤ (mul_ne_zero hn hm))) :
    P = fun g => (plethysm ℤ (symmetricFunction (binomial ℤ)) g).toRingHom := by
  -- `g ↦ P(pₙ, g)` is a ring homomorphism agreeing with `ψ_n` on the power sums, so it is `ψ_n`
  have hψ (n : ℕ) [NeZero n] (g : SymmetricFunction ℤ) :
      P g (of _ n (stablePsum ℤ (NeZero.ne n))) = adams ℤ n g := by
    obtain ⟨φ, hφ⟩ := hP (NeZero.ne n)
    have h : φ = (adams ℤ n).toRingHom := ringHom_ext_of_stablePsum fun r => by
      rw [← hφ, hpp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, adams_of_stablePsum]
    rw [hφ, h, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  funext g
  refine ringHom_ext_of_stablePsum fun r => ?_
  rw [hψ (r + 1), AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    plethysm_symmetricFunction_of_stablePsum]

/-! ### The negative alphabet -/

/-- **Plethysm with the negative alphabet is the antipode**: `f[-X] = S f`, for `X = p₁`, if
`1` is a line element of the coefficients. Its priority lets `simp` apply it before the generic
rules for the plethysm of `hₙ` and `pₙ`, and then finish with the antipode rules:
`hₙ[-X] = (-1)ⁿ eₙ` for every `n`, including `n = 0`, and `pₙ[-X] = -pₙ` for `n ≥ 1`. -/
@[simp high]
theorem plethysm_neg_stablePsum_one (h : Λ.IsLine 1) (f : SymmetricFunction A) :
    plethysm A (symmetricFunction Λ) (-of _ 1 (stablePsum A one_ne_zero)) f =
      HopfAlgebraStruct.antipode A f := by
  rw [plethysm_neg_apply, plethysm_stablePsum_one h, AlgHom.id_apply]

/-- **The negative alphabet and `ω`**: `f[-X] = (-1)ⁿ ω f` for `f` of degree `n`, with `X = p₁`,
if `1` is a line element of the coefficients. -/
theorem plethysm_neg_stablePsum_one_of (h : Λ.IsLine 1) {n : ℕ}
    (f : stableSymmetricSubmodule A n) :
    plethysm A (symmetricFunction Λ) (-of _ 1 (stablePsum A one_ne_zero)) (of _ n f) =
      (-1 : A) ^ n • omega A (of _ n f) := by
  rw [plethysm_neg_stablePsum_one h, antipode_of]

/-- **`ω` through the negative alphabet**: `ω f = (-1)ⁿ f[-X]` for `f` of degree `n`, with
`X = p₁`, if `1` is a line element of the coefficients. -/
theorem omega_of_eq_smul_plethysm_neg_stablePsum_one (h : Λ.IsLine 1) {n : ℕ}
    (f : stableSymmetricSubmodule A n) :
    omega A (of _ n f) = (-1 : A) ^ n •
      plethysm A (symmetricFunction Λ) (-of _ 1 (stablePsum A one_ne_zero)) (of _ n f) := by
  rw [plethysm_neg_stablePsum_one h, antipode_of, neg_one_pow_smul_neg_one_pow_smul]

end SymmetricFunction

end TauCeti
