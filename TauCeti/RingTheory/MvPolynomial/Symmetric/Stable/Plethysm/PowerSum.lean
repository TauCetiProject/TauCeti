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

The ring `Λ` of symmetric functions over `ℤ` carries the λ-operations
`TauCeti.PreLambdaStructure.symmetricFunction`, so the plethysm `f[g]` of two symmetric functions
over `ℤ` is defined: `f ↦ f[g]` is the ring homomorphism sending `eₙ` to `λⁿ(g)`. This file
computes it on the power sums and proves that these values characterize it:

* `f[p₁] = f`, since `p₁ = e₁` and `λⁿ(e₁) = eₙ`;
* `pₙ[f] = f[pₙ] = ψ_n(f)` for `n ≥ 1`, where `ψ_n` is the operation `xᵢ ↦ xᵢⁿ`. The first
  equality holds because the Adams operations of `Λ` are the `ψ_n`; the second because `ψ_n`
  commutes with the λ-operations, so that `f[ψ_n g] = ψ_n(f[g])`, and `pₙ = ψ_n(p₁)`;
* `pₙ[pₘ] = p_(nm)`;
* plethysm is the only operation `P` on `Λ` such that `f ↦ P(f, g)` is a ring homomorphism for
  every `g`, `g ↦ P(pₙ, g)` is a ring homomorphism for every `n ≥ 1`, and `P(pₙ, pₘ) = p_(nm)`.
  The power sums do not generate `Λ` over `ℤ`, but ring homomorphisms out of `Λ` into the
  torsion-free ring `Λ` are still determined by their values on them, by Newton's identities.
* `f[-X] = S f = (-1)ⁿ ω f` for `f` of degree `n`, where `X = p₁` and `S` is the antipode of the
  Hopf algebra `Λ`, since `f[-g] = (S f)[g]`; so `ω f = (-1)ⁿ f[-X]`. In particular
  `hₙ[-X] = (-1)ⁿ eₙ` for all `n`, including `n = 0`, and `pₙ[-X] = -pₙ` for `n ≥ 1`, which `simp`
  proves from the antipode rules `TauCeti.SymmetricFunction.antipode_of_stableHsymm` and
  `TauCeti.SymmetricFunction.antipode_of_stablePsum`.

Here `P g f` stands for `P(f, g)`, as `TauCeti.SymmetricFunction.plethysm ℤ Λ g f` stands for
`f[g]`.

## Main results

* `TauCeti.SymmetricFunction.plethysm_stablePsum_one`: `f[p₁] = f`.
* `TauCeti.SymmetricFunction.adams_plethysm`: `ψ_n(f[g]) = f[ψ_n g]`.
* `TauCeti.SymmetricFunction.plethysm_stablePsum`: `f[pₙ] = ψ_n(f)`.
* `TauCeti.SymmetricFunction.plethysm_symmetricFunction_of_stablePsum`: `pₙ[g] = ψ_n(g)`.
* `TauCeti.SymmetricFunction.plethysm_stablePsum_of_stablePsum`: `pₙ[pₘ] = p_(nm)`.
* `TauCeti.SymmetricFunction.eq_plethysm`: uniqueness of plethysm.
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

open _root_.DirectSum PreLambdaStructure

namespace SymmetricFunction

/-- **Plethysm with `p₁` is the identity**: `f[p₁] = f`. -/
theorem plethysm_stablePsum_one :
    plethysm ℤ symmetricFunction (of _ 1 (stablePsum ℤ one_ne_zero)) = AlgHom.id ℤ _ :=
  algHom_ext fun r => by
    rw [stablePsum_one_eq_stableEsymm, plethysm_of_stableEsymm,
      symmetricFunction_lambda_of_stableEsymm_one, AlgHom.id_apply]

/-- **The operation `ψ_n` commutes with plethysm**: `ψ_n(f[g]) = f[ψ_n g]`. -/
theorem adams_plethysm (n : ℕ) [NeZero n] (f g : SymmetricFunction ℤ) :
    adams ℤ n (plethysm ℤ symmetricFunction g f) =
      plethysm ℤ symmetricFunction (adams ℤ n g) f := by
  have h := (symmetricFunctionAdams n).map_plethysm
    (fun r => by rw [coe_symmetricFunctionAdams, AlgHom.commutes]) g f
  rwa [coe_symmetricFunctionAdams] at h

/-- **Plethysm with `pₙ` is `ψ_n`**: `f[pₙ] = ψ_n(f)` for `n ≥ 1`. -/
@[simp]
theorem plethysm_stablePsum (n : ℕ) [NeZero n] :
    plethysm ℤ symmetricFunction (of _ n (stablePsum ℤ (NeZero.ne n))) = adams ℤ n := by
  -- `pₙ = ψ_n(p₁)`
  have hp : of _ n (stablePsum ℤ (NeZero.ne n)) = adams ℤ n (of _ 1 (stablePsum ℤ one_ne_zero)) :=
    ext_specialization fun d => by simp [specialization_of, MvPolynomial.psum]
  refine AlgHom.ext fun f => ?_
  rw [hp, ← adams_plethysm, plethysm_stablePsum_one, AlgHom.id_apply]

/-- **The plethysm `pₙ[g]` is `ψ_n(g)`** for `n ≥ 1`. -/
theorem plethysm_symmetricFunction_of_stablePsum (n : ℕ) [NeZero n] (g : SymmetricFunction ℤ) :
    plethysm ℤ symmetricFunction g (of _ n (stablePsum ℤ (NeZero.ne n))) = adams ℤ n g := by
  rw [plethysm_of_stablePsum, symmetricFunction_adams_apply]

/-- **`pₙ[pₘ] = p_(nm)`** for `n, m ≥ 1`. -/
theorem plethysm_stablePsum_of_stablePsum (n : ℕ) [NeZero n] {m : ℕ} (hm : m ≠ 0) :
    plethysm ℤ symmetricFunction (of _ m (stablePsum ℤ hm)) (of _ n (stablePsum ℤ (NeZero.ne n))) =
      of _ (n * m) (stablePsum ℤ (mul_ne_zero (NeZero.ne n) hm)) := by
  rw [plethysm_symmetricFunction_of_stablePsum, adams_of_stablePsum]

/-- **Uniqueness of plethysm**: let `P g f` be an operation on the symmetric functions over `ℤ`,
read as `P(f, g)`, such that `f ↦ P(f, g)` is a ring homomorphism for every `g`, `g ↦ P(pₙ, g)`
is a ring homomorphism for every `n ≥ 1`, and `P(pₙ, pₘ) = p_(nm)`. Then `P(f, g) = f[g]`. -/
theorem eq_plethysm (P : SymmetricFunction ℤ → SymmetricFunction ℤ →+* SymmetricFunction ℤ)
    (hP : ∀ {n : ℕ} (hn : n ≠ 0), ∃ φ : SymmetricFunction ℤ →+* SymmetricFunction ℤ,
      ∀ g, P g (of _ n (stablePsum ℤ hn)) = φ g)
    (hpp : ∀ {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0),
      P (of _ m (stablePsum ℤ hm)) (of _ n (stablePsum ℤ hn)) =
        of _ (n * m) (stablePsum ℤ (mul_ne_zero hn hm))) :
    P = fun g => (plethysm ℤ symmetricFunction g).toRingHom := by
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

/-- **Plethysm with the negative alphabet is the antipode**: `f[-X] = S f`, for `X = p₁`. Its
priority lets `simp` apply it before the generic rules for the plethysm of `hₙ` and `pₙ`, and then
finish with the antipode rules: `hₙ[-X] = (-1)ⁿ eₙ` for every `n`, including `n = 0`, and
`pₙ[-X] = -pₙ` for `n ≥ 1`. -/
@[simp high]
theorem plethysm_neg_stablePsum_one (f : SymmetricFunction ℤ) :
    plethysm ℤ symmetricFunction (-of _ 1 (stablePsum ℤ one_ne_zero)) f =
      HopfAlgebraStruct.antipode ℤ f := by
  rw [plethysm_neg_apply, plethysm_stablePsum_one, AlgHom.id_apply]

/-- **The negative alphabet and `ω`**: `f[-X] = (-1)ⁿ ω f` for `f` of degree `n`, with `X = p₁`. -/
theorem plethysm_neg_stablePsum_one_of {n : ℕ} (f : stableSymmetricSubmodule ℤ n) :
    plethysm ℤ symmetricFunction (-of _ 1 (stablePsum ℤ one_ne_zero)) (of _ n f) =
      (-1 : ℤ) ^ n • omega ℤ (of _ n f) := by
  rw [plethysm_neg_stablePsum_one, antipode_of]

/-- **`ω` through the negative alphabet**: `ω f = (-1)ⁿ f[-X]` for `f` of degree `n`, with
`X = p₁`. -/
theorem omega_of_eq_smul_plethysm_neg_stablePsum_one {n : ℕ} (f : stableSymmetricSubmodule ℤ n) :
    omega ℤ (of _ n f) = (-1 : ℤ) ^ n •
      plethysm ℤ symmetricFunction (-of _ 1 (stablePsum ℤ one_ne_zero)) (of _ n f) := by
  rw [plethysm_neg_stablePsum_one, antipode_of, neg_one_pow_smul_neg_one_pow_smul]

end SymmetricFunction

end TauCeti
