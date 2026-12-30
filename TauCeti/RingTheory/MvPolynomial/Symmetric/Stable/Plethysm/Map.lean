/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.LambdaRing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Basic

/-!
# Plethysm of symmetric functions and the change of coefficients

For symmetric functions `f` and `g` over a commutative ring `A` with a pre-λ structure, the
plethysm `f[g]` uses the λ-operations of `Λ_A`, which act on the coefficients of `g`. A ring
homomorphism `A → B` that commutes with the λ-operations therefore satisfies `(f[g])_B = f_B[g_B]`,
where the subscript is the change of coefficients `Λ_A → Λ_B`.

Every ring homomorphism between binomial rings commutes with their binomial operations. So a
plethysm over `ℤ`, with its coefficients mapped to `ℚ`, `ℂ` or any other binomial ring `B`, can be
computed over `B`. When `B` is a `ℚ`-algebra, the outer function is there a linear combination of
products of power sums, and `pₙ[g] = ψ_n(g)` by
`TauCeti.SymmetricFunction.plethysm_symmetricFunction_binomial_of_stablePsum`.

## Main results

* `TauCeti.SymmetricFunction.map_plethysm`: plethysm commutes with the change of coefficients along
  a morphism of pre-λ structures.
* `TauCeti.SymmetricFunction.map_plethysm_binomial`: for binomial rings, it commutes with the change
  of coefficients along every ring homomorphism.
* `TauCeti.SymmetricFunction.plethysm_eq_sum_of_int`: a Schur expansion of a plethysm over `ℤ` holds
  over every pre-λ ring in which `1` is a line element.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*.
-/

public section

namespace TauCeti

open PreLambdaStructure

namespace SymmetricFunction

variable {A B : Type*} [CommRing A] [CommRing B]

/-- **Plethysm commutes with the change of coefficients** along a morphism `φ : A → B` of pre-λ
structures: `φ (f[g]) = (φ f)[φ g]`. -/
@[simp]
theorem map_plethysm {Λ : PreLambdaStructure A} {Λ' : PreLambdaStructure B} (φ : PreLambdaHom Λ Λ')
    (g f : SymmetricFunction A) :
    map (φ : A →+* B) (plethysm A (symmetricFunction Λ) g f) =
      plethysm B (symmetricFunction Λ') (map (φ : A →+* B) g) (map (φ : A →+* B) f) := by
  have h := (symmetricFunctionMap φ).map_plethysm_eq_plethysm_map (φ : A →+* B)
    (RingHom.ext fun a => by simp) g f
  rwa [coe_symmetricFunctionMap] at h

/-- **Plethysm over binomial rings commutes with every change of coefficients**. In particular the
image over `B` of a plethysm `f[g]` over `ℤ` is the plethysm of the images of `f` and `g`. -/
@[simp]
theorem map_plethysm_binomial [BinomialRing A] [BinomialRing B] (φ : A →+* B)
    (g f : SymmetricFunction A) :
    map φ (plethysm A (symmetricFunction (binomial A)) g f) =
      plethysm B (symmetricFunction (binomial B)) (map φ g) (map φ f) := by
  simpa only [toRingHom_binomialHom] using map_plethysm (binomialHom φ) g f

/-- **Schur expansions of plethysms over `ℤ` hold over every pre-λ ring in which `1` is a line
element**: if `f[g] = ∑ᵢ cᵢ s_(μᵢ)` over `ℤ`, with integer coefficients `cᵢ`, then the images of `f`
and `g` over `A` satisfy the same formula, since `ℤ → A` commutes with the λ-operations. -/
theorem plethysm_eq_sum_of_int {Λ : PreLambdaStructure A} (h1 : Λ.IsLine 1)
    {g f : SymmetricFunction ℤ} {ι : Type*} {s : Finset ι} {c : ι → ℤ} {d : ι → ℕ}
    {μ : ∀ i, (d i).Partition}
    (h : plethysm ℤ (symmetricFunction (binomial ℤ)) g f =
      ∑ i ∈ s, c i • DirectSum.of _ (d i) (stableSchur ℤ (μ i))) :
    plethysm A (symmetricFunction Λ) (map (Int.castRingHom A) g) (map (Int.castRingHom A) f) =
      ∑ i ∈ s, c i • DirectSum.of _ (d i) (stableSchur A (μ i)) := by
  have hφ : (Λ.intCastHom h1 : ℤ →+* A) = Int.castRingHom A := RingHom.ext_int _ _
  rw [← hφ, ← map_plethysm, h]
  simp only [map_sum, map_zsmul, map_of, stableSymmetricMap_stableSchur]

end SymmetricFunction

end TauCeti
