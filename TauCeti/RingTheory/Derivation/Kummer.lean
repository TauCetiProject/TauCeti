/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.FieldTheory.Kummer.LagrangeResolvent
import TauCeti.RingTheory.Derivation.ValuationIntegers
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.Galois

/-!
# Logarithmic derivations along tame Kummer extensions

Let `W` be a valuation ring of a field `E`, with valuation `w`. A derivation `δ` of `E` with
`w (δ x) ≤ w x` for all `x` is logarithmic along the closed point of `W`: every `δ x / x` lies in
`W`. Let `E / F` be a cyclic extension of degree `n` such that `n` is a unit of `W` and `F` contains
a primitive `n`-th root of unity. This file shows that `w (δ x) ≤ w x` holds for all `x ∈ E` as soon
as it holds for all `x ∈ F`, if the value group of `W` is archimedean.

## Method

Let `σ` generate `Gal(E/F)`. Every `z ∈ E` satisfies `n z = ∑ (η, z)`, where `η` runs over the
`n`-th roots of unity and `(η, z) = ∑ₖ ηᵏ σᵏ(z)` is the Lagrange resolvent. As `(η, z) ^ n ∈ F`, the
logarithmic derivative of `(η, z)` lies in `W`. If `w` is largest at `z` among the conjugates of
`z`, then `w (η, z) ≤ w z`, so `w (δ z) ≤ w z`. An arbitrary `x ∈ E` is a quotient of two such
elements `e ^ N x` and `e ^ N`, where `w e = 1`
(`ValuationSubring.exists_forall_valuation_algEquiv_le`).

## Main results

* `Derivation.valuation_apply_le_of_isPrimitiveRoot`: a derivation that is logarithmic on `F` is
  logarithmic on `E`.

## References

* The reduction to elements with the largest value among their conjugates is adapted from Tau Ceti
  pull request #75534 by roy7, which decomposes `z` by traces instead of resolvents.
-/

public section

open Module Polynomial

namespace Derivation

variable {R F E : Type*} [CommRing R] [Field F] [Field E] [Algebra F E] [Algebra R E]
  [FiniteDimensional F E] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)] {W : ValuationSubring E} {ζ : F}

/-- The case of `Derivation.valuation_apply_le_of_isPrimitiveRoot` where `z` has the largest value
at `W` among its conjugates. -/
private theorem valuation_apply_le_of_forall_algEquiv_le (δ : Derivation R E E)
    (hζ : IsPrimitiveRoot ζ (finrank F E)) (hn : W.valuation (finrank F E : E) = 1)
    (h : ∀ x : F, W.valuation (δ (algebraMap F E x)) ≤ W.valuation (algebraMap F E x)) {z : E}
    (hz : ∀ σ : E ≃ₐ[F] E, W.valuation (σ z) ≤ W.valuation z) :
    W.valuation (δ z) ≤ W.valuation z := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := E ≃ₐ[F] E)
  have hσn : σ ^ finrank F E = 1 := by
    rw [← IsGalois.card_aut_eq_finrank, pow_card_eq_one']
  have hsum := hζ.sum_inv_pow_mul_lagrangeResolvent σ z finrank_pos
  simp only [pow_zero, map_one, one_mul, AlgEquiv.one_apply] at hsum
  have hδ : (finrank F E : E) * δ z = δ (finrank F E * z) := by
    rw [leibniz, map_natCast, smul_zero, add_zero, smul_eq_mul]
  rw [← one_mul (W.valuation (δ z)), ← hn, ← map_mul, hδ, ← hsum, map_sum]
  refine Valuation.map_sum_le _ fun η hη ↦ ?_
  rw [mem_nthRootsFinset finrank_pos] at hη
  obtain ⟨a, ha⟩ := (AlgEquiv.lagrangeResolvent_pow_mem_range_and_mul_mem_range hσ hσn hη z).1
  refine (δ.valuation_apply_le_of_pow hn (ha ▸ h a)).trans ?_
  have hη1 : W.valuation (algebraMap F E η) = 1 :=
    W.valuation.map_eq_one_of_pow_eq_one finrank_pos.ne' (by rw [← map_pow, hη, map_one])
  rw [AlgEquiv.lagrangeResolvent_apply]
  refine Valuation.map_sum_le _ fun k _ ↦ ?_
  rw [map_mul, map_pow, map_pow, hη1, one_pow, one_mul]
  exact hz _

/-- **Logarithmic derivations along tame Kummer extensions.** Let `E / F` be a cyclic extension of
degree `n` such that `F` contains a primitive `n`-th root of unity, and let `W` be a valuation ring
of `E` with archimedean value group in which `n` is a unit. If a derivation `δ` of `E` satisfies
`w (δ x) ≤ w x` for all `x ∈ F`, then it does so for all `x ∈ E`. -/
theorem valuation_apply_le_of_isPrimitiveRoot [MulArchimedean W.ValueGroup] (δ : Derivation R E E)
    (hζ : IsPrimitiveRoot ζ (finrank F E)) (hn : W.valuation (finrank F E : E) = 1)
    (h : ∀ x : F, W.valuation (δ (algebraMap F E x)) ≤ W.valuation (algebraMap F E x)) (x : E) :
    W.valuation (δ x) ≤ W.valuation x := by
  obtain ⟨e, he, heσ, hN⟩ := W.exists_forall_valuation_algEquiv_le (E := F)
  obtain ⟨N, hN⟩ := hN x
  have heN : W.valuation (e ^ N) = 1 := by rw [map_pow, he, one_pow]
  have h1 := δ.valuation_apply_le_of_forall_algEquiv_le hζ hn h (z := e ^ N) fun σ ↦ by
    rw [heN, map_pow, map_pow]
    exact pow_le_one₀ zero_le (heσ σ)
  have h2 := δ.valuation_apply_le_of_forall_algEquiv_le hζ hn h hN
  have hx : e ^ N * δ x = δ (e ^ N * x) - x * δ (e ^ N) := by
    rw [leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_right]
  rw [← one_mul (W.valuation (δ x)), ← heN, ← map_mul, hx]
  refine Valuation.map_sub_le _ (h2.trans_eq ?_) ?_
  · rw [map_mul, heN, one_mul]
  · rw [map_mul]
    exact mul_le_of_le_one_right' (h1.trans_eq heN)

end Derivation
