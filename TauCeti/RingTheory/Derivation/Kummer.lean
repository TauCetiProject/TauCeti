/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Valuation.Basic
import TauCeti.FieldTheory.Kummer.LagrangeResolvent
import TauCeti.RingTheory.Derivation.ValuationIntegers
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.Integral.Prufer

/-!
# Logarithmic derivations along tame Kummer extensions

Let `w` be a valuation of a field `E`. A derivation `δ` of `E` with `w (δ x) ≤ w x` for all `x` is
logarithmic along the closed point of the valuation ring of `w`: every `δ x / x` is integral. Let
`E / F` be a cyclic extension of degree `n` such that `w n = 1` and `F` contains a primitive `n`-th
root of unity. This file shows that `w (δ x) ≤ w x` holds for all `x ∈ E` as soon as it holds for
all `x ∈ F`. The valuation may have any height.

## Method

Let `σ` generate `Gal(E/F)`. Every `z ∈ E` satisfies `n z = ∑ (η, z)`, where `η` runs over the
`n`-th roots of unity and `(η, z) = ∑ₖ ηᵏ σᵏ(z)` is the Lagrange resolvent. As `(η, z) ^ n ∈ F`, the
logarithmic derivative of `(η, z)` is integral. If `w` is largest at `z` among the conjugates of
`z`, then `w (η, z) ≤ w z`, so `w (δ z) ≤ w z`. An arbitrary `x ≠ 0` in `E` is a quotient of two
such elements `z x` and `z`, where `w z = 1` and `z` is small enough at the other conjugates of `w`
(`Valuation.exists_map_eq_one_and_forall_map_mul_lt`).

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

variable {R F E Γ₀ : Type*} [CommSemiring R] [Field F] [Field E] [Algebra F E] [Algebra R E]
  [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)] [LinearOrderedCommGroupWithZero Γ₀]
  {w : Valuation E Γ₀} {ζ : F}

/-- The case of `Derivation.valuation_apply_le_of_isPrimitiveRoot` where `z` has the largest value
among its conjugates. -/
private theorem valuation_apply_le_of_forall_algEquiv_le (δ : Derivation R E E)
    (hζ : IsPrimitiveRoot ζ (finrank F E)) (hn : w (finrank F E : E) = 1)
    (h : ∀ x : F, w (δ (algebraMap F E x)) ≤ w (algebraMap F E x)) {z : E}
    (hz : ∀ σ : E ≃ₐ[F] E, w (σ z) ≤ w z) :
    w (δ z) ≤ w z := by
  have hn0 : finrank F E ≠ 0 := fun h0 ↦ by simp [h0] at hn
  have : FiniteDimensional F E := .of_finrank_pos hn0.bot_lt
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := E ≃ₐ[F] E)
  have hσn : σ ^ finrank F E = 1 := by
    rw [← IsGalois.card_aut_eq_finrank, pow_card_eq_one']
  have hsum := hζ.sum_inv_pow_mul_lagrangeResolvent σ z finrank_pos
  simp only [pow_zero, map_one, one_mul, AlgEquiv.one_apply] at hsum
  have hδ : (finrank F E : E) * δ z = δ (finrank F E * z) := by
    rw [leibniz, map_natCast, smul_zero, add_zero, smul_eq_mul]
  rw [← one_mul (w (δ z)), ← hn, ← map_mul, hδ, ← hsum, map_sum]
  refine Valuation.map_sum_le _ fun η hη ↦ ?_
  rw [mem_nthRootsFinset finrank_pos] at hη
  obtain ⟨a, ha⟩ := (AlgEquiv.lagrangeResolvent_pow_mem_range_and_mul_mem_range hσ hσn hη z).1
  refine (δ.valuation_apply_le_of_pow hn (ha ▸ h a)).trans ?_
  have hη1 : w (algebraMap F E η) = 1 :=
    w.map_eq_one_of_pow_eq_one finrank_pos.ne' (by rw [← map_pow, hη, map_one])
  rw [AlgEquiv.lagrangeResolvent_apply]
  refine Valuation.map_sum_le _ fun k _ ↦ ?_
  rw [map_mul, map_pow, map_pow, hη1, one_pow, one_mul]
  exact hz _

/-- **Logarithmic derivations along tame Kummer extensions.** Let `E / F` be a cyclic extension of
degree `n` such that `F` contains a primitive `n`-th root of unity, and let `w` be a valuation of
`E` with `w n = 1`. If a derivation `δ` of `E` satisfies `w (δ x) ≤ w x` for all `x ∈ F`, then it
does so for all `x ∈ E`. -/
theorem valuation_apply_le_of_isPrimitiveRoot (δ : Derivation R E E)
    (hζ : IsPrimitiveRoot ζ (finrank F E)) (hn : w (finrank F E : E) = 1)
    (h : ∀ x : F, w (δ (algebraMap F E x)) ≤ w (algebraMap F E x)) (x : E) : w (δ x) ≤ w x := by
  classical
  have hn0 : finrank F E ≠ 0 := fun h0 ↦ by simp [h0] at hn
  have : FiniteDimensional F E := .of_finrank_pos hn0.bot_lt
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  -- Separate `w` from its other conjugates, relative to `1` and `x`.
  let S := Set.range fun σ : E ≃ₐ[F] E ↦ w.comap (σ : E →+* E)
  let i : S := ⟨w, 1, by ext; simp⟩
  obtain ⟨z, hz1, hz⟩ := Valuation.exists_map_eq_one_and_forall_map_mul_lt (K := F)
    (u := fun v : S ↦ v.val) (i := i) (by rintro ⟨_, σ, rfl⟩ a; simp [i])
    (by
      rintro ⟨_, σ, rfl⟩ hne H
      exact hne (Subtype.ext (H.eq_of_forall_map_algebraMap_eq (K := F) (by simp [i])))) {1, x}
  have hzσ {y : E} (hy : y ∈ ({1, x} : Set E)) (hy0 : y ≠ 0) (σ : E ≃ₐ[F] E) :
      w (σ (z * y)) ≤ w (z * y) := by
    by_cases hσ : w.comap (σ : E →+* E) = w
    · have h := DFunLike.congr_fun hσ (z * y)
      rw [Valuation.comap_apply, RingHom.coe_coe] at h
      exact h.le
    · rw [map_mul w, hz1, one_mul]
      have h := hz ⟨_, σ, rfl⟩ (fun H ↦ hσ (congrArg Subtype.val H)) y (by simpa using hy) hy0
      rw [Valuation.comap_apply, RingHom.coe_coe] at h
      exact h.le
  have h1 := δ.valuation_apply_le_of_forall_algEquiv_le hζ hn h
    (by simpa using hzσ (by simp) one_ne_zero)
  have h2 := δ.valuation_apply_le_of_forall_algEquiv_le hζ hn h (hzσ (by simp) hx0)
  have hx : z * δ x = δ (z * x) - x * δ z := by
    rw [leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_right]
  rw [← one_mul (w (δ x)), ← hz1, ← map_mul, hx]
  refine Valuation.map_sub_le _ (h2.trans_eq ?_) ?_
  · rw [map_mul, hz1, one_mul]
  · rw [map_mul]
    exact mul_le_of_le_one_right' (h1.trans_eq hz1)

end Derivation
