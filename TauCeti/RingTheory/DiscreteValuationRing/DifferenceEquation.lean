/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.LocalRing.DifferenceEquation

/-!
# Difference equations over a complete discrete valuation ring

Let `O` be a complete discrete valuation ring with uniformizer `π`, fraction field `L`, and
algebraically closed residue field of characteristic `p`. Let `φ` be an endomorphism of `O` which
fixes `π` and lifts the `p ^ f`-power Frobenius of the residue field, with `f ≠ 0`, and let `σ` be
the endomorphism of `L` which extends `φ`. This file shows that every *difference polynomial*
`x ↦ ∑ᵢ aᵢ σⁱ(x)` over `L` with a nonzero coefficient is surjective on `L`.

If the `aᵢ` lie in `O` and one of them is a unit, then the difference polynomial is surjective on
`O` (`TauCeti.IsLocalRing.surjective_sum_mul_iterate`). In general one divides by a coefficient of
largest absolute value, and clears the denominator of the right-hand side by a power of `π`, which
`σ` fixes.

The fields `W(k)[1/p]` and `k((π))` with their Frobenius endomorphisms are examples, as is the
completed maximal unramified extension of a nonarchimedean local field.

The endomorphism `σ` is itself a difference polynomial. For its bijectivity it is enough that the
residue field is perfect.

## Main results

* `TauCeti.IsDiscreteValuationRing.surjective_sum_mul_iterate`: surjectivity on `L` when a
  coefficient is nonzero.
* `TauCeti.IsDiscreteValuationRing.bijective_of_residue_eq_pow`: `σ` is bijective.

## References

* K. S. Kedlaya, *A p-adic local monodromy theorem*, Ann. of Math. 160 (2004),
  Proposition 3.17, for the reduction of difference equations to the residue field.
-/

public section

open Finset Function IsLocalRing

variable {O : Type*} [CommRing O] {p f : ℕ} [Fact p.Prime] {φ : O →+* O} {π : O}

/-- **Difference polynomials are surjective.** Let `O` be a complete discrete valuation ring with
algebraically closed residue field of characteristic `p`, and let `φ` be an endomorphism of `O`
which fixes a uniformizer `π` and lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. Let `σ` be the
extension of `φ` to the fraction field `L`. A difference polynomial `x ↦ ∑ᵢ aᵢ σⁱ(x)` with a
nonzero coefficient is surjective on `L`. -/
theorem TauCeti.IsDiscreteValuationRing.surjective_sum_mul_iterate [IsDomain O]
    [IsDiscreteValuationRing O] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O] {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L]
    {σ : L →+* L} (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π)
    (hφπ : φ π = π) (s : Finset ℕ) (a : ℕ → L) (ha : ∃ i ∈ s, a i ≠ 0) :
    Surjective fun x : L => ∑ i ∈ s, a i * σ^[i] x := by
  -- divide by a coefficient `aⱼ` of largest absolute value: `aᵢ = aⱼ cᵢ` with `cᵢ ∈ O`, `cⱼ = 1`
  obtain ⟨i₀, hi₀, hai₀⟩ := ha
  let v := (IsDiscreteValuationRing.maximalIdeal O).valuation L
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i => v (a i)) ⟨i₀, hi₀⟩
  have haj : a j ≠ 0 := fun h => hai₀ <| by simpa [h] using hmax i₀ hi₀
  have hc (i : ℕ) (hi : i ∈ s) : ∃ c : O, algebraMap O L c = a i / a j :=
    _root_.IsDiscreteValuationRing.exists_lift_of_le_one (K := L) <| by
      rw [map_div₀]
      exact div_le_one_of_le₀ (hmax i hi) zero_le
  choose! c hc using hc
  have hcj : c j = 1 := IsFractionRing.injective O L (by rw [hc j hj, div_self haj, map_one])
  intro y
  -- clear the denominator of `y / aⱼ`
  have := hπ.isLocalizationAway_fractionRing (K := L)
  obtain ⟨n, w, hw⟩ := IsLocalization.Away.surj π (y / a j)
  have hπ₀ : algebraMap O L π ≠ 0 := by simpa using hπ.ne_zero
  obtain ⟨x, hx⟩ := IsLocalRing.surjective_sum_mul_iterate hf hφ hπ.maximalIdeal_eq hφπ s c
    ⟨j, hj, hcj ▸ isUnit_one⟩ w
  have hφσ : Semiconj (algebraMap O L) φ σ := fun x => (hσ x).symm
  have hσi (i : ℕ) : σ^[i] (algebraMap O L x / algebraMap O L π ^ n) =
      algebraMap O L (φ^[i] x) / algebraMap O L π ^ n := by
    rw [← RingHom.coe_pow, map_div₀, map_pow, RingHom.coe_pow, ← hφσ.iterate_right i x,
      iterate_fixed ((hσ π).trans (congrArg _ hφπ))]
  refine ⟨algebraMap O L x / algebraMap O L π ^ n, ?_⟩
  calc ∑ i ∈ s, a i * σ^[i] (algebraMap O L x / algebraMap O L π ^ n)
      = a j * algebraMap O L (∑ i ∈ s, c i * φ^[i] x) / algebraMap O L π ^ n := by
        rw [map_sum, mul_sum, sum_div]
        refine sum_congr rfl fun i hi => ?_
        rw [hσi, map_mul, hc i hi]
        field_simp
    _ = y := by
        rw [show ∑ i ∈ s, c i * φ^[i] x = w from hx, ← hw]
        field_simp

/-- **Bijectivity of a Frobenius lift.** Let `O` be a complete discrete valuation ring with perfect
residue field of characteristic `p`, and let `φ` be an endomorphism of `O` which fixes a uniformizer
`π` and lifts the `p ^ f`-power Frobenius. Then the extension `σ` of `φ` to the fraction field `L`
is bijective. -/
theorem TauCeti.IsDiscreteValuationRing.bijective_of_residue_eq_pow [IsDomain O]
    [IsDiscreteValuationRing O] [CharP (ResidueField O) p] [PerfectRing (ResidueField O) p]
    [IsAdicComplete (maximalIdeal O) O] {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L]
    {σ : L →+* L} (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x))
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π) :
    Bijective σ := by
  refine ⟨σ.injective, fun y => ?_⟩
  have hφ' := IsLocalRing.surjective_of_residue_eq_pow hφ hπ.maximalIdeal_eq hφπ
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := O) y
  obtain ⟨a, rfl⟩ := hφ' a
  obtain ⟨b, rfl⟩ := hφ' b
  exact ⟨algebraMap O L a / algebraMap O L b, by rw [map_div₀, hσ, hσ]⟩
