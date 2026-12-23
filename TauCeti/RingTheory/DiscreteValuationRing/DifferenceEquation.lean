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
import TauCeti.Algebra.Ring.Frobenius.Lift
import TauCeti.FieldTheory.IsAlgClosed.Frobenius
import TauCeti.RingTheory.AdicCompletion.CompleteFiltration
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Difference equations over a complete discrete valuation ring

Let `O` be a complete discrete valuation ring with uniformizer `π`, fraction field `L`, and
algebraically closed residue field of characteristic `p`. Let `φ` be an endomorphism of `O` which
fixes `π` and lifts the `p ^ f`-power Frobenius of the residue field, with `f ≠ 0`, and let `σ` be
the endomorphism of `L` which extends `φ`. This file shows that every *difference polynomial*
`x ↦ ∑ᵢ aᵢ σⁱ(x)` over `L` with a nonzero coefficient is surjective on `L`.

If the `aᵢ` lie in `O` and one of them is a unit, then reduction modulo `π` gives the additive
polynomial `ξ ↦ ∑ᵢ āᵢ ξ ^ (p ^ (f i))`, which is nonzero and hence surjective on the residue
field. As the difference polynomial commutes with multiplication by `π`, successive approximation
makes it surjective on `O`. In general one divides by a coefficient of largest absolute value, and
clears the denominator of the right-hand side by a power of `π`, which `σ` fixes.

The fields `W(k)[1/p]` and `k((π))` with their Frobenius endomorphisms are examples, as is the
completed maximal unramified extension of a nonarchimedean local field.

The endomorphism `σ` is itself a difference polynomial. For its bijectivity it is enough that the
residue field is perfect.

## Main results

* `TauCeti.IsLocalRing.surjective_of_residue_eq_pow`: a lift of a power of Frobenius which fixes `π`
  is surjective on `O` if the residue field is perfect.
* `TauCeti.IsLocalRing.surjective_sum_mul_iterate`: surjectivity on `O` when a coefficient is a
  unit.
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

/-- **Successive approximation.** Let `O` be a complete local ring with maximal ideal `(π)`. An
additive endomorphism of `O` which commutes with multiplication by `π` and is surjective modulo `π`
is surjective. -/
private theorem surjective_of_forall_exists_sub_eq_mul [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] (hπ : maximalIdeal O = Ideal.span {π}) (P : O →+ O)
    (hPπ : ∀ x, P (π * x) = π * P x) (hP : ∀ y, ∃ x z, y - P x = π * z) : Surjective P := by
  have hPπ' (n : ℕ) (x : O) : P (π ^ n * x) = π ^ n * P x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, hPπ, ih, mul_assoc]
  have hmem (n : ℕ) (z : O) : z ∈ (maximalIdeal O ^ n • ⊤ : Ideal O) ↔ ∃ y, π ^ n * y = z := by
    rw [smul_eq_mul, Ideal.mul_top, hπ, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact exists_congr fun _ => eq_comm
  have hF := (TauCeti.isCompleteFiltration_pow_smul_top (M := O) (maximalIdeal O)).restrictScalars ℤ
  have h := hF.surjOn hF.eq_zero_of_forall_mem P.toIntLinearMap
    (fun n => Submodule.map_le_iff_le_comap.2 fun x hx => ?_) fun n z hz => ?_
  · simpa [Set.surjOn_univ] using h
  · obtain ⟨y, rfl⟩ := (hmem n x).1 hx
    rw [Submodule.mem_comap, AddMonoidHom.coe_toIntLinearMap, Submodule.restrictScalars_mem]
    exact (hmem n _).2 ⟨P y, (hPπ' n y).symm⟩
  · obtain ⟨y, rfl⟩ := (hmem n z).1 hz
    obtain ⟨x, z, hx⟩ := hP y
    refine ⟨π ^ n * x, (hmem n _).2 ⟨x, rfl⟩, (hmem (n + 1) _).2 ⟨z, ?_⟩⟩
    rw [AddMonoidHom.coe_toIntLinearMap, hPπ', ← mul_sub, hx, pow_succ, mul_assoc]

/-- Let `O` be a complete local ring with maximal ideal `(π)` and perfect residue field of
characteristic `p`. An endomorphism of `O` which fixes `π` and lifts the `p ^ f`-power Frobenius is
surjective. -/
theorem TauCeti.IsLocalRing.surjective_of_residue_eq_pow [IsLocalRing O] [CharP (ResidueField O) p]
    [PerfectRing (ResidueField O) p] [IsAdicComplete (maximalIdeal O) O]
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : maximalIdeal O = Ideal.span {π})
    (hφπ : φ π = π) : Surjective φ := by
  refine surjective_of_forall_exists_sub_eq_mul hπ φ.toAddMonoidHom (by simp [hφπ]) fun y => ?_
  obtain ⟨ξ, hξ⟩ := (bijective_iterateFrobenius (ResidueField O) p f).surjective (residue O y)
  obtain ⟨x, rfl⟩ := residue_surjective ξ
  refine ⟨x, Ideal.mem_span_singleton.1 ?_⟩
  rw [← hπ, ← residue_eq_zero_iff, map_sub, sub_eq_zero, ← hξ, iterateFrobenius_def]
  exact (hφ x).symm

/-- Let `O` be a complete local ring with maximal ideal `(π)` and algebraically closed residue
field of characteristic `p`, and let `φ` be an endomorphism of `O` which fixes `π` and lifts the
`p ^ f`-power Frobenius, with `f ≠ 0`. A difference polynomial `x ↦ ∑ᵢ aᵢ φⁱ(x)` with a unit among
its coefficients is surjective on `O`. -/
theorem TauCeti.IsLocalRing.surjective_sum_mul_iterate [IsLocalRing O] [CharP (ResidueField O) p]
    [IsAlgClosed (ResidueField O)] [IsAdicComplete (maximalIdeal O) O] (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : maximalIdeal O = Ideal.span {π})
    (hφπ : φ π = π) (s : Finset ℕ) (a : ℕ → O) (ha : ∃ i ∈ s, IsUnit (a i)) :
    Surjective fun x : O => ∑ i ∈ s, a i * φ^[i] x := by
  let P : O →+ O := ∑ i ∈ s, (AddMonoidHom.mulLeft (a i)).comp (φ ^ i).toAddMonoidHom
  have hP (x : O) : P x = ∑ i ∈ s, a i * φ^[i] x := by simp [P, RingHom.coe_pow]
  have hPπ (x : O) : P (π * x) = π * P x := by
    simp only [hP, iterate_map_mul, iterate_fixed hφπ, mul_sum, mul_left_comm]
  -- `P` is surjective modulo `π`
  have hP' (y : O) : ∃ x z, y - P x = π * z := by
    obtain ⟨ξ, hξ⟩ := TauCeti.surjective_sum_mul_iterateFrobenius s (fun i => residue O (a i))
      (Nat.pos_of_ne_zero hf)
      (ha.imp fun i hi => ⟨hi.1, (residue_ne_zero_iff_isUnit _).2 hi.2⟩) (residue O y)
    obtain ⟨x, rfl⟩ := residue_surjective ξ
    refine ⟨x, Ideal.mem_span_singleton.1 ?_⟩
    rw [← hπ, ← residue_eq_zero_iff, map_sub, sub_eq_zero, ← hξ, hP, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, ← RingHom.coe_pow, (residue O).map_pow_endomorphism_apply hφ, ← pow_mul,
      iterateFrobenius_def]
  simpa only [← hP] using surjective_of_forall_exists_sub_eq_mul hπ P hPπ hP'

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
