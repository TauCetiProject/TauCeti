/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.Ring.Frobenius.Lift
import TauCeti.FieldTheory.IsAlgClosed.Frobenius
import TauCeti.RingTheory.AdicCompletion.Multiplicity
import TauCeti.RingTheory.AdicCompletion.Surjective

/-!
# Difference equations over a complete local ring

Let `O` be a complete local ring with principal maximal ideal `(π)` and residue field of
characteristic `p`, and let `φ` be an endomorphism of `O` which fixes `π` and lifts the
`p ^ f`-power Frobenius of the residue field.

If the residue field is algebraically closed and `f ≠ 0`, then every *difference polynomial*
`x ↦ ∑ᵢ aᵢ φⁱ(x)` with a unit among its coefficients is surjective on `O`. Reduction modulo `π`
gives the additive polynomial `ξ ↦ ∑ᵢ āᵢ ξ ^ (p ^ (f i))`, which is nonzero and hence surjective on
the residue field. As the difference polynomial commutes with multiplication by `π`, successive
approximation makes it surjective on `O`. For the bijectivity of `φ` itself it is enough that the
residue field is perfect.

The ring `O` is not assumed to be a domain. The consequences for the fraction field of a discrete
valuation ring are in `TauCeti.RingTheory.DiscreteValuationRing.DifferenceEquation`.

## Main results

* `TauCeti.IsLocalRing.surjective_of_residue_eq_pow`: `φ` is surjective if the residue field is
  perfect.
* `TauCeti.IsLocalRing.injective_of_map_eq_self`: every endomorphism of `O` which fixes `π` is
  injective.
* `TauCeti.IsLocalRing.bijective_of_residue_eq_pow`: `φ` is bijective if the residue field is
  perfect.
* `TauCeti.IsLocalRing.surjective_sum_mul_iterate`: a difference polynomial with a unit among its
  coefficients is surjective if the residue field is algebraically closed.

## References

* K. S. Kedlaya, *A p-adic local monodromy theorem*, Ann. of Math. 160 (2004),
  Proposition 3.17, for the reduction of difference equations to the residue field.
-/

public section

open Finset Function IsLocalRing

namespace TauCeti.IsLocalRing

variable {O : Type*} [CommRing O] {p f : ℕ} [Fact p.Prime] {φ : O →+* O} {π : O}

/-- Let `O` be a complete local ring with maximal ideal `(π)` and perfect residue field of
characteristic `p`. An endomorphism of `O` which fixes `π` and lifts the `p ^ f`-power Frobenius is
surjective. -/
theorem surjective_of_residue_eq_pow [IsLocalRing O] [CharP (ResidueField O) p]
    [PerfectRing (ResidueField O) p] [IsAdicComplete (maximalIdeal O) O]
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : maximalIdeal O = Ideal.span {π})
    (hφπ : φ π = π) : Surjective φ := by
  have : IsAdicComplete (Ideal.span {π}) O := hπ ▸ inferInstance
  refine φ.toAddMonoidHom.surjective_of_forall_exists_sub_eq_smul (a := π) (b := π)
    (by simp [hφπ]) fun y => ?_
  simp only [smul_eq_mul]
  obtain ⟨ξ, hξ⟩ := (bijective_iterateFrobenius (ResidueField O) p f).surjective (residue O y)
  obtain ⟨x, rfl⟩ := residue_surjective ξ
  refine ⟨x, Ideal.mem_span_singleton.1 ?_⟩
  rw [← hπ, ← residue_eq_zero_iff, map_sub, sub_eq_zero, ← hξ, iterateFrobenius_def]
  exact (hφ x).symm

/-- Let `O` be a local ring with maximal ideal `(π)` which is `(π)`-adically Hausdorff. An
endomorphism of `O` which fixes `π` is injective. Here `π` may be a zero divisor; for a regular
element see `RingHom.injective_of_ker_le_span_singleton`. -/
theorem injective_of_map_eq_self [IsLocalRing O] [IsHausdorff (Ideal.span {π}) O]
    (hπ : maximalIdeal O = Ideal.span {π}) (hφπ : φ π = π) : Injective φ := by
  refine (injective_iff_map_eq_zero φ).2 fun x hx ↦ ?_
  by_contra hx₀
  -- a nonzero `x` is `π ^ n * u` for a unit `u`, and `φ` maps units to units
  obtain ⟨u, hu', h⟩ := (IsHausdorff.finiteMultiplicity π hx₀).exists_eq_pow_mul_and_not_dvd
  have hu : IsUnit u := by
    rwa [← notMem_maximalIdeal, hπ, Ideal.mem_span_singleton]
  rw [hu', map_mul, map_pow, hφπ, (hu.map φ).mul_left_eq_zero] at hx
  exact hx₀ (by rw [hu', hx, zero_mul])

/-- **Bijectivity of a Frobenius lift.** Let `O` be a complete local ring with maximal ideal `(π)`
and perfect residue field of characteristic `p`. An endomorphism of `O` which fixes `π` and lifts
the `p ^ f`-power Frobenius is bijective. -/
theorem bijective_of_residue_eq_pow [IsLocalRing O] [CharP (ResidueField O) p]
    [PerfectRing (ResidueField O) p] [IsAdicComplete (maximalIdeal O) O]
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : maximalIdeal O = Ideal.span {π})
    (hφπ : φ π = π) : Bijective φ :=
  have : IsAdicComplete (Ideal.span {π}) O := hπ ▸ inferInstance
  ⟨injective_of_map_eq_self hπ hφπ, surjective_of_residue_eq_pow hφ hπ hφπ⟩

/-- Let `O` be a complete local ring with maximal ideal `(π)` and algebraically closed residue
field of characteristic `p`, and let `φ` be an endomorphism of `O` which fixes `π` and lifts the
`p ^ f`-power Frobenius, with `f ≠ 0`. A difference polynomial `x ↦ ∑ᵢ aᵢ φⁱ(x)` with a unit among
its coefficients is surjective on `O`. -/
theorem surjective_sum_mul_iterate [IsLocalRing O] [CharP (ResidueField O) p]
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
    obtain ⟨ξ, hξ⟩ := surjective_sum_mul_iterateFrobenius s (fun i => residue O (a i))
      (Nat.pos_of_ne_zero hf)
      (ha.imp fun i hi => ⟨hi.1, (residue_ne_zero_iff_isUnit _).2 hi.2⟩) (residue O y)
    obtain ⟨x, rfl⟩ := residue_surjective ξ
    refine ⟨x, Ideal.mem_span_singleton.1 ?_⟩
    rw [← hπ, ← residue_eq_zero_iff, map_sub, sub_eq_zero, ← hξ, hP, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, ← RingHom.coe_pow, (residue O).map_pow_endomorphism_apply hφ, ← pow_mul,
      iterateFrobenius_def]
  have : IsAdicComplete (Ideal.span {π}) O := hπ ▸ inferInstance
  simpa only [← hP] using P.surjective_of_forall_exists_sub_eq_smul (a := π) (b := π)
    (by simpa only [smul_eq_mul] using hPπ) (by simpa only [smul_eq_mul] using hP')

end TauCeti.IsLocalRing
