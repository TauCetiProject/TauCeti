/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.WittVector.Isocrystal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Identities
import TauCeti.FieldTheory.IsAlgClosed.Frobenius

/-!
# Difference equations for the Witt vector Frobenius

Let `k` be a perfect ring of characteristic `p`. Since `W(k)` is `p`-adically complete and an
additive map commutes with multiplication by `p`, an additive endomorphism of `W(k)` is
surjective as soon as it is surjective modulo `p`, that is, after composing with the constant
coefficient `W(k) → k` (`WittVector.surjective_of_surjective_constantCoeff_comp`).

Applied to a *difference polynomial* `x ↦ ∑ᵢ aᵢ φ^{f i}(x)` in a positive power `φ^f` of the
Witt vector Frobenius, reduction modulo `p` gives the additive polynomial
`ξ ↦ ∑ᵢ āᵢ ξ ^ (p ^ (f i))` over `k`. When `k` is an algebraically closed field this polynomial
is surjective as soon as some `āᵢ` is nonzero, so the difference polynomial is surjective on
`W(k)`. Clearing denominators then shows that every difference polynomial with a nonzero
coefficient is surjective on the fraction field `K(p, k) = W(k)[1/p]`.

This is the mixed-characteristic counterpart of the surjectivity of difference polynomials in
coefficient Frobenius on Laurent series, and it is the coefficient input for splitting
extensions of finite isocrystals over `K(p, k)`.

## Main results

* `WittVector.surjective_of_surjective_constantCoeff_comp`: an additive endomorphism of `W(k)`
  that is surjective modulo `p` is surjective.
* `WittVector.surjective_sum_mul_frobenius_iterate`: over an algebraically closed field `k`,
  `x ↦ ∑ᵢ aᵢ φ^{f i}(x)` is surjective on `W(k)` when `f > 0` and some `aᵢ` is a unit.
* `WittVector.FractionRing.surjective_sum_mul_frobenius_iterate`: over an algebraically closed
  field `k`, `x ↦ ∑ᵢ aᵢ φ^{f i}(x)` is surjective on `K(p, k)` when `f > 0` and some `aᵢ` is
  nonzero.

## Provenance

The proof of `WittVector.surjective_of_surjective_constantCoeff_comp` is the lifting argument of
`New.Period.Witt.exists_map_sub_mul_map_eq` (file `src/Lib/PadicHodge/PeriodRings/Ainf.lean`) in
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
stated for an arbitrary additive map.

## References

* K. S. Kedlaya, *A p-adic local monodromy theorem*, Ann. of Math. 160 (2004),
  Proposition 3.17, for the reduction of difference equations to the residue field.
-/

public section

open Finset Function
open scoped Isocrystal

namespace WittVector

variable {p : ℕ} [Fact p.Prime]

section PerfectRing

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

/-- An additive endomorphism of the Witt vectors of a perfect ring of characteristic `p` is
surjective if it is surjective modulo `p`, that is, after composing with the constant
coefficient. -/
theorem surjective_of_surjective_constantCoeff_comp (P : WittVector p k →+ WittVector p k)
    (h : Surjective (constantCoeff ∘ P)) : Surjective P := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hI : I.map (algebraMap ℤ (WittVector p k)) = Ideal.span {(p : WittVector p k)} := by
    simp [I, Ideal.map_span]
  have : IsAdicComplete I (WittVector p k) :=
    (IsAdicComplete.map_algebraMap_iff (R := ℤ) (S := WittVector p k) I (WittVector p k)).mp
      (hI ▸ inferInstance)
  apply surjective_of_mkQ_comp_surjective (I := I) (f := P.toIntLinearMap)
  intro y
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (I • ⊤) y
  obtain ⟨t, ht⟩ := h (constantCoeff x)
  refine ⟨t, (Submodule.Quotient.eq _).2 ?_⟩
  rw [Ideal.smul_top_eq_map, hI, Submodule.restrictScalars_mem, ← ker_constantCoeff,
    RingHom.mem_ker, map_sub, sub_eq_zero]
  exact ht

end PerfectRing

section AlgClosed

variable {k : Type*} [Field k] [CharP k p] [IsAlgClosed k]

/-- Over an algebraically closed field `k` of characteristic `p`, a difference polynomial
`x ↦ ∑ᵢ aᵢ φ^{f i}(x)` in a positive power of the Witt vector Frobenius is surjective on `W(k)`
when one of its coefficients has nonzero constant coefficient, that is, is a unit. -/
theorem surjective_sum_mul_frobenius_iterate {f : ℕ} (hf : 0 < f) (s : Finset ℕ)
    (a : ℕ → WittVector p k) (ha : ∃ i ∈ s, constantCoeff (a i) ≠ 0) :
    Surjective fun x : WittVector p k => ∑ i ∈ s, a i * frobenius^[f * i] x := by
  let P : WittVector p k →+ WittVector p k :=
    ∑ i ∈ s, (AddMonoidHom.mulLeft (a i)).comp (frobenius ^ (f * i)).toAddMonoidHom
  have hP (x : WittVector p k) : P x = ∑ i ∈ s, a i * frobenius^[f * i] x := by
    simp [P, AddMonoidHom.finsetSum_apply, RingHom.coe_pow]
  have hsurj := surjective_of_surjective_constantCoeff_comp P ?_
  · simpa only [← hP] using hsurj
  intro t
  obtain ⟨ξ, hξ⟩ := TauCeti.surjective_sum_mul_iterateFrobenius s (fun i => constantCoeff (a i))
    hf ha t
  obtain ⟨x, rfl⟩ := constantCoeff_surjective p ξ
  refine ⟨x, ?_⟩
  simp only [comp_apply, hP, map_sum, map_mul]
  rw [← hξ]
  refine sum_congr rfl fun i _ => ?_
  simp [iterateFrobenius_def, constantCoeff_apply, iterate_frobenius_coeff]

end AlgClosed

namespace FractionRing

variable {k : Type*} [Field k] [CharP k p]

/-- An iterate of the Frobenius of `K(p, k)` on a fraction `x / p ^ n` with `x ∈ W(k)` is the
same iterate of the Witt vector Frobenius on `x`, divided by `p ^ n`. -/
private theorem frobenius_iterate_algebraMap_div_pow [PerfectRing k p] (m n : ℕ)
    (x : WittVector p k) :
    (FractionRing.frobenius p k)^[m] (algebraMap (WittVector p k) K(p, k) x / (p : K(p, k)) ^ n) =
      algebraMap (WittVector p k) K(p, k) (WittVector.frobenius^[m] x) / (p : K(p, k)) ^ n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply', ih, map_div₀, map_pow, map_natCast,
      FractionRing.frobenius, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
      frobeniusEquiv_apply, iterate_succ_apply']

/-- A difference polynomial in a power of the Frobenius of `K(p, k)` with Witt vector
coefficients is surjective on `K(p, k)` if it is surjective on `W(k)`. -/
private theorem surjective_sum_algebraMap_mul_frobenius_iterate [PerfectRing k p] {f : ℕ}
    (s : Finset ℕ) (c : ℕ → WittVector p k)
    (hc : Surjective fun x : WittVector p k => ∑ i ∈ s, c i * WittVector.frobenius^[f * i] x) :
    Surjective fun x : K(p, k) =>
      ∑ i ∈ s, algebraMap (WittVector p k) K(p, k) (c i) *
        (FractionRing.frobenius p k)^[f * i] x := by
  intro y
  obtain ⟨w, e, he, rfl⟩ := IsFractionRing.div_surjective (A := WittVector p k) y
  obtain ⟨n, u, rfl⟩ := exists_eq_pow_p_mul' e (nonZeroDivisors.ne_zero he)
  obtain ⟨x, hx⟩ := hc (w * ↑u⁻¹)
  have hp : (p : K(p, k)) ≠ 0 := by
    simpa using IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K(p, k))
      (mem_nonZeroDivisors_of_ne_zero (p_ne_zero p k))
  have hu : algebraMap (WittVector p k) K(p, k) ↑u * algebraMap (WittVector p k) K(p, k) ↑u⁻¹ = 1 :=
    by rw [← map_mul, Units.mul_inv, map_one]
  have hsum : ∑ i ∈ s, algebraMap (WittVector p k) K(p, k) (c i) *
      algebraMap (WittVector p k) K(p, k) (WittVector.frobenius^[f * i] x) =
      algebraMap (WittVector p k) K(p, k) w * algebraMap (WittVector p k) K(p, k) ↑u⁻¹ := by
    rw [← map_mul, ← hx, map_sum]
    simp only [map_mul]
  refine ⟨algebraMap (WittVector p k) K(p, k) x / (p : K(p, k)) ^ n, ?_⟩
  simp only [frobenius_iterate_algebraMap_div_pow, mul_div_assoc', ← Finset.sum_div, hsum,
    map_mul, map_pow, map_natCast]
  field_simp
  linear_combination algebraMap (WittVector p k) K(p, k) w * hu

/-- Over an algebraically closed field `k` of characteristic `p`, a difference polynomial
`x ↦ ∑ᵢ aᵢ φ^{f i}(x)` in a positive power of the Frobenius of `K(p, k)` with some nonzero
coefficient is surjective on `K(p, k)`. -/
theorem surjective_sum_mul_frobenius_iterate [IsAlgClosed k] {f : ℕ} (hf : 0 < f)
    (s : Finset ℕ) (a : ℕ → K(p, k)) (ha : ∃ i ∈ s, a i ≠ 0) :
    Surjective fun x : K(p, k) => ∑ i ∈ s, a i * (FractionRing.frobenius p k)^[f * i] x := by
  classical
  let A := algebraMap (WittVector p k) K(p, k)
  -- Clear denominators: `d • aᵢ = A bᵢ` with `bᵢ ∈ W(k)`.
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (WittVector p k)) s a
  choose! b hb using hd
  have hd₀ : A d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.property
  have ha_eq (i : ℕ) (hi : i ∈ s) : a i = A (b i) / A d := by
    rw [eq_div_iff hd₀, hb i hi, Algebra.smul_def, mul_comm]
  -- Divide by a coefficient `bⱼ` of least valuation; then `bᵢ = bⱼ cᵢ` with `cⱼ = 1`.
  obtain ⟨i₀, hi₀, hai₀⟩ := ha
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image
    (fun i => IsDiscreteValuationRing.addVal (WittVector p k) (b i)) ⟨i₀, hi₀⟩
  choose! c hc using fun i (hi : i ∈ s) =>
    IsDiscreteValuationRing.addVal_le_iff_dvd.1 (hmin i hi)
  have hbj : b j ≠ 0 := by
    rintro hbj
    have : b i₀ = 0 := by simpa [hbj] using hc i₀ hi₀
    exact hai₀ (by simp [ha_eq i₀ hi₀, this])
  have hcj : c j = 1 :=
    (mul_right_eq_self₀.1 (hc j hj).symm).resolve_right hbj
  have hc_surj := surjective_sum_algebraMap_mul_frobenius_iterate s c
    (WittVector.surjective_sum_mul_frobenius_iterate hf s c ⟨j, hj, by simp [hcj]⟩)
  -- Then `∑ aᵢ φ^{f i} = (A bⱼ / A d) ∑ A cᵢ φ^{f i}`.
  have hbj' : A (b j) ≠ 0 := by
    simpa [A] using (IsFractionRing.injective (WittVector p k) K(p, k)).ne hbj
  intro y
  obtain ⟨x, hx⟩ := hc_surj (y * A d / A (b j))
  refine ⟨x, ?_⟩
  simp only at hx ⊢
  have key : ∑ i ∈ s, a i * (FractionRing.frobenius p k)^[f * i] x =
      A (b j) / A d * ∑ i ∈ s, A (c i) * (FractionRing.frobenius p k)^[f * i] x := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [ha_eq i hi, hc i hi, map_mul]
    ring
  rw [key, hx]
  field_simp

end FractionRing

end WittVector
