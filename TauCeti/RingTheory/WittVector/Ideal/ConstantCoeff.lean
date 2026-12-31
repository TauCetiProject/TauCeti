/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Teichmuller
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# The kernel of the zeroth coordinate and the primes of `W(k)` containing `p`

Let `k` be a commutative ring, of any characteristic. The kernel of the zeroth coordinate
`W(k) → k` is the ideal `V(W(k))`, and `V x * V y = p V(x y)`, so its powers are contained in powers
of `(p)`. Hence every radical ideal of `W(k)` containing `p` contains this kernel. In particular
every prime of `W(k)` containing `p` comes from a prime of `k`, and for a field `k`, the integral
elements of a domain over `W(k)` in which `p = 0` are integral over `k`.

## Main results

* `TauCeti.WittVector.ker_constantCoeff_pow_succ_le`: `V(W(k)) ^ (n + 1) ⊆ (p ^ n)`.
* `TauCeti.WittVector.ker_constantCoeff_le_of_natCast_mem`: a radical ideal of `W(k)` containing `p`
  contains `V(W(k))`.
* `TauCeti.WittVector.isUnit_of_isIntegral_of_natCast_eq_zero`: for a field `k`, the nonzero
  elements that are integral over `W(k)` in a domain over `W(k)` with `p = 0` are units.
* `TauCeti.WittVector.zeroLocus_p_subset_range_comap_constantCoeff`: the primes of `W(k)` containing
  `p` come from primes of `k`.
* `TauCeti.WittVector.zeroLocus_p_subset_iUnion_range_comap_map`: if a family of ring maps `k → S x`
  is jointly surjective on spectra, then the primes of `W(k)` containing `p` come from primes of the
  rings `W(S x)`.
-/

public section

namespace TauCeti.WittVector

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k]

local notation "𝕎" => _root_.WittVector p

/-- The `(n + 1)`-st power of the ideal `V(𝕎 k)` of Witt vectors with vanishing `0`-th coordinate is
contained in `(p ^ n)`. -/
theorem ker_constantCoeff_pow_succ_le (n : ℕ) :
    RingHom.ker (constantCoeff : 𝕎 k →+* k) ^ (n + 1) ≤ Ideal.span {(p : 𝕎 k) ^ n} := by
  set I := RingHom.ker (constantCoeff : 𝕎 k →+* k)
  have hV {x : 𝕎 k} (hx : x ∈ I) : ∃ y, verschiebung y = x :=
    ⟨_, (eq_iterate_verschiebung (n := 1) fun i hi ↦ by
      rwa [Nat.lt_one_iff.mp hi, ← constantCoeff_apply, ← RingHom.mem_ker]).symm⟩
  have hI : I * I ≤ Ideal.span {(p : 𝕎 k)} * I := by
    refine Ideal.mul_le.mpr fun x hx y hy ↦ ?_
    obtain ⟨a, rfl⟩ := hV hx
    obtain ⟨b, rfl⟩ := hV hy
    rw [verschiebung_mul_verschiebung]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
      (RingHom.mem_ker.mpr <| by rw [constantCoeff_apply, verschiebung_coeff_zero])
  have hpow : I ^ (n + 1) ≤ Ideal.span {(p : 𝕎 k)} ^ n * I := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc I ^ (n + 1 + 1) ≤ Ideal.span {(p : 𝕎 k)} ^ n * I * I := by
            rw [pow_succ]; exact Ideal.mul_mono_left ih
        _ ≤ Ideal.span {(p : 𝕎 k)} ^ (n + 1) * I := by
            rw [mul_assoc, pow_succ, mul_assoc]; exact Ideal.mul_mono_right hI
  exact hpow.trans (Ideal.mul_le_left.trans (Ideal.span_singleton_pow _ _).le)

/-- Every radical ideal of `W(k)` containing `p` contains the kernel of the zeroth coordinate
`W(k) → k`, for any commutative ring `k`. -/
theorem ker_constantCoeff_le_of_natCast_mem {I : Ideal (𝕎 k)} (hI : I.IsRadical)
    (h : (p : 𝕎 k) ∈ I) : RingHom.ker (constantCoeff : 𝕎 k →+* k) ≤ I := fun x hx ↦
  hI ⟨2, ((ker_constantCoeff_pow_succ_le 1).trans (by simpa)) (Ideal.pow_mem_pow hx 2)⟩

/-- Let `k` be a field and `A` a domain over `W(k)` in which `p = 0`. Then a nonzero element of `A`
that is integral over `W(k)` is integral over the field `k`, and so it is a unit. -/
theorem isUnit_of_isIntegral_of_natCast_eq_zero {k A : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra (𝕎 k) A] (hp : (p : A) = 0) {x : A} (hx : x ≠ 0) (h : IsIntegral (𝕎 k) x) :
    IsUnit x := by
  let g : k →+* A := RingHom.liftOfSurjective _ (constantCoeff_surjective p)
    ⟨algebraMap (𝕎 k) A,
      ker_constantCoeff_le_of_natCast_mem (RingHom.ker_isPrime _).isRadical (by simp [hp])⟩
  have hg : g.comp constantCoeff = algebraMap (𝕎 k) A := RingHom.liftOfRightInverse_comp ..
  obtain ⟨f, hf, hfx⟩ := h
  let := g.toAlgebra
  refine IsIntegral.isUnit (R := k) ⟨f.map constantCoeff, hf.map _, ?_⟩ hx
  rw [Polynomial.eval₂_map, RingHom.algebraMap_toAlgebra, hg, hfx]

/-- Every prime of `W(k)` containing `p` is the preimage of a prime of `k` under the zeroth
coordinate `W(k) → k`, for any commutative ring `k`. -/
theorem zeroLocus_p_subset_range_comap_constantCoeff :
    PrimeSpectrum.zeroLocus {(p : 𝕎 k)} ⊆
      Set.range (PrimeSpectrum.comap (constantCoeff : 𝕎 k →+* k)) := by
  intro P hP
  rw [range_comap_of_surjective _ _ (constantCoeff_surjective p)]
  exact ker_constantCoeff_le_of_natCast_mem P.isPrime.isRadical (Set.singleton_subset_iff.mp hP)

/-- If a family of ring maps `φ x : k → S x` is jointly surjective on spectra, then every prime of
`W(k)` containing `p` is the preimage of a prime of some `W(S x)` under `W(φ x)`. -/
theorem zeroLocus_p_subset_iUnion_range_comap_map {X : Type*} {S : X → Type*}
    [∀ x, CommRing (S x)] (φ : ∀ x, k →+* S x)
    (hφ : ⋃ x, Set.range (PrimeSpectrum.comap (φ x)) = Set.univ) :
    PrimeSpectrum.zeroLocus {(p : 𝕎 k)} ⊆
      ⋃ x, Set.range (PrimeSpectrum.comap (map (φ x) : 𝕎 k →+* 𝕎 (S x))) := by
  intro P hP
  obtain ⟨q, rfl⟩ := zeroLocus_p_subset_range_comap_constantCoeff hP
  obtain ⟨x, q', rfl⟩ := Set.mem_iUnion.1 (hφ.symm ▸ Set.mem_univ q)
  refine Set.mem_iUnion.2 ⟨x, q'.comap constantCoeff, ?_⟩
  have hcomp : (constantCoeff (p := p)).comp (map (φ x)) = (φ x).comp constantCoeff :=
    RingHom.ext fun a ↦ by simp only [RingHom.comp_apply, constantCoeff_apply, map_coeff]
  rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply, hcomp]

end TauCeti.WittVector
