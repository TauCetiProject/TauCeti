/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.Algebra.Group.Coprime
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.Determinant.ConstantRank
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.Spectrum.Prime.Rank.Range

/-!
# Connected covers of prime rank obtained by extracting a root

Let `R` be a commutative ring with connected spectrum, `ℓ` a prime number and `u` a unit of `R`.
An `R`-algebra `B` which is finite projective of constant rank `ℓ`, and in which `u` acquires an
`ℓ`-th root, is connected unless `u` already has an `ℓ`-th root in `R`. The main example is the
Kummer algebra `R[Y] / (Y ^ ℓ - u)`: no `ℓ`-th root of unity in `R` is needed, and `ℓ` need not be
invertible.

## Main results

* `TauCeti.exists_pow_eq_of_pow_eq_of_isIdempotentElem`: a nontrivial idempotent of
  `B` gives an `ℓ`-th root of `u` in `R`.
* `TauCeti.connectedSpace_primeSpectrum_of_pow_eq_of_rankAtStalk_eq_prime`: if `u` has no `ℓ`-th
  root in `R`, then `B` has connected spectrum.
-/

public section

open Module

namespace TauCeti

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] [Module.Finite R B]
  [Module.Projective R B]

/-- Let `R` have connected spectrum and let `B` be an `R`-algebra which is finite projective of
constant prime rank `ℓ`. If a unit `u` of `R` has an `ℓ`-th root in `B`, and `B` has an idempotent
other than `0` and `1`, then `u` has an `ℓ`-th root in `R`. -/
theorem exists_pow_eq_of_pow_eq_of_isIdempotentElem [ConnectedSpace (PrimeSpectrum R)]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hB : ∀ q, rankAtStalk (R := R) B q = ℓ) (u : Rˣ) {y : B}
    (hy : y ^ ℓ = algebraMap R B u) {e : B} (he : IsIdempotentElem e) (he₀ : e ≠ 0)
    (he₁ : e ≠ 1) : ∃ v : R, v ^ ℓ = u := by
  have hπ : IsIdempotentElem (LinearMap.mulLeft R e) := by
    rw [IsIdempotentElem, ← pow_two, LinearMap.pow_mulLeft, he.pow_eq two_ne_zero]
  have : Module.Projective R (LinearMap.range (LinearMap.mulLeft R e)) :=
    LinearMap.IsIdempotentElem.projective_range hπ
  obtain ⟨r, hr₀, hrℓ, hr⟩ := LinearMap.IsIdempotentElem.exists_rankAtStalk_range_eq hB hπ
    (fun h ↦ he₀ (by simpa using congr($h 1))) fun h ↦ he₁ (by simpa using congr($h 1))
  -- The determinant `d` of multiplication by `y` on `e B` satisfies `d ^ ℓ = u ^ r`.
  have hy' (n : ℕ) : ∀ x ∈ LinearMap.range (LinearMap.mulLeft R e),
      LinearMap.mulLeft R (y ^ n) x ∈ LinearMap.range (LinearMap.mulLeft R e) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨y ^ n * z, by simp [mul_left_comm]⟩
  let f : End R (LinearMap.range (LinearMap.mulLeft R e)) :=
    (LinearMap.mulLeft R y).restrict (by simpa using hy' 1)
  have hf : f ^ ℓ = (u : R) • LinearMap.id := by
    rw [Module.End.pow_restrict ℓ _ (by simpa using hy' ℓ)]
    ext x
    simp [hy, Algebra.smul_def]
  have hd : LinearMap.projectiveDet f ^ ℓ = (u : R) ^ r := by
    rw [← map_pow, hf, LinearMap.projectiveDet_smul_id hr]
  have hdu : IsUnit (LinearMap.projectiveDet f) :=
    (isUnit_pow_iff hℓ.ne_zero).mp (hd ▸ u.isUnit.pow r)
  -- As `r` is prime to `ℓ`, this makes `u` an `ℓ`-th power.
  have hmem : u ^ r ∈ (powMonoidHom ℓ : Rˣ →* Rˣ).range := ⟨hdu.unit, Units.ext (by simpa using hd)⟩
  have huℓ : u ^ ℓ ∈ (powMonoidHom ℓ : Rˣ →* Rˣ).range := ⟨u, rfl⟩
  have hcop : IsCoprime (r : ℤ) ℓ :=
    Nat.isCoprime_iff_coprime.mpr (Nat.coprime_of_lt_prime hr₀.ne' hrℓ hℓ).symm
  obtain ⟨v, hv⟩ := hcop.mem_of_zpow_mem (H := (powMonoidHom ℓ : Rˣ →* Rˣ).range) (x := u)
    (by rwa [zpow_natCast]) (by rwa [zpow_natCast])
  exact ⟨v, by simpa using congrArg Units.val hv⟩

/-- **Extracting a root of prime order from a connected ring gives a connected ring, unless the root
was already there.** Let `R` have connected spectrum and let `B` be an `R`-algebra which is finite
projective of constant prime rank `ℓ`. If a unit `u` of `R` has an `ℓ`-th root in `B` but none in
`R`, then `B` has connected spectrum. -/
theorem connectedSpace_primeSpectrum_of_pow_eq_of_rankAtStalk_eq_prime
    [ConnectedSpace (PrimeSpectrum R)] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hB : ∀ q, rankAtStalk (R := R) B q = ℓ)
    (u : Rˣ) (hu : ∀ v : R, v ^ ℓ ≠ u) {y : B} (hy : y ^ ℓ = algebraMap R B u) :
    ConnectedSpace (PrimeSpectrum B) := by
  have : Nontrivial B := by
    obtain ⟨q⟩ : Nonempty (PrimeSpectrum R) := inferInstance
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hℓ.ne_zero ((hB q).symm.trans (congrFun rankAtStalk_eq_zero_of_subsingleton q))
  refine connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mpr fun e he ↦ ?_
  by_contra! h
  obtain ⟨v, hv⟩ := exists_pow_eq_of_pow_eq_of_isIdempotentElem hℓ hB u hy he h.1 h.2
  exact hu v hv

end TauCeti
