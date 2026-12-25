/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.PadicInt.LocalizationAway
public import TauCeti.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Adjugate
import TauCeti.RingTheory.Coprime.Lemmas

/-!
# Local detection of the image of the joint Taylor map

Let `S` be a localization of `ℤ` away from an integer `Δ`, such as `ℤ[1/Δ]`. For a prime `p` not
dividing `Δ`, the ring homomorphism `S → ℤ_p` (`IsLocalization.Away.toPadicInt`) sends a Taylor
collection `f` over `S` to a Taylor collection `f_p` over `ℤ_p`. The collection `f` lies in the
image of the joint Taylor map `ι` over `S` exactly when `f_p` lies in the image of `ι` over `ℤ_p`
for every prime `p ∤ Δ` (`TauCeti.CycloCompletion.mem_range_iota_iff_forall_toPadicInt`).

By `TauCeti.CycloCompletion.mem_range_iota_iff`, the image of `ι` is cut out by the divisibility of
integral linear combinations of the jet coordinates by the integers `δ_N`. The same integral
matrices serve over `S` and over `ℤ_p`, and divisibility in `S` is detected in the `ℤ_p`. For
`Δ = ±1` every prime is tested. For `Δ = 0` no prime is, and `S` is the zero ring.

Over any ring `R`, divisibility by a nonzero integer in the algebras `A_m(R) = R[q]/(Φ_m)` is
detected in the algebras `A_m(R̂_p)` over the `p`-adic completions of `R`, for all primes `p`.

## Main results

* `TauCeti.CycloCompletion.mem_range_iota_iff_forall_toPadicInt`: local detection of the image of
  the joint Taylor map.
* `TauCeti.TaylorProduct.natCast_dvd_adjoinRoot_cyclotomic_iff`: local detection of divisibility by
  a nonzero integer in `R[q]/(Φ_m)`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, §5.1, (318)–(319), p. 63, and §5.2, (332), p. 65.
-/

public section

open scoped Matrix

namespace TauCeti.CycloCompletion

open IsLocalization.Away TaylorProduct

variable {S : Type*} [CommRing S] [Algebra ℤ S]

/-- **Local detection of the image of the joint Taylor map.** Let `S` be a localization of `ℤ` away
from `Δ`. A Taylor collection over `S` is the Taylor collection of an element of the full cyclotomic
completion of `S[q]` exactly when its image over `ℤ_p` is the Taylor collection of an element of the
full cyclotomic completion of `ℤ_p[q]`, for every prime `p` not dividing `Δ`. -/
theorem mem_range_iota_iff_forall_toPadicInt (Δ : ℤ) [IsLocalization.Away Δ S]
    {f : TaylorProduct S} :
    f ∈ Set.range (iota S) ↔ ∀ (p : ℕ) [Fact p.Prime] (hp : ¬(p : ℤ) ∣ Δ),
      TaylorProduct.map (toPadicInt p hp : S →+* ℤ_[p]) f ∈ Set.range (iota ℤ_[p]) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, rfl⟩ p _ hp
    exact ⟨_, iota_map _ x⟩
  rcases eq_or_ne Δ 0 with rfl | hΔ
  · -- `S` is the zero ring.
    have : Subsingleton S := subsingleton_of_zero_eq_one
      (isUnit_zero_iff.1 (by simpa using algebraMap_isUnit (S := S) (0 : ℤ)))
    exact ⟨0, ext_coord fun _ _ _ _ ↦ Subsingleton.elim _ _⟩
  have hle : Submonoid.powers Δ ≤ nonZeroDivisors ℤ :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hΔ
  have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hle
  have : CharZero S := charZero_of_injective_algebraMap (IsLocalization.injective S hle)
  rw [mem_range_iota_iff]
  intro N c
  rw [dvd_iff_forall_toPadicInt_dvd Δ]
  intro p _ hp
  have hjet : toPadicInt p hp ∘ jet N f = jet N (TaylorProduct.map (toPadicInt p hp) f) := by
    ext
    simp
  have hc := mem_range_iota_iff.1 (h p hp) N c
  rw [← hjet] at hc
  rw [RingHom.map_mulVec]
  simpa [Function.comp_def, Matrix.map_map] using hc

end TauCeti.CycloCompletion

open Ideal Polynomial

namespace TauCeti.TaylorProduct

/-- **Local detection of divisibility by an integer.** A nonzero integer `n` divides an element `a`
of `A_m(R) = R[q]/(Φ_m)` exactly when, for every prime `p`, it divides the image of `a` in
`A_m(R̂_p)`, where `R̂_p` is the `p`-adic completion of `R`. -/
theorem natCast_dvd_adjoinRoot_cyclotomic_iff {R : Type*} [CommRing R] {n : ℕ} (hn : n ≠ 0)
    (m : ℕ+) {a : AdjoinRoot (cyclotomic (m : ℕ) R)} :
    (n : AdjoinRoot (cyclotomic (m : ℕ) R)) ∣ a ↔ ∀ (p : ℕ) [Fact p.Prime],
      (n : AdjoinRoot (cyclotomic (m : ℕ) (AdicCompletion (span {(p : R)}) R))) ∣
        AdjoinRoot.map (algebraMap R _) _ _ (map_cyclotomic (m : ℕ) _).symm.dvd a := by
  refine ⟨fun h p _ ↦ ?_, fun h ↦ ?_⟩
  · have h' := _root_.map_dvd (AdjoinRoot.map (algebraMap R (AdicCompletion (span {(p : R)}) R))
      _ _ (map_cyclotomic (m : ℕ) _).symm.dvd) h
    rwa [map_natCast] at h'
  -- Compare the reduced coordinates of the collection with component `a` in order `m`.
  let f : TaylorProduct R := Pi.single m (PowerSeries.C a)
  have hf : PowerSeries.coeff 0 (f m) = a := by simp [f]
  rw [← map_natCast (algebraMap R _), ← hf, algebraMap_dvd_coeff_iff_dvd_coord]
  refine fun j ↦ (natCast_dvd_iff_forall_pow_multiplicity_dvd hn).2 fun p hp ↦ ?_
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have h' := h p
  rw [← hf, ← PowerSeries.coeff_map, ← map_apply,
    ← map_natCast (algebraMap (AdicCompletion (span {(p : R)}) R)
      (AdjoinRoot (cyclotomic (m : ℕ) (AdicCompletion (span {(p : R)}) R)))) n,
    algebraMap_dvd_coeff_iff_dvd_coord] at h'
  rw [← AdicCompletion.natCast_pow_dvd_algebraMap_iff, ← coord_map]
  exact (natCast_pow_multiplicity_dvd p n).trans (h' j)

end TauCeti.TaylorProduct
