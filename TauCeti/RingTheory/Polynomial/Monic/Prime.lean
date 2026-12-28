/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.AdjoinRoot

/-!
# Monic prime polynomials meet the coefficient ring

Let `F` be a monic prime polynomial over a commutative ring `D`. Then `D[X] ⧸ (F)` is a domain
which is integral over `D`, so every nonzero element of it divides a nonzero element of `D`
(`IsAlgebraic.exists_ne_zero_dvd`). For the class of a polynomial `G` not divisible by `F`, this
gives a nonzero `c ∈ D` and a polynomial `H` with `F ∣ G * H - C c`.

This is the algebraic step behind the principle that a polynomial in `(y, x)` which vanishes on
enough points of the hypersurface `F(y, x) = 0` is divisible by `F`: evaluating `G * H - C c` at
such points shows that `c` vanishes on their projections, which is a condition on `c` alone.

Primality of a monic polynomial also descends along an injective map of coefficient rings
(`Polynomial.Monic.prime_of_prime_map`), because divisibility by a monic polynomial does
(`Polynomial.map_dvd_map`). Applied to the inclusion of a domain into its fraction field, this
proves a monic polynomial prime from its primality over a field.
-/

public section

namespace Polynomial

variable {D : Type*} [CommRing D]

/-- If `F` is monic and prime and does not divide `G`, then some nonzero constant `c` is congruent
modulo `F` to a multiple of `G`. -/
theorem Monic.exists_ne_zero_dvd_mul_sub_C {F G : D[X]} (hF : F.Monic) (hFp : Prime F)
    (hG : ¬F ∣ G) : ∃ c : D, c ≠ 0 ∧ ∃ H : D[X], F ∣ G * H - C c := by
  have : Nontrivial D := Polynomial.nontrivial_iff.mp (nontrivial_of_ne F 0 hFp.ne_zero)
  have := AdjoinRoot.isDomain_of_prime hFp
  have := hF.finite_adjoinRoot
  have hne : AdjoinRoot.mk F G ≠ 0 := by rwa [Ne, AdjoinRoot.mk_eq_zero]
  obtain ⟨c, hc0, h, hh⟩ := (Algebra.IsIntegral.isIntegral (R := D) _).isAlgebraic
    |>.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hne)
  obtain ⟨H, rfl⟩ := AdjoinRoot.mk_surjective h
  refine ⟨c, hc0, H, ?_⟩
  rw [← AdjoinRoot.mk_eq_mk, map_mul, ← hh, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

/-- A monic polynomial is prime if its image under an injective map of coefficient rings is prime:
divisibility by a monic polynomial descends along such a map (`Polynomial.map_dvd_map`). -/
theorem Monic.prime_of_prime_map {S : Type*} [CommRing S] {φ : D →+* S}
    (hφ : Function.Injective φ) {f : D[X]} (hf : f.Monic) (h : Prime (f.map φ)) : Prime f :=
  ⟨fun hf0 ↦ h.ne_zero (by rw [hf0, Polynomial.map_zero]),
    fun hu ↦ h.not_isUnit (hu.map (mapRingHom φ)), fun a b hab ↦
      (h.dvd_or_dvd (by simpa only [Polynomial.map_mul] using map_dvd φ hab)).imp
        (map_dvd_map φ hφ hf).mp (map_dvd_map φ hφ hf).mp⟩

end Polynomial
