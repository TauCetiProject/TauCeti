/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing

/-!
# Specialization of the free monic polynomial

Mathlib's `Polynomial.freeMonic R n` is the universal monic polynomial of formal degree `n` over
`MvPolynomial (Fin n) R`. This module records its specialization to any monic polynomial `p` of
`natDegree` `n` over an `R`-algebra `S` (`Polynomial.map_aeval_coeff_freeMonic`).

## Main results

* `Polynomial.map_aeval_coeff_freeMonic`: `Polynomial.freeMonic R n` specializes to every monic
  polynomial `p` of `natDegree` `n` at `cᵢ = p.coeff i`.
-/

public section

namespace Polynomial

/-- The free monic polynomial of formal degree `n` specializes to every monic polynomial `p` of
`natDegree` `n`, at `cᵢ = p.coeff i`. -/
theorem map_aeval_coeff_freeMonic {R S : Type*} [CommRing R] [CommSemiring S] [Algebra R S]
    {n : ℕ} {p : S[X]} (hp : p.Monic) (hdeg : p.natDegree = n) :
    (freeMonic R n).map (MvPolynomial.aeval fun i : Fin n ↦ p.coeff i).toRingHom = p := by
  ext i
  rw [coeff_map, coeff_freeMonic]
  split_ifs with hi hin
  · simp
  · rw [map_one, hin, ← hdeg, hp.coeff_natDegree]
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by lia)]

end Polynomial
