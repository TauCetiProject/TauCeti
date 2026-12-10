/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Cyclotomic polynomials dividing the powers of a polynomial

Let `K` be a domain over a commutative ring `R`, and let `p` be a polynomial over `R` with nonzero
image in `K[X]`. Then a power of `p` is divisible by the cyclotomic polynomial `Φ_m` for only
finitely many orders `m` that are nonzero in `K`
(`Polynomial.finite_setOf_cyclotomic_dvd_pow`). The orders must be nonzero in `K`: over `𝔽₂` every
`Φ_{2 ^ k} = (q - 1) ^ 2 ^ (k - 1)` with `k > 0` divides a power of `q - 1`.

## Implementation notes

In an algebraic closure `L` of the fraction field of `K`, each such `Φ_m` has a primitive `m`-th
root of unity as a root. It is then a root of `p`, and its order is `m`. So these orders lie in the
image under `orderOf` of the finite set of roots of `p` in `L`.
-/

public section

open Polynomial

namespace Polynomial

/-- Let `K` be a domain over `R`. A polynomial over `R` with nonzero image in `K[X]` has a power
divisible by the cyclotomic polynomial `Φ_m` for only finitely many orders `m` that are nonzero in
`K`. -/
theorem finite_setOf_cyclotomic_dvd_pow {R K : Type*} [CommRing R] [CommRing K] [IsDomain K]
    [Algebra R K] {p : R[X]} (hp : p.map (algebraMap R K) ≠ 0) :
    {m : ℕ | (m : K) ≠ 0 ∧ ∃ n, cyclotomic m R ∣ p ^ n}.Finite := by
  classical
  let L := AlgebraicClosure (FractionRing K)
  let ψ : K →+* L := (algebraMap (FractionRing K) L).comp (algebraMap K (FractionRing K))
  have hψ : Function.Injective ψ :=
    (algebraMap (FractionRing K) L).injective.comp (IsFractionRing.injective K (FractionRing K))
  have hp' : p.map (ψ.comp (algebraMap R K)) ≠ 0 := by
    rwa [← map_map, Polynomial.map_ne_zero_iff hψ]
  refine ((p.map (ψ.comp (algebraMap R K))).roots.toFinset.finite_toSet.image orderOf).subset ?_
  rintro m ⟨hm, n, hdvd⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm Nat.cast_zero
  have : NeZero m := ⟨hm0⟩
  have : NeZero (m : L) := ⟨by simpa using hψ.ne hm⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic m L)
    (degree_cyclotomic_pos m L (Nat.pos_of_ne_zero hm0)).ne'
  have hζ' : IsPrimitiveRoot ζ m := isRoot_cyclotomic_iff.1 hζ
  refine ⟨ζ, ?_, hζ'.eq_orderOf.symm⟩
  have h := eval₂_dvd (ψ.comp (algebraMap R K)) ζ hdvd
  rw [hζ'.eval₂_cyclotomic, zero_dvd_iff, eval₂_pow] at h
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp', IsRoot.def, eval_map]
  exact IsNilpotent.eq_zero ⟨n, h⟩

end Polynomial
