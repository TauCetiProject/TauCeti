/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Map

import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# A criterion for restrictions with proper image

For sets of orders `T ⊆ S` with `T` finite, an injective restriction `R[q]^S → R[q]^T` between
Habiro's cyclotomic completions is not surjective when some positive order `k ∈ S` has cyclotomic
polynomial coprime to those of the orders of `T` over a nonzero quotient `R ⧸ I`. A polynomial
that is a unit of `R[q]^T` but not of `R[q]^S` witnesses this. The criterion assumes neither
adjacency of orders nor separation of `R`.

## Main results

* `TauCeti.CycloCompletion.restrict_not_surjective`: an injective restriction to a finite set of
  orders `T` is not surjective when the source has a positive order whose cyclotomic polynomial is
  coprime to those of the orders of `T` over a nonzero quotient of `R`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, Proposition 7.4, pp. 1144–1145, which proves three cases over `ℤ` by
  comparing `p`-adic residues.
-/

public section

open Polynomial

namespace TauCeti

namespace CycloCompletion

variable {R : Type*} [CommRing R]

/-- **Restrictions with proper image.** An injective restriction `R[q]^S → R[q]^T` to a finite
set of orders `T` is not surjective when some positive order `k ∈ S` has cyclotomic polynomial
coprime to those of the orders of `T` over a nonzero quotient `R ⧸ I`. -/
theorem restrict_not_surjective {S T : Set ℕ} (hTS : T ⊆ S)
    (hinj : Function.Injective (restrict R hTS)) (hT : T.Finite) {k : ℕ} (hk : k ∈ S)
    (hk0 : 0 < k) {I : Ideal R} (hI : I ≠ ⊤)
    (hkT : ∀ t ∈ T, IsCoprime (cyclotomic k (R ⧸ I)) (cyclotomic t (R ⧸ I))) :
    ¬Function.Surjective (restrict R hTS) := by
  -- Lift a Bézout relation `a Φ_k + b F = 1` over `R ⧸ I`, where `F` is the product of the `Φ_t`.
  obtain ⟨a, b, hab⟩ : IsCoprime (cyclotomic k (R ⧸ I)) (cycloProd (R ⧸ I) hT) := by
    rw [cycloProd_def]
    exact IsCoprime.prod_right fun t ht ↦ hkT t (hT.mem_toFinset.1 ht)
  obtain ⟨b, rfl⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective b
  -- Modulo `I`, the polynomial `1 - b F` becomes `a Φ_k`.
  have hsub : (1 - b * cycloProd R hT).map (Ideal.Quotient.mk I) = a * cyclotomic k (R ⧸ I) := by
    rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_cycloProd, ← hab,
      add_sub_cancel_right]
  -- The polynomial `1 - b F` is coprime to `F`, so it is a unit of `R[q]^T`.
  have hT' : IsUnit (fromPoly R T (1 - b * cycloProd R hT)) :=
    isUnit_fromPoly_iff_forall_isCoprime.2 fun t ht ↦
      IsCoprime.of_isCoprime_of_dvd_left ⟨b, 1, by ring⟩ (cyclotomic_dvd_cycloProd hT ht)
  -- A bijective restriction would make it a unit of `R[q]^S`, so `a Φ_k` would be coprime to
  -- `Φ_k` over the nonzero ring `R ⧸ I`, which `k > 0` rules out.
  intro hsurj
  have hbij : Function.Bijective (restrict R hTS) := ⟨hinj, hsurj⟩
  have hS : IsUnit (fromPoly R S (1 - b * cycloProd R hT)) := by
    rwa [← isUnit_map_iff (AlgEquiv.ofBijective _ hbij), AlgEquiv.coe_ofBijective,
      restrict_fromPoly]
  have h := (isUnit_fromPoly_iff_forall_isCoprime.1 hS k hk).map (mapRingHom (Ideal.Quotient.mk I))
  rw [coe_mapRingHom, hsub, map_cyclotomic] at h
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  exact not_subsingleton (R ⧸ I)
    ((isUnit_cyclotomic_iff hk0.ne').1 (isCoprime_self.1 h.of_mul_right_right))

end CycloCompletion

end TauCeti
