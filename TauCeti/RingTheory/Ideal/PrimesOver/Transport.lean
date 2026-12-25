/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.Data.Set.Card
import TauCeti.RingTheory.Ideal.Maps

/-!
# Primes above an ideal under a change of base by isomorphism

In a commuting square of ring isomorphisms between two extensions, the upper isomorphism
matches the primes above an ideal with the primes above its image. In particular, the count
used to test complete splitting is unchanged even when the base ring changes.
-/

public section

namespace Ideal

variable {R S R' S' : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
  [CommSemiring R'] [Semiring S'] [Algebra R' S']
  (i : R ≃+* R') (j : S ≃+* S')
  (h : (algebraMap R' S').comp (i : R →+* R') = (j : S →+* S').comp (algebraMap R S))

include h

/-- Transport along compatible isomorphisms preserves and reflects lying over. -/
theorem liesOver_map_ringEquiv_iff {P : Ideal S} {p : Ideal R} :
    (P.map (j : S →+* S')).LiesOver (p.map (i : R →+* R')) ↔ P.LiesOver p := by
  rw [liesOver_iff, liesOver_iff, under_def, under_def,
    ← (comap_injective_of_surjective (i : R →+* R') i.surjective).eq_iff,
    comap_map_of_bijective _ i.bijective, comap_comap, h, ← comap_comap,
    comap_map_of_bijective _ j.bijective]

/-- The number of primes above an ideal is invariant under compatible isomorphisms of
the base and extension rings. -/
theorem ncard_primesOver_map_ringEquiv (p : Ideal R) :
    ((p.map (i : R →+* R')).primesOver S').ncard = (p.primesOver S).ncard := by
  refine (Set.ncard_congr' (Equiv.subtypeEquiv
    j.idealComapOrderIso.symm.toEquiv ?_)).symm
  intro P
  simp only [primesOver, Set.mem_ofPred_eq, OrderIso.coe_toEquiv,
    RingEquiv.idealComapOrderIso_symm_apply, isPrime_map_iff_of_bijective j j.bijective,
    liesOver_map_ringEquiv_iff i j h]

end Ideal
