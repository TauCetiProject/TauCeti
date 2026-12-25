/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
import TauCeti.RingTheory.Kaehler.FormallyEtale
import TauCeti.RingTheory.OrzechProperty

/-!
# Unramified maps between smooth algebras of the same relative dimension

Let `R → S → T` be commutative rings with `T` formally smooth over `R` and formally unramified
over `S`. The map `T ⊗[S] Ω[S⁄R] → Ω[T⁄R]` is then surjective. If `Ω[S⁄R]` is finite free over `S`,
of rank at most the rank of `Ω[T⁄R]` over `T`, this surjection is bijective, so `T` is formally
étale over `S`.

## Main results

* `TauCeti.formallyEtale_of_formallyUnramified_of_finrank_le`: the criterion above.
-/

public section

open Module TensorProduct KaehlerDifferential

namespace TauCeti

/-- **Unramified maps between smooth algebras of the same relative dimension are étale.** Let `T`
be formally smooth over `R` and formally unramified over an intermediate algebra `S`. If the
differentials `Ω[S⁄R]` are finite free over `S`, of rank at most that of `Ω[T⁄R]` over `T`, then `T`
is formally étale over `S`. -/
theorem formallyEtale_of_formallyUnramified_of_finrank_le {R S T : Type*} [CommRing R]
    [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.FormallySmooth R T] [Algebra.FormallyUnramified S T] [Module.Free S Ω[S⁄R]]
    [Module.Finite S Ω[S⁄R]] (h : finrank S Ω[S⁄R] ≤ finrank T Ω[T⁄R]) :
    Algebra.FormallyEtale S T := by
  -- The cokernel of `T ⊗[S] Ω[S⁄R] → Ω[T⁄R]` is `Ω[T⁄S]`, which vanishes.
  have hsurj : Function.Surjective (mapBaseChange R S T) := fun x ↦
    (exact_mapBaseChange_map R S T x).mp (Subsingleton.elim _ _)
  refine formallyEtale_of_bijective_mapBaseChange (R := R) (hsurj.bijective_of_finrank_le ?_)
  cases subsingleton_or_nontrivial T
  · rw [finrank_subsingleton, finrank_subsingleton]
  have : Nontrivial S := (algebraMap S T).domain_nontrivial
  rwa [finrank_baseChange]

end TauCeti
