/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Submonoid.Iterate
public import TauCeti.RingTheory.DeltaRing.Basic
public import TauCeti.RingTheory.Ideal.Quotient.Submonoid
import TauCeti.Algebra.Ring.Frobenius.Lift

/-!
# Submonoids and Frobenius lifts

`TauCeti.DeltaRing.IsFrobeniusLift.addIdeal_iterateClosure_eq` shows that adjoining Frobenius
iterates before adding an ideal containing `p` gives the same denominators.
-/

public section

namespace TauCeti.DeltaRing.IsFrobeniusLift

variable {p : ℕ} {A : Type*} [CommRing A] {I : Ideal A} {φ : A →+* A}

/-- Frobenius saturation does not affect the denominators after localization along
`V(I)` for any ideal containing `p`. This holds for an ordinary Frobenius lift. -/
theorem addIdeal_iterateClosure_eq (hφ : IsFrobeniusLift p φ) (S : Submonoid A)
    (hp : (p : A) ∈ I) : (S.iterateClosure φ).addIdeal I = S.addIdeal I := by
  have h : S.iterateClosure φ ≤ S.addIdeal I := by
    refine (S.iterateClosure_le_iff φ).mpr fun n x hx ↦
      Submonoid.mem_addIdeal.mpr ⟨x ^ p ^ n, S.pow_mem hx _, ?_⟩
    exact I.mem_of_dvd (dvd_pow_apply_sub_pow_pow hφ.dvd_sub_pow n x) hp
  exact le_antisymm ((Submonoid.addIdeal_mono h).trans (S.addIdeal_addIdeal I).le)
    (Submonoid.addIdeal_mono (S.le_iterateClosure φ))

end TauCeti.DeltaRing.IsFrobeniusLift
