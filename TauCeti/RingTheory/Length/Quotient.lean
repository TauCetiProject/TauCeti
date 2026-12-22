/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.Quotient
import TauCeti.RingTheory.Length

/-!
# The colength of an ideal

The colength of an ideal `I` of a ring `A` is the length `ℓ_A(A ⧸ I)` of the quotient. This file
records two facts about it used when colengths are compared across local rings of schemes:

* `Ideal.length_quotient_map_ringEquiv`: a ring isomorphism `e : A ≃+* B` carries the colength of
  `I` to the colength of `e(I)`;
* `TauCeti.exists_maximalIdeal_pow_le_of_length_quotient_ne_top`: an ideal of finite colength in a
  local ring contains a power of the maximal ideal.
-/

public section

open IsLocalRing

namespace Ideal

/-- **Length of a quotient along a ring isomorphism.** A ring isomorphism `e : A ≃+* B`
identifies `B ⧸ e(I)` over `B` with `A ⧸ I` over `A`, so the two have the same length. -/
theorem length_quotient_map_ringEquiv {A B : Type*} [Ring A] [Ring B] (I : Ideal A)
    (e : A ≃+* B) : Module.length B (B ⧸ I.map (e : A →+* B)) = Module.length A (A ⧸ I) := by
  rw [length_quotient_map_of_surjective I e.surjective,
    (RingHom.injective_iff_ker_eq_bot _).mp e.injective, sup_bot_eq]

end Ideal

namespace TauCeti

/-- An ideal of finite colength in a local ring contains a power of the maximal ideal: the
quotient is then an Artinian local ring, whose maximal ideal is nilpotent. -/
theorem exists_maximalIdeal_pow_le_of_length_quotient_ne_top {A : Type*} [CommRing A]
    [IsLocalRing A] {I : Ideal A} (h : Module.length A (A ⧸ I) ≠ ⊤) :
    ∃ n : ℕ, maximalIdeal A ^ n ≤ I := by
  have : IsArtinianRing (A ⧸ I) :=
    isArtinian_of_tower A (isFiniteLength_iff_isNoetherian_isArtinian.mp
      (Module.length_ne_top_iff.mp h)).2
  exact exists_maximalIdeal_pow_le_of_isArtinianRing_quotient I

end TauCeti
