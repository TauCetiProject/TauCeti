/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Seminormal.Basic
import TauCeti.RingTheory.Nilpotent.Reduced

/-!
# Seminormality of ring equalizers

For two ring maps from a seminormal ring to a reduced ring, the common root of a square–cube
relation in the equalizer has images with equal squares and cubes. Hence it lies in the equalizer.

## Main results

* `RingHom.isSeminormalRing_eqLocus`: the equalizer subring is seminormal.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory, II: Imperfect period rings*,
  Definition 1.4.1.
* [Stacks, Tag 0EUL](https://stacks.math.columbia.edu/tag/0EUL).
-/

public section

open TauCeti

/-- The equalizer of two ring maps from a seminormal ring to a reduced ring is seminormal. -/
instance RingHom.isSeminormalRing_eqLocus {A B : Type*} [CommRing A] [Ring B]
    [IsSeminormalRing A] [IsReduced B] (f g : A →+* B) : IsSeminormalRing (f.eqLocus g) where
  toIsReduced := isReduced_of_injective (f.eqLocus g).subtype (f.eqLocus g).subtype_injective
  exists_eq_pow x y h := by
    obtain ⟨z, hx, hy⟩ := IsSeminormalRing.exists_eq_pow (x : A) (y : A) (by
      simpa only [Subring.coe_pow] using congrArg Subtype.val h)
    have hz : z ∈ f.eqLocus g := RingHom.mem_eqLocus.mpr <|
      eq_of_sq_eq_sq_of_pow_three_eq
        (by rw [← map_pow, ← map_pow, ← hy]; exact RingHom.mem_eqLocus.mp y.property)
        (by rw [← map_pow, ← map_pow, ← hx]; exact RingHom.mem_eqLocus.mp x.property)
    let w : f.eqLocus g := ⟨z, hz⟩
    exact ⟨w, Subtype.ext (hx.trans ((f.eqLocus g).coe_pow w 3).symm),
      Subtype.ext (hy.trans ((f.eqLocus g).coe_pow w 2).symm)⟩
