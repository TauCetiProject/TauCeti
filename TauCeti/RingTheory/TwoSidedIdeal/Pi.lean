/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Order.Atoms
public import Mathlib.RingTheory.TwoSidedIdeal.Lattice
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Two-sided ideals of one factor of a product ring

A two-sided ideal `I` of a factor `A i` of a product of rings `∀ i, A i` gives the two-sided ideal
of the product consisting of the elements supported at `i` with component in `I`
(`TwoSidedIdeal.piSingle`). A two-sided ideal of the product below it comes from `A i` too, so this
construction preserves minimal nonzero two-sided ideals.

## Main definitions

* `TwoSidedIdeal.piSingle i I`: the image of `I` under `Pi.single i`.

## Main results

* `TwoSidedIdeal.mem_piSingle`, `TwoSidedIdeal.single_mem_piSingle`: membership.
* `IsAtom.piSingle`: if `I` is a minimal nonzero two-sided ideal, then so is
  `TwoSidedIdeal.piSingle i I`.
-/

public section

variable {ι : Type*} [DecidableEq ι] {A : ι → Type*} [∀ i, NonUnitalNonAssocRing (A i)]

namespace TwoSidedIdeal

/-- The two-sided ideal of the product `∀ i, A i` given by a two-sided ideal `I` of the factor
`A i`: the image of `I` under `Pi.single i`. -/
def piSingle (i : ι) (I : TwoSidedIdeal (A i)) : TwoSidedIdeal (∀ i, A i) :=
  .mk' (Pi.single i '' I)
    ⟨0, I.zero_mem, Pi.single_zero i⟩
    (by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, I.add_mem hx hy, Pi.single_add i x y⟩)
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, I.neg_mem hx, Pi.single_neg i x⟩)
    (by rintro r _ ⟨x, hx, rfl⟩
        exact ⟨r i * x, I.mul_mem_left _ _ hx, Pi.single_mul_right x⟩)
    (by rintro _ r ⟨x, hx, rfl⟩
        exact ⟨x * r i, I.mul_mem_right _ _ hx, Pi.single_mul_left x⟩)

variable {i : ι} {I : TwoSidedIdeal (A i)}

theorem mem_piSingle {y : ∀ i, A i} : y ∈ piSingle i I ↔ ∃ x ∈ I, Pi.single i x = y :=
  mem_mk' ..

@[simp]
theorem single_mem_piSingle {x : A i} : Pi.single i x ∈ piSingle i I ↔ x ∈ I := by
  rw [mem_piSingle]
  exact ⟨fun ⟨_, hz, h⟩ ↦ Pi.single_injective i h ▸ hz, fun h ↦ ⟨x, h, rfl⟩⟩

end TwoSidedIdeal

open TwoSidedIdeal

/-- A minimal nonzero two-sided ideal of a factor `A i` gives a minimal nonzero two-sided ideal of
the product. -/
theorem IsAtom.piSingle {i : ι} {I : TwoSidedIdeal (A i)} (hI : IsAtom I) :
    IsAtom (TwoSidedIdeal.piSingle i I) := by
  -- The elements of an ideal `J ≤ piSingle i I` are supported at `i`, so `J` comes from `A i`.
  let s : A i →ₙ+* ∀ i, A i := { AddMonoidHom.single A i with map_mul' := Pi.single_mul i }
  have hs (J : TwoSidedIdeal (∀ i, A i)) (x : A i) : x ∈ J.comap s ↔ Pi.single i x ∈ J :=
    mem_comap s
  refine isAtom_iff_le_of_ge.mpr ⟨fun hbot ↦ hI.1 <| eq_bot_iff.mpr fun x hx ↦ ?_,
    fun J hJ0 hle ↦ ?_⟩
  · have := single_mem_piSingle.mpr hx
    simpa [hbot, mem_bot] using this
  have hJ : I ≤ J.comap s := by
    refine (isAtom_iff_le_of_ge.mp hI).2 _ (fun hbot ↦ hJ0 <| eq_bot_iff.mpr fun y hy ↦ ?_)
      fun x hx ↦ single_mem_piSingle.mp (hle ((hs J x).mp hx))
    obtain ⟨x, -, rfl⟩ := mem_piSingle.mp (hle hy)
    have hx := (hs J x).mpr hy
    rw [hbot, mem_bot] at hx
    simp [hx]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_piSingle.mp hy
  exact (hs J x).mp (hJ hx)
