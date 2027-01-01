/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps

/-!
# The kernel of a ring homomorphism from representatives in a smaller ring

Let `i : A →+* D` be a ring homomorphism whose image meets every residue class modulo an ideal `J`
of `D`. A ring homomorphism `g` on `D` that kills `J` has kernel exactly `J` as soon as the elements
of `A` killed by `g.comp i` land in `J` (`RingHom.ker_eq_of_ker_comp_le_of_exists_sub_mem`). For
example, this computes the kernel of the augmentation of a divided-power envelope of `A` from the
kernel of the map on `A`.

## Provenance

The argument follows David Loeffler's TauCeti pull request #71554, where it is applied to Fontaine's
map on the divided-power envelope.
-/

public section

/-- Let `i : A →+* D` hit every residue class modulo an ideal `J` of `D`. If `g` kills `J` and
the elements of `A` killed by `g.comp i` land in `J`, then `J` is the whole kernel of `g`. -/
theorem RingHom.ker_eq_of_ker_comp_le_of_exists_sub_mem {A D T : Type*} [Semiring A] [Ring D]
    [Semiring T] (i : A →+* D) (g : D →+* T) {J : Ideal D} (hJ : J ≤ RingHom.ker g)
    (hker : RingHom.ker (g.comp i) ≤ J.comap i) (hrep : ∀ d, ∃ a, d - i a ∈ J) :
    RingHom.ker g = J := by
  refine le_antisymm (fun d hd ↦ ?_) hJ
  obtain ⟨a, ha⟩ := hrep d
  have ha' : i a ∈ RingHom.ker g := (Submodule.sub_mem_iff_right _ hd).mp (hJ ha)
  simpa using add_mem ha (hker ha')
