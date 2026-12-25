/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Submonoids modulo a two-sided ideal

`Submonoid.addIdeal` takes the inverse image of the image in the quotient ring.
Its members are precisely the elements congruent to a member of the original submonoid.
-/

public section

variable {R : Type*} [Ring R] {S : Submonoid R} {I : Ideal R}

namespace Submonoid

/-- The submonoid of elements congruent modulo `I` to an element of `S`. -/
def addIdeal (S : Submonoid R) (I : Ideal R) [I.IsTwoSided] : Submonoid R :=
  (S.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I)

variable [I.IsTwoSided]

theorem addIdeal_def :
    S.addIdeal I = (S.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) := by
  unfold addIdeal
  rfl

@[simp]
theorem mem_addIdeal {x : R} : x ∈ S.addIdeal I ↔ ∃ s ∈ S, x - s ∈ I := by
  simp only [addIdeal_def, mem_comap, mem_map, Ideal.Quotient.eq, sub_mem_comm_iff]

theorem le_addIdeal (S : Submonoid R) (I : Ideal R) [I.IsTwoSided] : S ≤ S.addIdeal I :=
  S.le_comap_map

/-- Enlarging the original submonoid enlarges the denominators modulo `I`. -/
theorem addIdeal_mono {T : Submonoid R} (h : S ≤ T) : S.addIdeal I ≤ T.addIdeal I :=
  (gc_map_comap (Ideal.Quotient.mk I)).monotone_u
    ((gc_map_comap (Ideal.Quotient.mk I)).monotone_l h)

/-- Adding the ideal twice gives no new denominators. -/
@[simp]
theorem addIdeal_addIdeal (S : Submonoid R) (I : Ideal R) [I.IsTwoSided] :
    (S.addIdeal I).addIdeal I = S.addIdeal I := by
  unfold addIdeal
  rw [map_comap_map]

end Submonoid
