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
An ideal containing `I` meets `S.addIdeal I` only if it meets `S`
(`Submonoid.disjoint_addIdeal_iff`).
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

/-- An ideal `m` containing `J` is disjoint from the denominators `S.addIdeal J` if and only if it
is disjoint from `S`. -/
theorem disjoint_addIdeal_iff (S : Submonoid R) {J m : Ideal R} [J.IsTwoSided] (hJ : J ≤ m) :
    Disjoint (S.addIdeal J : Set R) (m : Set R) ↔ Disjoint (S : Set R) (m : Set R) := by
  refine ⟨fun h ↦ h.mono_left (S.le_addIdeal J), fun h ↦ Set.disjoint_left.mpr fun x hx hxm ↦ ?_⟩
  obtain ⟨s, hs, hxs⟩ := mem_addIdeal.mp hx
  exact Set.disjoint_left.mp h hs (by simpa using m.sub_mem hxm (hJ hxs))

end Submonoid
