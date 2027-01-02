/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.TopologicalBasis
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Regularity on a separated reduction of a topologically free algebra

For an ideal extended from the base, if the quotient is separated then
membership in the extended ideal is detected on all coordinates. In particular
a scalar regular modulo the ideal remains regular after extending the ideal.
This applies to the factorials of a q-divided basis modulo p.
-/

public section

namespace TauCeti.AdicBasis

open Ideal

variable {κ A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {I K : Ideal A}
  (c : AdicBasis κ I B) [IsHausdorff I (B ⧸ K.map (algebraMap A B))]

local notation "J" => Ideal.map (algebraMap A B) K

/-- The coordinates of a topological basis detect ideals with separated quotient. -/
theorem mem_map_iff_forall_coord (x : B) : x ∈ J ↔ ∀ i, c.coord i x ∈ K := by
  constructor
  · intro hx i
    have hx' : x ∈ K • (⊤ : Submodule A B) := by
      rw [Ideal.smul_top_eq_map]
      exact hx
    have h := Submodule.smul_top_le_comap_smul_top K (c.coord i) hx'
    rwa [Submodule.mem_comap, smul_eq_mul, Ideal.mul_top] at h
  intro h
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply IsHausdorff.haus' (I := I)
  intro n
  apply SModEq.zero.mpr
  let f := (Ideal.Quotient.mkₐ A J).toLinearMap
  refine c.mem_of_coord (Submodule.smul_top_le_comap_smul_top (I ^ n) f) fun i ↦ ?_
  rw [Submodule.mem_comap]
  change Ideal.Quotient.mk J (c.coord i x • c.b i) ∈ _
  rw [Algebra.smul_def (c.coord i x) (c.b i), map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_map_of_mem _ (h i)), zero_mul]
  exact zero_mem _

include c in
/-- Regularity in the base quotient implies regularity of the image in the
reduced algebra. No Noetherian or finite generation condition is needed. -/
theorem isLeftRegular_mk_algebraMap {a : A} (ha : IsLeftRegular (Ideal.Quotient.mk K a)) :
    IsLeftRegular (Ideal.Quotient.mk J (algebraMap A B a)) := by
  intro x y h
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective y
  dsimp only at h
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, c.mem_map_iff_forall_coord] at h
  rw [Ideal.Quotient.eq, c.mem_map_iff_forall_coord]
  intro i
  rw [map_sub, ← Ideal.Quotient.eq]
  apply ha
  dsimp only
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
  simpa only [← Algebra.smul_def, map_sub, map_smul, smul_eq_mul] using h i

end TauCeti.AdicBasis
