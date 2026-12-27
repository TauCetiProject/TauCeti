/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeRham.KoszulFiltration

/-!
# Relative cycles and lifts of the Katz–Oda boundary
-/

public section

open KaehlerDifferential TensorProduct Submodule

namespace TauCeti.DeRham

variable (R A S : Type*) [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
  [Algebra A S] [IsScalarTower R A S]

/-- The relative image of an absolute form is closed exactly when its absolute
differential modulo K² is represented by a tensor with one base differential.
Here δ records the same differential in degree 1 + n. -/
theorem relative_closed_iff_exists_koszulGradedMap {n : ℕ} (ω : Forms R S n) :
    let δ : Forms R S (1 + n) :=
      ⟨(d R S n ω).val, by rw [Nat.add_comm 1 n]; exact (d R S n ω).property⟩
    d A S n (exteriorPower.map n (map R A S S) ω) = 0 ↔
      ∃ t, koszulGradedMap R A S 1 n t = Submodule.Quotient.mk δ := by
  intro δ
  have shift {m : ℕ} (e : n + 1 = m) (x : Forms R S m)
      (hx : x.val = (d R S n ω).val) :
      d R S n ω ∈ koszulFiltration R A S (n + 1) 1 ↔ x ∈ koszulFiltration R A S m 1 := by
    subst m
    rw [Subtype.ext hx]
  rw [← exteriorPower_map_map_d, ← LinearMap.mem_ker,
    TauCeti.exteriorPower.ker_map_of_surjective (map_surjective R A S),
    (exact_mapBaseChange_map R A S).linearMap_ker_eq]
  rw [shift (Nat.add_comm n 1) δ (by simp only [δ]),
    ← LinearMap.mem_range, range_koszulGradedMap]
  constructor
  · exact fun h ↦ ⟨δ, h, Submodule.mkQ_apply _ _⟩
  · rintro ⟨η, hη, he⟩
    rw [Submodule.mkQ_apply, Submodule.Quotient.eq] at he
    exact (sub_mem_iff_right _ hη).mp
      (Submodule.exteriorPowerFiltration_antitone _ _ (Nat.le_succ 1) he)

end TauCeti.DeRham
