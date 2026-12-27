/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeRham.KoszulFiltration

/-!
# Cycles in the Koszul graded pieces
-/

public section

open KaehlerDifferential TensorProduct Submodule

namespace TauCeti.DeRham

variable (R A S : Type*) [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
  [Algebra A S] [IsScalarTower R A S]

/-- A form represents a cycle in the graded piece exactly when its class admits
a tensor representative and every such representative is relatively closed.
Only the comparison in the next degree needs to be injective. -/
theorem koszul_cycle_iff {r j : ℕ} (ω : Forms R S (r + j))
    (hi : Function.Injective (koszulGradedMap R A S r (j + 1))) :
    ω ∈ koszulFiltration R A S (r + j) r ∧
        d R S (r + j) ω ∈ koszulFiltration R A S (r + j + 1) (r + 1) ↔
      (∃ t, koszulGradedMap R A S r j t = Submodule.Quotient.mk ω) ∧
      ∀ t, koszulGradedMap R A S r j t = Submodule.Quotient.mk ω →
        (d A S j).lTensor (Forms R A r) t = 0 := by
  have hc (t) (ht : koszulGradedMap R A S r j t = Submodule.Quotient.mk ω) :
      d R S (r + j) ω ∈ koszulFiltration R A S (r + j + 1) (r + 1) ↔
        (d A S j).lTensor (Forms R A r) t = 0 := by
    rw [← Submodule.Quotient.mk_eq_zero, ← koszulQuotientD_mk, ← ht,
      koszulQuotientD_koszulGradedMap]
    have hu : IsUnit ((-1 : ℤ) ^ r) := isUnit_one.neg.pow r
    rw [hu.smul_eq_zero, map_eq_zero_iff _ hi]
  constructor
  · rintro ⟨hω, hd⟩
    refine ⟨?_, fun t ht ↦ (hc t ht).mp hd⟩
    rw [← LinearMap.mem_range, range_koszulGradedMap]
    exact ⟨ω, hω, Submodule.mkQ_apply _ _⟩
  · rintro ⟨⟨t, ht⟩, h⟩
    refine ⟨?_, (hc t ht).mpr (h t ht)⟩
    have hm := LinearMap.mem_range_self (koszulGradedMap R A S r j) t
    rw [ht, range_koszulGradedMap] at hm
    obtain ⟨η, hη, he⟩ := hm
    rw [Submodule.mkQ_apply, Submodule.Quotient.eq] at he
    exact (sub_mem_iff_right _ hη).mp
      (Submodule.exteriorPowerFiltration_antitone _ _ (Nat.le_succ r) he)

end TauCeti.DeRham
