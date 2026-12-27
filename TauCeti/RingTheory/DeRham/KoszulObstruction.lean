/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeRham.KoszulFiltration

/-!
# The obstruction to lifting a closed form through a Koszul step

A primitive of the boundary tensor gives a correction to the absolute form.
For the first step this tests horizontality of a Katz–Oda representative.
-/

public section

open KaehlerDifferential TensorProduct Submodule

namespace TauCeti.DeRham

/-- The signed boundary tensor is exact precisely when the original form can
be corrected in filtration r to be closed modulo filtration r + 1. Only the
graded map in the output degree needs to be injective. -/
theorem koszul_exact_iff_exists_closed_lift (R A S : Type*) [CommRing R] [CommRing A]
    [CommRing S] [Algebra R A] [Algebra R S] [Algebra A S] [IsScalarTower R A S]
    {r j : ℕ} (ω : Forms R S (r + j)) (t : Forms R A r ⊗[A] Forms A S (j + 1))
    (ht : koszulGradedMap R A S r (j + 1) t = Submodule.Quotient.mk (d R S (r + j) ω))
    (hi : Function.Injective (koszulGradedMap R A S r (j + 1))) :
    (∃ v, t = (-1 : ℤ) ^ r • (d A S j).lTensor (Forms R A r) v) ↔
      ∃ η ∈ koszulFiltration R A S (r + j) r,
        d R S (r + j) (ω - η) ∈ koszulFiltration R A S (r + j + 1) (r + 1) := by
  have key (η : Forms R S (r + j)) (v)
      (hv : koszulGradedMap R A S r j v = Submodule.Quotient.mk η) :
      t = (-1 : ℤ) ^ r • (d A S j).lTensor (Forms R A r) v ↔
        d R S (r + j) (ω - η) ∈ koszulFiltration R A S (r + j + 1) (r + 1) := by
    rw [← hi.eq_iff, ht, map_zsmul, ← koszulQuotientD_koszulGradedMap, hv,
      koszulQuotientD_mk, Submodule.Quotient.eq, map_sub]
    rfl
  constructor
  · rintro ⟨v, h⟩
    have hm := LinearMap.mem_range_self (koszulGradedMap R A S r j) v
    rw [range_koszulGradedMap] at hm
    obtain ⟨η, hη, he⟩ := hm
    exact ⟨η, hη, (key η v he.symm).mp h⟩
  · rintro ⟨η, hη, h⟩
    obtain ⟨v, hv⟩ : Submodule.Quotient.mk η ∈ LinearMap.range (koszulGradedMap R A S r j) := by
      rw [range_koszulGradedMap]
      exact ⟨η, hη, Submodule.mkQ_apply _ _⟩
    exact ⟨v, (key η v hv).mpr h⟩

end TauCeti.DeRham
