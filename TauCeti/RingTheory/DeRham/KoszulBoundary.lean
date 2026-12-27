/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeRham.KoszulFiltration

/-!
# Change of representatives for the Koszul boundary
-/

public section

open KaehlerDifferential TensorProduct Submodule

namespace TauCeti.DeRham

variable (R A S : Type*) [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
  [Algebra A S] [IsScalarTower R A S]

/-- Two lifts equal modulo Kʳ give boundary tensors differing by a relative
boundary. The witness represents the difference of the lifts themselves.
For the Katz–Oda boundary r = 1, the relative differential has a minus sign. -/
theorem koszulGradedMap_sub_boundary {r j : ℕ} {ω η : Forms R S (r + j)}
    (h : ω - η ∈ koszulFiltration R A S (r + j) r)
    (hi : Function.Injective (koszulGradedMap R A S r (j + 1)))
    {t u : Forms R A r ⊗[A] Forms A S (j + 1)}
    (ht : koszulGradedMap R A S r (j + 1) t = Submodule.Quotient.mk (d R S (r + j) ω))
    (hu : koszulGradedMap R A S r (j + 1) u = Submodule.Quotient.mk (d R S (r + j) η)) :
    ∃ v, koszulGradedMap R A S r j v = Submodule.Quotient.mk (ω - η) ∧
      t - u = (-1 : ℤ) ^ r • (d A S j).lTensor (Forms R A r) v := by
  obtain ⟨v, hv⟩ : Submodule.Quotient.mk (ω - η) ∈
      LinearMap.range (koszulGradedMap R A S r j) := by
    rw [range_koszulGradedMap]
    exact ⟨ω - η, h, Submodule.mkQ_apply _ _⟩
  refine ⟨v, hv, hi ?_⟩
  rw [map_sub, ht, hu, ← Submodule.Quotient.mk_sub, ← map_sub]
  rw [map_zsmul, ← koszulQuotientD_koszulGradedMap, hv, koszulQuotientD_mk]

end TauCeti.DeRham
