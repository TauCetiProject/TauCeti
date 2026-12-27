/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeRham.KoszulFiltration

/-!
# Leibniz on tensor representatives of the Katz–Oda boundary
-/

public section

open KaehlerDifferential TensorProduct Submodule

namespace TauCeti.DeRham

variable (R A S : Type*) [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
  [Algebra A S] [IsScalarTower R A S]

/-- If t represents the absolute differential of a lift modulo the second
Koszul step, then a t + da ⊗ ω represents the differential of the scaled lift.
The local function δ writes the output degree as 1 + n for the comparison map. -/
theorem koszulGradedMap_leibniz {n : ℕ} (a : A) (ω : Forms R S n)
    (t : Forms R A 1 ⊗[A] Forms A S n) :
    let δ := fun ξ : Forms R S n ↦
      (⟨(d R S n ξ).val, by rw [Nat.add_comm 1 n]; exact (d R S n ξ).property⟩ :
        Forms R S (1 + n))
    koszulGradedMap R A S 1 n t = Submodule.Quotient.mk (δ ω) →
      koszulGradedMap R A S 1 n
        (a • t + (exteriorPower.oneEquiv A Ω[A⁄R]).symm (D R A a) ⊗ₜ
          exteriorPower.map n (map R A S S) ω) =
        Submodule.Quotient.mk (δ (algebraMap A S a • ω)) := by
  intro δ ht
  rw [map_add, _root_.map_smul, ht, koszulGradedMap_tmul_map,
    ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  simp only [δ, Submodule.coe_add, Submodule.coe_smul_of_tower, exteriorPower.coe_wedge,
    d_smul, TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply]
  rw [algebraMap_smul]
  rw [← exteriorPower.ι_oneEquiv, oneEquiv_pullback, LinearEquiv.apply_symm_apply,
    mapSemilinear_D, IsScalarTower.coe_toAlgHom', add_comm]

end TauCeti.DeRham
