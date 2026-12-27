/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeRham.KoszulFiltration

/-!
# The Katz–Oda Leibniz correction

For the tower R → A → S, the commutator of the differential modulo K² with
multiplication by a base element depends only on the relative form. This allows
the two terms of the Leibniz calculation to use different absolute lifts.

## References

* N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect to
  parameters*.
-/

public section

open KaehlerDifferential Submodule

namespace TauCeti.DeRham

/-- Modulo K² the scalar correction is the wedge of da with any lift of the relative
form, without a smoothness or closedness assumption. -/
theorem koszulQuotientD_smul_sub (R A S : Type*) [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S] [Algebra A S] [IsScalarTower R A S]
    (a : A) {n : ℕ} {ω η : Forms R S n}
    (h : exteriorPower.map n (map R A S S) ω = exteriorPower.map n (map R A S S) η) :
    koszulQuotientD R A S n 2 (Submodule.Quotient.mk (algebraMap A S a • ω)) -
        algebraMap A S a • koszulQuotientD R A S n 2 (Submodule.Quotient.mk ω) =
      Submodule.Quotient.mk (TauCeti.ExteriorAlgebra.wedgeLeft (D R S (algebraMap A S a)) n η) := by
  have hk : ω - η ∈ LinearMap.ker (exteriorPower.map n (map R A S S)) :=
    LinearMap.mem_ker.mpr (by rw [map_sub, h, sub_self])
  rw [TauCeti.exteriorPower.ker_map_of_surjective (map_surjective R A S),
    (exact_mapBaseChange_map R A S).linearMap_ker_eq] at hk
  rw [koszulQuotientD_mk, koszulQuotientD_mk, d_smul, Submodule.Quotient.mk_add,
    Submodule.Quotient.mk_smul, add_sub_cancel_right, Submodule.Quotient.eq, ← map_sub]
  refine mem_exteriorPowerFiltration_of_coe_eq_mul
    (pullback_mem_koszulFiltration R A S ((exteriorPower.oneEquiv A Ω[A⁄R]).symm (D R A a))) hk ?_
  rw [TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, ← exteriorPower.ι_oneEquiv,
    oneEquiv_pullback, LinearEquiv.apply_symm_apply, mapSemilinear_D]
  simp only [IsScalarTower.coe_toAlgHom']

end TauCeti.DeRham
