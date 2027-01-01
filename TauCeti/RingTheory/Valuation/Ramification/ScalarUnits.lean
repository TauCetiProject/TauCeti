/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupWithZero.Range
public import TauCeti.RingTheory.IntegralOrder.ScalarUnits
public import TauCeti.RingTheory.Valuation.Ramification.Idx

/-!
# Scalar units and the ramification index of a valuation

Let `w` be a valuation on an algebra `D` over a field `K`, and let `Λ` be a subalgebra of `D`, over
any coefficient ring, that is the ring of integers of `w`: `x ∈ Λ ↔ w x ≤ 1`. The unit group `Λˣ` is
the kernel of `w` on `Dˣ`, and the subgroup `K^× Λ^×` of `Dˣ`
(`TauCeti.IntegralOrder.scalarUnits`) is the preimage of the value group `Γ_{w|_K}` of the scalars,
so it is normal. When `D` is a division ring, `w` induces an isomorphism
`Dˣ / K^× Λ^× ≃* Γ_w / Γ_{w|_K}`, so the order of `Dˣ / K^× Λ^×` is the ramification index of `w`
over `K`.

## Main definitions

* `Valuation.quotientScalarUnitsEquiv`: the isomorphism `Dˣ / K^× Λ^× ≃* Γ_w / Γ_{w|_K}`.

## Main results

* `Valuation.mem_units_iff_map_eq_one` and `Valuation.ker_unitsToValueGroup`: `Λˣ` consists of the
  units of `D` of valuation `1`, so it is the kernel of `w` on `Dˣ`.
* `Valuation.scalarUnits_eq_comap`: `K^× Λ^×` is the preimage of the value group of the scalars.
* `Valuation.normal_scalarUnits`: `K^× Λ^×` is normal in `Dˣ`.
* `Valuation.natCard_quotient_scalarUnits`: the order of `Dˣ / K^× Λ^×` is the ramification index.
* `Valuation.isCyclic_quotient_scalarUnits`: `Dˣ / K^× Λ^×` is cyclic when the value group of `w`
  is.
-/

public section

open TauCeti.IntegralOrder

namespace Valuation

section Units

variable {R D Γ : Type*} [CommSemiring R] [Ring D] [Algebra R D]
  [LinearOrderedCommMonoidWithZero Γ] (w : Valuation D Γ) {Λ : Subalgebra R D}

/-- The units of the ring of integers `Λ` of a valuation `w` are the units of valuation `1`. -/
theorem mem_units_iff_map_eq_one (hΛ : ∀ x, x ∈ Λ ↔ w x ≤ 1) {x : Dˣ} :
    x ∈ Λ.toSubmonoid.units ↔ w x = 1 := by
  have hmul : w x * w ↑x⁻¹ = 1 := by rw [← map_mul, x.mul_inv, map_one]
  simp only [Submonoid.mem_units_iff, Subalgebra.mem_toSubsemiring, Subsemiring.mem_toSubmonoid, hΛ]
  refine ⟨fun h ↦ le_antisymm h.1 ?_, fun h ↦ ⟨h.le, ?_⟩⟩
  · exact hmul ▸ mul_le_of_le_one_right' h.2
  · rw [h, one_mul] at hmul
    exact hmul.le

/-- The unit group of the ring of integers `Λ` of a valuation `w` on `D` is the kernel of `w` on
`Dˣ`. -/
theorem ker_unitsToValueGroup (hΛ : ∀ x, x ∈ Λ ↔ w x ≤ 1) :
    w.toMonoidWithZeroHom.unitsToValueGroup.ker = Λ.toSubmonoid.units := by
  ext x
  simp only [w.mem_units_iff_map_eq_one hΛ, MonoidHom.mem_ker, Subtype.ext_iff, Units.ext_iff,
    MonoidWithZeroHom.coe_unitsToValueGroup, coe_toMonoidWithZeroHom, OneMemClass.coe_one,
    Units.val_one]

end Units

section ScalarUnits

variable {R K D Γ : Type*} [CommSemiring R] [Field K] [LinearOrderedCommGroupWithZero Γ]

section Ring

variable [Ring D] [Algebra K D] [Algebra R D] (w : Valuation D Γ) {Λ : Subalgebra R D}

/-- **`K^× Λ^×` is the preimage of the value group of the scalars**: if `Λ` is the ring of integers
of a valuation `w` on a `K`-algebra `D`, then a unit `x` of `D` is a scalar times a unit of `Λ`
exactly when `w x` is the value of a scalar. -/
theorem scalarUnits_eq_comap (hΛ : ∀ x, x ∈ Λ ↔ w x ≤ 1) :
    scalarUnits K Λ = ((w.comap (algebraMap K D)).valueGroup.subgroupOf w.valueGroup).comap
      w.toMonoidWithZeroHom.unitsToValueGroup := by
  refine le_antisymm (scalarUnits_le_iff.2 ⟨?_, ?_⟩) fun x hx ↦ ?_
  · rintro _ ⟨t, rfl⟩
    refine MonoidWithZeroHom.mem_valueGroup _ ⟨t, ?_⟩
    simp
  · rw [← w.ker_unitsToValueGroup hΛ]
    exact MonoidHom.ker_le_comap _ _
  · -- `x = t (t⁻¹ x)` with `t⁻¹ x ∈ Λˣ`
    obtain ⟨t, ht⟩ := MonoidWithZeroHom.mem_valueGroup_iff.1 hx
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact Units.ne_zero _ (ht.symm.trans (map_zero _))
    set s := Units.map (algebraMap K D : K →* D) (Units.mk0 t ht0)
    have hs : w.toMonoidWithZeroHom.unitsToValueGroup s =
        w.toMonoidWithZeroHom.unitsToValueGroup x :=
      Subtype.ext <| Units.ext <| by simpa [s] using ht
    have hu : s⁻¹ * x ∈ Λ.toSubmonoid.units := by
      rw [← w.ker_unitsToValueGroup hΛ, MonoidHom.mem_ker, map_mul, _root_.map_inv, hs,
        inv_mul_cancel]
    exact mem_scalarUnits_iff.2 ⟨Units.mk0 t ht0, _, hu, mul_inv_cancel_left s x⟩

variable (K) in
/-- If `Λ` is the ring of integers of a valuation on a `K`-algebra `D`, then `K^× Λ^×` is a normal
subgroup of `Dˣ`, as a preimage of a subgroup of an abelian group. -/
theorem normal_scalarUnits (hΛ : ∀ x, x ∈ Λ ↔ w x ≤ 1) : (scalarUnits K Λ).Normal := by
  rw [w.scalarUnits_eq_comap hΛ]
  infer_instance

end Ring

section DivisionRing

variable (K) [DivisionRing D] [Algebra K D] [Algebra R D] (w : Valuation D Γ) {Λ : Subalgebra R D}

/-- **The quotient `Dˣ / K^× Λ^×` is the quotient of the value groups** `Γ_w / Γ_{w|_K}`, for a
valuation `w` on a division algebra `D` over a field `K`, with ring of integers `Λ`. The normality
of `K^× Λ^×` is `Valuation.normal_scalarUnits`. -/
noncomputable def quotientScalarUnitsEquiv (hΛ : ∀ x, x ∈ Λ ↔ w x ≤ 1)
    [(scalarUnits K Λ).Normal] :
    Dˣ ⧸ scalarUnits K Λ ≃*
      w.valueGroup ⧸ (w.comap (algebraMap K D)).valueGroup.subgroupOf w.valueGroup :=
  QuotientGroup.liftEquiv _
    (φ := (QuotientGroup.mk' _).comp w.toMonoidWithZeroHom.unitsToValueGroup)
    ((QuotientGroup.mk'_surjective _).comp (MonoidWithZeroHom.unitsToValueGroup_surjective _))
    (by rw [w.scalarUnits_eq_comap hΛ, ← MonoidHom.comap_ker, QuotientGroup.ker_mk'])

/-- The isomorphism `Dˣ / K^× Λ^× ≃* Γ_w / Γ_{w|_K}` sends the class of `x` to the class of
`w x`. -/
@[simp]
theorem quotientScalarUnitsEquiv_mk (hΛ : ∀ x, x ∈ Λ ↔ w x ≤ 1) [(scalarUnits K Λ).Normal]
    (x : Dˣ) :
    w.quotientScalarUnitsEquiv K hΛ (x : Dˣ ⧸ scalarUnits K Λ) =
      QuotientGroup.mk (w.toMonoidWithZeroHom.unitsToValueGroup x) := by
  rw [quotientScalarUnitsEquiv, QuotientGroup.liftEquiv_coe, MonoidHom.comp_apply,
    QuotientGroup.mk'_apply]

/-- **The order of `Dˣ / K^× Λ^×` is the ramification index** of `w` over `K`, for a valuation `w`
on a division algebra `D` over a field `K`, with ring of integers `Λ`. -/
theorem natCard_quotient_scalarUnits (hΛ : ∀ x, x ∈ Λ ↔ w x ≤ 1) :
    Nat.card (Dˣ ⧸ scalarUnits K Λ) = w.ramificationIdx K := by
  have := w.normal_scalarUnits K hΛ
  exact (Nat.card_congr (w.quotientScalarUnitsEquiv K hΛ).toEquiv).trans
    w.natCard_quotient_valueGroup_eq_ramificationIdx

/-- **`Dˣ / K^× Λ^×` is cyclic when the value group of `w` is**, for a valuation `w` on a division
algebra `D` over a field `K`, with ring of integers `Λ`: it is a quotient of the value group,
through `Valuation.quotientScalarUnitsEquiv`. -/
theorem isCyclic_quotient_scalarUnits (hΛ : ∀ x, x ∈ Λ ↔ w x ≤ 1) [(scalarUnits K Λ).Normal]
    [IsCyclic w.valueGroup] : IsCyclic (Dˣ ⧸ scalarUnits K Λ) :=
  isCyclic_of_surjective ((w.quotientScalarUnitsEquiv K hΛ).symm.toMonoidHom.comp
    (QuotientGroup.mk' _))
    ((w.quotientScalarUnitsEquiv K hΛ).symm.surjective.comp (QuotientGroup.mk'_surjective _))

end DivisionRing

end ScalarUnits

end Valuation
