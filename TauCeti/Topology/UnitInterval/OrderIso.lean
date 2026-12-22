/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
import Mathlib.Order.Monotone.Union
import TauCeti.Topology.UnitInterval.NNReal

/-!
# Order automorphisms of the unit interval and of the half-line

An order automorphism of the unit interval extends to one of `ℝ≥0` by the identity after `1`
(`OrderIso.exists_extend_unitInterval`). Conversely an order automorphism of `ℝ≥0` fixing a time
`t > 0` restricts to `[0, t]` and, after rescaling, gives an order automorphism of the unit
interval (`OrderIso.exists_restrict_unitInterval`). These are the time changes that compare
càdlàg paths on `[0,1]` with càdlàg paths on `[0,∞)`.
-/

public section

open Set unitInterval
open scoped NNReal

namespace OrderIso

/-- The unit interval as the interval `[0, 1]` of `ℝ≥0`. -/
private noncomputable def unitIntervalIic : I ≃o Iic (1 : ℝ≥0) :=
  (orderIsoOfEq _ _ (by rw [NNReal.coe_one])).trans (NNReal.orderIsoIccZeroCoe 1)

private theorem coe_unitIntervalIic (s : I) : (unitIntervalIic s : ℝ≥0) = toNNReal s := by
  ext
  rw [unitIntervalIic, OrderIso.trans_apply, NNReal.orderIsoIccZeroCoe_apply_coe_coe,
    orderIsoOfEq_apply, coe_toNNReal]

/-- An order automorphism of the unit interval extends to the half-line by the identity
after `1`. -/
theorem exists_extend_unitInterval (r : I ≃o I) :
    ∃ φ : ℝ≥0 ≃o ℝ≥0, (∀ s : I, φ (toNNReal s) = toNNReal (r s)) ∧ ∀ t, 1 ≤ t → φ t = t := by
  let ext (r : I ≃o I) : Equiv.Perm ℝ≥0 := Equiv.Perm.extendDomain r.toEquiv unitIntervalIic.toEquiv
  have hunit (r : I ≃o I) (s : I) : ext r (toNNReal s) = toNNReal (r s) := by
    simpa [coe_unitIntervalIic] using
      Equiv.Perm.extendDomain_apply_image r.toEquiv unitIntervalIic.toEquiv s
  have hone (r : I ≃o I) (t : ℝ≥0) (ht : 1 ≤ t) : ext r t = t := by
    rcases ht.eq_or_lt with rfl | ht
    · have h1 : r 1 = 1 := r.map_top
      simpa [h1] using hunit r 1
    · exact Equiv.Perm.extendDomain_apply_not_subtype _ _ (not_le.2 ht)
  have hmono (r : I ≃o I) : Monotone (ext r) := by
    refine MonotoneOn.Iic_union_Ici (a := 1) (fun a ha b hb hab ↦ ?_) fun a ha b hb hab ↦ ?_
    · obtain ⟨a, rfl⟩ := mem_range_toNNReal.2 ha
      obtain ⟨b, rfl⟩ := mem_range_toNNReal.2 hb
      rw [hunit, hunit]
      exact strictMono_toNNReal.monotone
        (r.monotone (strictMono_toNNReal.le_iff_le.1 hab))
    · rwa [hone r a ha, hone r b hb]
  have hsymm : (ext r).symm = ext r.symm := Equiv.Perm.extendDomain_symm _ _
  exact ⟨(ext r).toOrderIso (hmono r) (hsymm ▸ hmono r.symm), hunit r, hone r⟩

/-- An order automorphism of the half-line that fixes `t > 0` restricts to `[0, t]`; rescaled, it
is an order automorphism of the unit interval. -/
theorem exists_restrict_unitInterval (m : ℝ≥0 ≃o ℝ≥0) {t : ℝ≥0} (ht : 0 < t) (hm : m t = t) :
    ∃ r : I ≃o I, ∀ s, t * toNNReal (r s) = m (t * toNNReal s) := by
  -- Conjugate the restriction of `m` to `[0, t]` by the dilation `[0, 1] ≃o [0, t]`.
  let e : I ≃o Iic t := unitIntervalIic.trans
    (((OrderIso.mulLeft₀ t ht).Iic 1).trans (orderIsoOfEq _ _ (by simp)))
  have he (s : I) : (e s : ℝ≥0) = t * toNNReal s := by
    simp [e, OrderIso.Iic, coe_unitIntervalIic]
  let mt : Iic t ≃o Iic t := (m.Iic t).trans (orderIsoOfEq _ _ (by rw [hm]))
  have hmt (u : Iic t) : (mt u : ℝ≥0) = m u := by simp [mt, OrderIso.Iic]
  refine ⟨(e.trans mt).trans e.symm, fun s ↦ ?_⟩
  rw [← he, ← he, ← hmt]
  simp

end OrderIso
