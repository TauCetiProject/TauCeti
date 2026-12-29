/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
import Mathlib.Order.Monotone.Union
import TauCeti.Order.Hom.Set
import TauCeti.Topology.Instances.NNReal.OrderIso
import TauCeti.Topology.Order.NeighborhoodBasis
import TauCeti.Topology.UnitInterval.NNReal

/-!
# Order automorphisms of the unit interval and of the half-line

An order automorphism of the unit interval extends to one of `ℝ≥0` by the identity after `1`
(`OrderIso.exists_extend_unitInterval`). Conversely an order automorphism of `ℝ≥0` fixing a time
`t` restricts to `[0, t]` and, after rescaling, gives an order automorphism of the unit
interval (`OrderIso.exists_restrict_unitInterval`). These are the time changes that compare
càdlàg paths on `[0,1]` with càdlàg paths on `[0,∞)`.

For `a < u, v < b` in the unit interval, some order automorphism sends `u` to `v` and fixes every
time outside `(a, b)` (`unitInterval.exists_orderIso_apply_eq_of_lt`), as on the half-line
(`NNReal.exists_orderIso_apply_eq_of_lt`). So an interior time can be moved to another one by an
order automorphism that moves every time by less than any given `c > dist u v`
(`unitInterval.exists_orderIso_apply_eq_dist_lt`). In particular the identity is not the only order
automorphism of the unit interval (`unitInterval.nontrivial_orderIso`).
-/

public section

open Set unitInterval
open scoped NNReal

namespace OrderIso

/-- An order automorphism of the unit interval extends to the half-line by the identity
after `1`. -/
theorem exists_extend_unitInterval (r : I ≃o I) :
    ∃ φ : ℝ≥0 ≃o ℝ≥0, (∀ s : I, φ (toNNReal s) = toNNReal (r s)) ∧ ∀ t, 1 ≤ t → φ t = t := by
  let ext (r : I ≃o I) : Equiv.Perm ℝ≥0 := Equiv.Perm.extendDomain r.toEquiv orderIsoIic.toEquiv
  have hunit (r : I ≃o I) (s : I) : ext r (toNNReal s) = toNNReal (r s) := by
    simpa using Equiv.Perm.extendDomain_apply_image r.toEquiv orderIsoIic.toEquiv s
  have hone (r : I ≃o I) (t : ℝ≥0) (ht : 1 ≤ t) : ext r t = t := by
    rcases ht.eq_or_lt with rfl | ht
    · have h1 : r 1 = 1 := r.map_top
      simpa [h1] using hunit r 1
    · exact Equiv.Perm.extendDomain_apply_not_subtype _ _ (not_le.2 ht)
  have hmono (r : I ≃o I) : Monotone (ext r) := by
    refine MonotoneOn.Iic_union_Ici (a := 1) (fun a ha b hb hab ↦ ?_) fun a ha b hb hab ↦ ?_
    · obtain ⟨a, rfl⟩ := mem_range_toNNReal.2 ha
      obtain ⟨b, rfl⟩ := mem_range_toNNReal.2 hb
      simpa only [hunit, toNNReal_le_toNNReal, r.le_iff_le] using hab
    · rwa [hone r a ha, hone r b hb]
  have hsymm : (ext r).symm = ext r.symm := Equiv.Perm.extendDomain_symm _ _
  exact ⟨(ext r).toOrderIso (hmono r) (hsymm ▸ hmono r.symm), hunit r, hone r⟩

/-- An order automorphism of the half-line that fixes `t` restricts to `[0, t]`; rescaled, it is an
order automorphism of the unit interval. For `t = 0` any automorphism will do. -/
theorem exists_restrict_unitInterval (m : ℝ≥0 ≃o ℝ≥0) {t : ℝ≥0} (hm : m t = t) :
    ∃ r : I ≃o I, ∀ s, t * toNNReal (r s) = m (t * toNNReal s) := by
  rcases eq_zero_or_pos t with rfl | ht
  · exact ⟨OrderIso.refl I, by simp [hm]⟩
  -- Conjugate the restriction of `m` to `[0, t]` by the dilation `[0, 1] ≃o [0, t]`.
  let e : I ≃o Iic t := orderIsoIic.trans
    (((OrderIso.mulLeft₀ t ht).Iic 1).trans (orderIsoOfEq _ _ (by simp)))
  have he (s : I) : (e s : ℝ≥0) = t * toNNReal s := by
    simp [e]
  let mt : Iic t ≃o Iic t := (m.Iic t).trans (orderIsoOfEq _ _ (by rw [hm]))
  have hmt (u : Iic t) : (mt u : ℝ≥0) = m u := by simp [mt]
  refine ⟨(e.trans mt).trans e.symm, fun s ↦ ?_⟩
  rw [← he, ← he, ← hmt]
  simp

end OrderIso

/-- **Moving one time in the unit interval.** For `a < u, v < b` there is an order automorphism of
the unit interval sending `u` to `v` and fixing every time outside `(a, b)`. -/
theorem unitInterval.exists_orderIso_apply_eq_of_lt {a b u v : I} (hau : a < u) (hav : a < v)
    (hub : u < b) (hvb : v < b) :
    ∃ r : I ≃o I, r u = v ∧ ∀ t, t ≤ a ∨ b ≤ t → r t = t := by
  obtain ⟨φ, hφ, hfix⟩ := NNReal.exists_orderIso_apply_eq_of_lt
    (toNNReal_lt_toNNReal.2 hau) (toNNReal_lt_toNNReal.2 hav)
    (toNNReal_lt_toNNReal.2 hub) (toNNReal_lt_toNNReal.2 hvb)
  obtain ⟨r, hr⟩ := φ.exists_restrict_unitInterval (hfix 1 (.inr (toNNReal_le_one b)))
  simp only [one_mul] at hr
  refine ⟨r, toNNReal_inj.1 ((hr u).trans hφ), fun t ht ↦ toNNReal_inj.1 ?_⟩
  exact (hr t).trans (hfix _ (ht.imp toNNReal_le_toNNReal.2 toNNReal_le_toNNReal.2))

/-- For `u` and `v` in `(0, 1)` and `c > dist u v`, some order automorphism of the unit interval
sends `u` to `v` and moves every time by less than `c`. -/
theorem unitInterval.exists_orderIso_apply_eq_dist_lt {u v : I} (hu : u ∈ Ioo 0 1)
    (hv : v ∈ Ioo 0 1) {c : ℝ} (hc : dist u v < c) :
    ∃ r : I ≃o I, r u = v ∧ ∀ t, dist (r t) t < c := by
  wlog huv : u ≤ v generalizing u v
  · obtain ⟨r, hr, hrc⟩ := this hv hu (by rwa [dist_comm]) (le_of_not_ge huv)
    refine ⟨r.symm, by rw [← hr, r.symm_apply_apply], fun t ↦ ?_⟩
    simpa [dist_comm] using hrc (r.symm t)
  -- Fix every time outside an interval `(a, b)` around `[u, v]`, with `dist a b < c`.
  obtain ⟨a, ⟨-, hau⟩, hac⟩ := Filter.Eventually.exists_mem_Ioo_left (mem_nhdsWithin_of_mem_nhds
    ((continuous_id.dist continuous_const).tendsto u |>.eventually_lt_const hc)) hu.1
  obtain ⟨b, ⟨hvb, -⟩, hbc⟩ := Filter.Eventually.exists_mem_Ioo_right (mem_nhdsWithin_of_mem_nhds
    ((continuous_const.dist continuous_id).tendsto v |>.eventually_lt_const hac)) hv.2
  obtain ⟨r, hr, hfix⟩ :=
    exists_orderIso_apply_eq_of_lt hau (hau.trans_le huv) (huv.trans_lt hvb) hvb
  refine ⟨r, hr, fun t ↦ ?_⟩
  by_cases ht : t ≤ a ∨ b ≤ t
  · rw [hfix t ht, dist_self]
    exact dist_nonneg.trans_lt hc
  push Not at ht
  -- Both `t` and `r t` lie in `[a, b]`, whose end points are fixed.
  have hra : a ≤ r t := (hfix a (.inl le_rfl)).ge.trans (r.monotone ht.1.le)
  have hrb : r t ≤ b := (r.monotone ht.2.le).trans_eq (hfix b (.inr le_rfl))
  exact (Real.dist_le_of_mem_uIcc (Icc_subset_uIcc ⟨hra, hrb⟩)
    (Icc_subset_uIcc ⟨ht.1.le, ht.2.le⟩)).trans_lt hbc

/-- The unit interval has more than one order automorphism. -/
instance unitInterval.nontrivial_orderIso : Nontrivial (I ≃o I) := by
  obtain ⟨u, hu0, hu1⟩ := exists_between (zero_lt_one' I)
  obtain ⟨v, huv, hv1⟩ := exists_between hu1
  obtain ⟨r, hr, -⟩ := exists_orderIso_apply_eq_of_lt hu0 (hu0.trans huv) hu1 hv1
  exact ⟨r, .refl I, fun h ↦ huv.ne (by rw [← hr, h, OrderIso.refl_apply])⟩
