/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.ProjIcc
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

/-- An order automorphism of the unit interval extends to the half-line by the identity
after `1`. -/
theorem exists_extend_unitInterval (r : I ≃o I) :
    ∃ φ : ℝ≥0 ≃o ℝ≥0, (∀ s : I, φ (toNNReal s) = toNNReal (r s)) ∧ ∀ t, 1 ≤ t → φ t = t := by
  let ext (r : I ≃o I) (t : ℝ≥0) : ℝ≥0 :=
    toNNReal (r (projIcc (0 : ℝ) 1 zero_le_one t)) + (t - 1)
  have hunit (r : I ≃o I) (s : I) : ext r (toNNReal s) = toNNReal (r s) := by
    simp [ext, tsub_eq_zero_of_le (toNNReal_le_one s)]
  have hone (r : I ≃o I) (t : ℝ≥0) (ht : 1 ≤ t) : ext r t = t := by
    have h1 : r 1 = 1 := r.map_top
    have hp : projIcc (0 : ℝ) 1 zero_le_one t = 1 := projIcc_of_right_le _ (by exact_mod_cast ht)
    simp [ext, hp, h1, add_tsub_cancel_of_le ht]
  have hmono (r : I ≃o I) : Monotone (ext r) := fun a b hab ↦ add_le_add
    (strictMono_toNNReal.monotone (r.monotone (monotone_projIcc _ (by exact_mod_cast hab))))
    (tsub_le_tsub_right hab 1)
  have hinv (r q : I ≃o I) (h : ∀ s, q (r s) = s) (t : ℝ≥0) : ext q (ext r t) = t := by
    rcases le_total t 1 with ht | ht
    · obtain ⟨s, rfl⟩ := mem_range_toNNReal.2 ht
      rw [hunit, hunit, h]
    · rw [hone r t ht, hone q t ht]
  exact ⟨Equiv.toOrderIso ⟨ext r, ext r.symm, hinv _ _ r.symm_apply_apply,
    hinv _ _ r.apply_symm_apply⟩ (hmono r) (hmono r.symm), hunit r, hone r⟩

/-- An order automorphism of the half-line that fixes `t > 0` restricts to `[0, t]`; rescaled, it
is an order automorphism of the unit interval. -/
theorem exists_restrict_unitInterval (m : ℝ≥0 ≃o ℝ≥0) {t : ℝ≥0} (ht : 0 < t) (hm : m t = t) :
    ∃ r : I ≃o I, ∀ s, t * toNNReal (r s) = m (t * toNNReal s) := by
  have hmem (m : ℝ≥0 ≃o ℝ≥0) (hm : m t = t) (s : I) : m (t * toNNReal s) / t ≤ 1 := by
    rw [div_le_one ht, ← hm]
    exact m.monotone (hm.symm ▸ mul_le_of_le_one_right' (toNNReal_le_one s))
  let res (m : ℝ≥0 ≃o ℝ≥0) (hm : m t = t) (s : I) : I :=
    ⟨(m (t * toNNReal s) / t : ℝ≥0), NNReal.coe_nonneg _, by exact_mod_cast hmem m hm s⟩
  have hres (m : ℝ≥0 ≃o ℝ≥0) (hm : m t = t) (s : I) :
      t * toNNReal (res m hm s) = m (t * toNNReal s) := mul_div_cancel₀ _ ht.ne'
  have hmono (m : ℝ≥0 ≃o ℝ≥0) (hm : m t = t) : Monotone (res m hm) := fun a b hab ↦ by
    have : m (t * toNNReal a) / t ≤ m (t * toNNReal b) / t := by
      gcongr
      exact strictMono_toNNReal.monotone hab
    exact_mod_cast this
  have hinv (m q : ℝ≥0 ≃o ℝ≥0) (hm : m t = t) (hq : q t = t) (h : ∀ u, q (m u) = u) (s : I) :
      res q hq (res m hm s) = s := by
    refine strictMono_toNNReal.injective (mul_left_cancel₀ ht.ne' ?_)
    rw [hres q hq, hres m hm, h]
  have hm' : m.symm t = t := by rw [← hm, m.symm_apply_apply, hm]
  exact ⟨Equiv.toOrderIso ⟨res m hm, res m.symm hm', hinv _ _ hm hm' m.symm_apply_apply,
    hinv _ _ hm' hm m.apply_symm_apply⟩ (hmono m hm) (hmono m.symm hm'), hres m hm⟩

end OrderIso
