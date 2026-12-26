/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyFinsupp

/-!
# Indicators of functions with locally finite support

If `D : X → Y` has locally finite support and `s` is any subset of `X`, then the indicator
`s.indicator D`, which agrees with `D` on `s` and vanishes off `s`, has smaller support and so
again has locally finite support. This is `Function.locallyFinsupp.indicator`.

Unlike Mathlib's `Function.locallyFinsuppWithin.restrict`, which lands in the functions with
locally finite support *within* `s`, the indicator stays in `Function.locallyFinsupp X Y`. For
algebraic cycles it keeps the components of a cycle lying in a given set, as an algebraic cycle on
the whole scheme, for instance the part of a principal cycle lying off an open subscheme.

The points of the support specializing to a given point all lie in each of its neighbourhoods, so
there are finitely many of them (`Function.locallyFinsupp.finite_support_inter_setOf_specializes`),
and the indicator on the set of these points is finitely supported
(`Function.locallyFinsupp.finite_support_indicator_setOf_specializes`).
-/

public section

open Set Filter Topology

namespace Function.locallyFinsupp

variable {X Y : Type*} [TopologicalSpace X]

section Zero

variable [Zero Y]

/-- The function with locally finite support that agrees with `D` on `s` and vanishes off `s`. -/
noncomputable def indicator (D : locallyFinsupp X Y) (s : Set X) : locallyFinsupp X Y where
  toFun := s.indicator D
  supportWithinDomain' := subset_univ _
  supportLocallyFiniteWithinDomain' z hz := by
    obtain ⟨t, ht, hfin⟩ := D.supportLocallyFiniteWithinDomain' z hz
    exact ⟨t, ht, hfin.subset <|
      inter_subset_inter_right _ (Set.support_indicator.trans_subset inter_subset_right)⟩

/-- The indicator is evaluated pointwise as `Set.indicator`. -/
@[simp]
lemma indicator_apply (D : locallyFinsupp X Y) (s : Set X) (x : X) :
    D.indicator s x = s.indicator D x :=
  (rfl)

/-- The support of the indicator is the part of the support of `D` lying in `s`. -/
@[simp]
lemma support_indicator (D : locallyFinsupp X Y) (s : Set X) :
    (D.indicator s).support = s ∩ D.support :=
  Set.support_indicator

/-- The indicator of the zero function is zero. -/
@[simp]
lemma indicator_zero (s : Set X) : (0 : locallyFinsupp X Y).indicator s = 0 := by
  ext x
  -- The zero function with locally finite support is the zero function by definition.
  exact Set.indicator_apply_eq_zero.mpr fun _ ↦ rfl

/-- The indicator on a set containing the support of `D` is `D`. -/
lemma indicator_eq_self_of_support_subset {D : locallyFinsupp X Y} {s : Set X}
    (h : D.support ⊆ s) : D.indicator s = D :=
  Function.locallyFinsuppWithin.ext fun x ↦ by
    rw [indicator_apply, Set.indicator_eq_self.mpr h]

/-- Only finitely many points of the support of `D` specialize to a given point. -/
lemma finite_support_inter_setOf_specializes (D : locallyFinsupp X Y) (x : X) :
    (D.support ∩ {v | v ⤳ x}).Finite := by
  obtain ⟨t, ht, hfin⟩ := D.supportLocallyFiniteWithinDomain' x (mem_univ x)
  exact hfin.subset fun v hv ↦ ⟨mem_of_mem_nhds (hv.2 ht), hv.1⟩

/-- The indicator of `D` on the set of points specializing to a given point is finitely
supported. -/
lemma finite_support_indicator_setOf_specializes (D : locallyFinsupp X Y) (x : X) :
    (D.indicator {v | v ⤳ x}).support.Finite := by
  rw [support_indicator, inter_comm]
  exact D.finite_support_inter_setOf_specializes x

end Zero

end Function.locallyFinsupp
