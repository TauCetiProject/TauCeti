/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
import TauCeti.SetTheory.Ordinal.ToType

/-!
# Inaccessible cardinals below a strong limit

Let `κ` be an uncountable strong limit cardinal. A regular cardinal below `κ` is inaccessible as
soon as it is uncountable and closed under `x ↦ 2 ^ x`. Both conditions say that it is closed
under one function on `κ`. The points closed under a function belong to every normal ultrafilter
on `κ` and, for regular `κ`, form a closed unbounded set, so this passes from the regular to the
inaccessible cardinals below `κ` in both settings.
-/

public section

open Cardinal

universe u

/-- For an uncountable strong limit cardinal `κ`, some function on `κ` has the property that every
regular cardinal below `κ` closed under it is inaccessible. -/
theorem Cardinal.IsStrongLimit.exists_forall_isInaccessible {κ : Cardinal.{u}}
    (hκ : κ.IsStrongLimit) (h₀ : ℵ₀ < κ) :
    ∃ h : κ.ord.ToType → κ.ord.ToType, ∀ a, (∀ b < a, h b < a) →
      ∀ c : Cardinal.{u}, c.IsRegular → (a.toOrd : Ordinal) = c.ord → c.IsInaccessible := by
  have hlt (b : κ.ord.ToType) : (max ℵ₀ (2 ^ (b.toOrd : Ordinal).card)).ord < κ.ord :=
    ord_lt_ord.mpr (max_lt h₀ (hκ.isStrongPrelimit (lt_ord.mp b.toOrd.property)))
  refine ⟨fun b ↦ Ordinal.ToType.mk ⟨_, hlt b⟩, fun a ha c hc hac ↦ ?_⟩
  have key (x : Cardinal.{u}) (hx : x < c) : ℵ₀ < c ∧ 2 ^ x < c := by
    have hxa : x.ord < (a.toOrd : Ordinal) := hac ▸ ord_lt_ord.mpr hx
    have := ha (Ordinal.ToType.mk ⟨x.ord, hxa.trans a.toOrd.property⟩)
      (by rwa [← Ordinal.ToType.mk.symm.lt_iff_lt, ← Subtype.coe_lt_coe,
        OrderIso.symm_apply_apply])
    rw [← Ordinal.ToType.mk.symm.lt_iff_lt, ← Subtype.coe_lt_coe] at this
    simpa [hac] using this
  exact isInaccessible_def.mpr ⟨(key 0 hc.pos).1, hc, hc.ne_zero, fun x hx ↦ (key x hx).2⟩
