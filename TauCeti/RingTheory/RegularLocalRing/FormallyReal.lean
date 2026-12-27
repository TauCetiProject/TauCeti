/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square
import TauCeti.Algebra.Ring.Semireal
import TauCeti.RingTheory.Ideal.RealRadical
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Regular local rings with formally real residue field

A regular local ring with formally real residue field is formally real. In positive dimension,
quotienting by a regular parameter preserves the residue field and drops the dimension by one.
A sum of squares that vanishes in the ring then has all its terms in every power of the
parameter ideal, whose intersection is zero.
-/

public section

open Ideal IsLocalRing

universe u

namespace IsRegularLocalRing

/-- A regular local ring with formally real residue field is formally real. -/
theorem isFormallyReal_of_residueField (R : Type u) [CommRing R] [IsRegularLocalRing R]
    [IsSemireal (ResidueField R)] : IsFormallyReal R := by
  suffices ∀ n (A : Type u) [CommRing A] [IsRegularLocalRing A]
      [IsSemireal (ResidueField A)], (maximalIdeal A).spanFinrank = n → IsFormallyReal A
    from this _ R rfl
  intro n
  induction n with
  | zero =>
    intro A _ _ _ h
    have hm := (Submodule.spanFinrank_eq_zero_iff_eq_bot
      (maximalIdeal A).fg_of_isNoetherianRing).mp h
    let : Field A := (isField_iff_maximalIdeal_eq.mpr hm).toField
    exact isFormallyReal_iff_isSemireal.mpr (.of_ringHom (residue A))
  | succ n ih =>
    intro A _ _ _ h
    have hdim : ringKrullDim A ≠ 0 := by
      rw [← spanFinrank_maximalIdeal, h]
      exact_mod_cast n.succ_ne_zero
    obtain ⟨x, hxm, hxsq⟩ :=
      exists_mem_notMem_of_lt (maximalIdeal_sq_lt_of_ringKrullDim_ne_zero hdim)
    have hx : x ≠ 0 := fun hzero ↦ hxsq (hzero ▸ zero_mem _)
    let I : Ideal A := span {x}
    have hI : I ≤ maximalIdeal A := (span_singleton_le_iff_mem _).mpr hxm
    have : IsRegularLocalRing (A ⧸ I) := TauCeti.IsRegularLocalRing.quotient_span_singleton hxm hxsq
    let q : A ⧸ I →+* ResidueField A :=
      Ideal.Quotient.lift I (residue A) fun a ha ↦ (residue_eq_zero_iff a).mpr (hI ha)
    have hq : Function.Surjective q :=
      Function.Surjective.of_comp (g := Ideal.Quotient.mk I) residue_surjective
    have : IsLocalHom q := .of_surjective q hq
    have : IsSemireal (ResidueField (A ⧸ I)) := .of_ringHom (ResidueField.lift q)
    have hdrop :=
      TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one hx
    have hrank : (maximalIdeal (A ⧸ I)).spanFinrank = n := Nat.add_right_cancel (hdrop.trans h)
    have hreal := (isReal_iff_isFormallyReal_quotient I).mpr (ih (A ⧸ I) hrank)
    exact hreal.isFormallyReal_of_span_singleton (mem_nonZeroDivisors_of_ne_zero hx)
      (I.iInf_pow_eq_bot_of_isLocalRing (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hI))

end IsRegularLocalRing
