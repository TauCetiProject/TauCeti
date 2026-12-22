/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.MvPowerSeries.Ideal.LocalOrder

/-!
# Ideal order and completion

Maximal-adic completion preserves the local order of every ideal when the completion is local.
No regularity, separation or Noetherian hypothesis is required. In particular,
this comparison also retains ideals of infinite order in nonseparated local rings.

Given an identification of the completion with a power-series ring over a field, the order of
an ideal is the infimum of the orders of the expansions of its elements, or of any generating
family. The coefficient field is the field of the chosen identification, not necessarily a
ground field over which the original local ring is an algebra. These results compare algebraic
order with formal-coordinate order without constructing or choosing formal coordinates.

The order convention is that of Bierstone–Milman, *Canonical desingularization in
characteristic zero by blowing up the maximum strata of a local invariant* (1997),
Remark 1.8 and Corollary 3.20.
-/

public section

namespace Ideal

open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Maximal-adic completion preserves ideal order when the completion is local,
even when the original local ring is not separated. -/
theorem localOrder_map_adicCompletion [IsLocalRing (AdicCompletion (maximalIdeal R) R)]
    (I : Ideal R) :
    (I.map (algebraMap R (AdicCompletion (maximalIdeal R) R))).localOrder = I.localOrder := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [natCast_le_localOrder_iff, natCast_le_localOrder_iff]
  rcases n with _ | n
  · simp only [pow_zero, Ideal.one_eq_top, le_top]
  let q := Ideal.Quotient.mk (maximalIdeal R ^ (n + 1))
  let p := (AdicCompletion.evalₐ (maximalIdeal R) (n + 1)).toRingHom
  let a := algebraMap R (AdicCompletion (maximalIdeal R) R)
  have hcomp : p.comp a = q := RingHom.ext (AdicCompletion.evalₐ_of (maximalIdeal R) (n + 1))
  have : Nontrivial (R ⧸ maximalIdeal R ^ (n + 1)) :=
    Ideal.Quotient.nontrivial_iff.mpr
      ((Ideal.pow_le_self (Nat.succ_ne_zero n)).trans_lt (maximalIdeal.isMaximal R).lt_top).ne
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hp : Function.Surjective p := AdicCompletion.surjective_evalₐ _ _
  have := IsLocalRing.of_surjective' q hq
  have := hq.isLocalHom q
  have := hp.isLocalHom p
  let m := maximalIdeal (AdicCompletion (maximalIdeal R) R)
  have ha : m.comap a = maximalIdeal R := by
    have hmp : (maximalIdeal (R ⧸ maximalIdeal R ^ (n + 1))).comap p = m := maximalIdeal_comap p
    rw [← hmp, Ideal.comap_comap, hcomp, maximalIdeal_comap q]
  constructor
  · intro h
    have hpow : (m ^ (n + 1)).map p =
        (maximalIdeal R ^ (n + 1)).map q := by
      have hm : m.map p = (maximalIdeal R).map q :=
        (map_maximalIdeal_of_surjective p hp).trans (map_maximalIdeal_of_surjective q hq).symm
      rw [Ideal.map_pow, Ideal.map_pow, hm]
    have hzero : (maximalIdeal R ^ (n + 1)).map q = ⊥ :=
      (Ideal.map_eq_bot_iff_le_ker q).mpr Ideal.mk_ker.ge
    have hmap : I.map q ≤ (m ^ (n + 1)).map p := by
      rw [← hcomp, ← Ideal.map_map]
      exact Ideal.map_mono h
    rw [hpow, hzero, le_bot_iff] at hmap
    have hker : I ≤ RingHom.ker q := (Ideal.map_eq_bot_iff_le_ker q).mp hmap
    simpa only [q, Ideal.mk_ker] using hker
  · intro h
    have hm : (maximalIdeal R).map a ≤ m :=
      Ideal.map_le_iff_le_comap.mpr ha.ge
    exact (Ideal.map_mono h).trans
      ((Ideal.map_pow a _ _).le.trans (Ideal.pow_right_mono hm _))

variable {σ k : Type*} [Finite σ] [Field k]

/-- In a chosen formal chart of the completion, a principal ideal's local order is the
power-series order of its generator's expansion. -/
theorem localOrder_span_singleton_eq_order_of_completion_equiv (f : R)
    (e : AdicCompletion (maximalIdeal R) R ≃+* MvPowerSeries σ k) :
    (span {f}).localOrder =
      (e (algebraMap R (AdicCompletion (maximalIdeal R) R) f)).order := by
  let := e.symm.isLocalRing
  rw [← localOrder_map_adicCompletion (span {f}),
    ← localOrder_map_equiv _ e]
  simp [Ideal.map_span]

/-- In a chosen formal chart of the completion, the local order of a generated ideal is the
infimum of its generators' expansion orders. This includes an empty family, with infimum `∞`.
No finiteness hypothesis on the generating family is needed. -/
theorem localOrder_span_range_eq_iInf_order_of_completion_equiv {ι : Type*} (f : ι → R)
    (e : AdicCompletion (maximalIdeal R) R ≃+* MvPowerSeries σ k) :
    (span (Set.range f)).localOrder =
      ⨅ i, (e (algebraMap R (AdicCompletion (maximalIdeal R) R) (f i))).order := by
  rw [localOrder_span_range]
  simp_rw [localOrder_span_singleton_eq_order_of_completion_equiv _ e]

/-- In a chosen formal chart of the completion, an ideal's order is the infimum of the
power-series orders of the expansions of its elements, not their sum. -/
theorem localOrder_eq_iInf_order_of_completion_equiv (I : Ideal R)
    (e : AdicCompletion (maximalIdeal R) R ≃+* MvPowerSeries σ k) :
    I.localOrder = ⨅ f : I,
      (e (algebraMap R (AdicCompletion (maximalIdeal R) R) (f : R))).order := by
  simpa only [I.span_eq, localOrder_span_singleton_eq_order_of_completion_equiv _ e,
    iInf_subtype, SetLike.mem_coe] using localOrder_span (I : Set R)

end Ideal
