/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.KrullDimension.FiniteType
public import Mathlib.SetTheory.Cardinal.ENat
import TauCeti.RingTheory.Spectrum.Prime.Chain

/-!
# An upper bound for Krull dimension by transcendence degree

The Krull dimension of any commutative algebra over a field is bounded by its transcendence
degree. This applies to affine charts without finite-type assumptions. Contract a prime chain
to a finitely generated subalgebra and apply
`TauCeti.exists_algebraicIndependent_of_le_ringKrullDim` there.
-/

public section

open Algebra Cardinal Order

namespace TauCeti

/-- The Krull dimension of every commutative algebra over a field is at most its transcendence
degree. Infinite transcendence degree is represented by infinity in the extended naturals. -/
theorem ringKrullDim_le_toENat_trdeg (k A : Type*) [Field k] [CommRing A] [Algebra k A] :
    ringKrullDim A ≤ ((Algebra.trdeg k A).toENat : WithBot ℕ∞) := by
  rw [ringKrullDim, Order.krullDim]
  refine iSup_le fun p ↦ ?_
  obtain ⟨B, hB, hq⟩ := PrimeSpectrum.exists_finiteType_subalgebra_strictMono_comap k p
  let q : LTSeries (PrimeSpectrum B) :=
    ⟨p.length, fun i ↦ PrimeSpectrum.comap B.val.toRingHom (p i),
      fun i ↦ hq i.castSucc_lt_succ⟩
  have hdim : (p.length : WithBot ℕ∞) ≤ ringKrullDim B := q.length_le_krullDim
  obtain ⟨y, -, hy⟩ := TauCeti.exists_algebraicIndependent_of_le_ringKrullDim k
    (Algebra.adjoin_univ k B) hdim
  have hi := (hy.map' (f := B.val) Subtype.val_injective).lift_cardinalMk_le_trdeg
  apply WithBot.coe_le_coe.mpr
  apply Cardinal.natCast_le_toENat.mpr
  simpa using hi

end TauCeti
