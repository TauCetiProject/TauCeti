/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.KrullDimension.Basic

import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Krull dimension of algebraic extensions of Noetherian domains

A domain algebraic over a Noetherian subring has dimension at most that of the subring.
Dimension can drop, for example on passing to the fraction field of a discrete valuation
ring. The bound applies to valuation rings algebraic over a finitely generated subring,
even when the valuation ring itself is far from Noetherian.

We use the finite chain argument of `TauCeti.ringKrullDim_le_toENat_trdeg` to reduce to
finitely many generators. Adjoining one algebraic element cannot increase dimension, since the
nonzero polynomial relation lowers the dimension of the polynomial ring by at least one.
-/

public section

open Algebra Polynomial

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

namespace TauCeti

/-- A common dimension bound on all finitely generated subalgebras bounds the dimension of
the ambient algebra. -/
theorem ringKrullDim_le_of_forall_fg (R : Type*) {A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A]
    {d : WithBot ℕ∞} (h : ∀ B : Subalgebra R A, B.FG → ringKrullDim B ≤ d) :
    ringKrullDim A ≤ d := by
  refine iSup_le fun l ↦ ?_
  -- Contract to a subalgebra containing a witness to each strict inclusion.
  choose x hx hx' using fun i ↦ exists_mem_notMem_of_lt
    ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr (l.step i))
  let B := adjoin R (Set.range x)
  let c : LTSeries (PrimeSpectrum B) :=
    { length := l.length
      toFun i := ⟨(l i).asIdeal.comap B.val, inferInstance⟩
      step i := by
        refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp
          (lt_iff_le_and_exists_mem_notMem.mpr ⟨Ideal.comap_mono (l.step i).le, ?_⟩)
        exact ⟨⟨x i, subset_adjoin (Set.mem_range_self i)⟩, hx i, hx' i⟩ }
  exact (Order.LTSeries.length_le_krullDim c).trans
    (h B (Subalgebra.fg_def.mpr ⟨_, Set.finite_range x, rfl⟩))

/-- Adjoining a set to a Noetherian ring increases dimension by at most the number
of generators. -/
theorem ringKrullDim_adjoin_le (R : Type*) [CommRing R] [IsNoetherianRing R] [Algebra R A]
    (s : Set A) : ringKrullDim (adjoin R s) ≤ ringKrullDim R + s.encard := by
  rw [adjoin_eq_range, ← ENat.card_coe_set_eq, ← MvPolynomial.ringKrullDim_of_isNoetherianRing]
  exact ringKrullDim_le_of_surjective _ (AlgHom.rangeRestrict_surjective _)

end TauCeti

/-- A single algebraic generator over a Noetherian domain cannot increase dimension. -/
theorem IsAlgebraic.ringKrullDim_adjoin_le [IsDomain R] [IsNoetherianRing R] {x : A}
    (hx : IsAlgebraic R x) : ringKrullDim (adjoin R {x}) ≤ ringKrullDim R := by
  obtain ⟨p, hp, hpx⟩ := hx
  rw [(Subalgebra.equivOfEq _ _ (adjoin_singleton_eq_range_aeval R x)).toRingEquiv.ringKrullDim,
    ← ENat.WithBot.add_le_add_one_right_iff,
    ← Polynomial.ringKrullDim_of_isNoetherianRing (R := R)]
  exact ringKrullDim_succ_le_of_surjective (aeval (R := R) x).rangeRestrict.toRingHom
    (AlgHom.rangeRestrict_surjective _) (mem_nonZeroDivisors_of_ne_zero hp) (Subtype.ext hpx)

namespace TauCeti

/-- A domain algebraic over a Noetherian subring has Krull dimension at most that of the
subring. Neither finite generation nor integrality of the extension is required. -/
theorem ringKrullDim_le_of_isAlgebraic (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [IsNoetherianRing R] [IsDomain A] [FaithfulSMul R A] [Algebra.IsAlgebraic R A] :
    ringKrullDim A ≤ ringKrullDim R := by
  refine ringKrullDim_le_of_forall_fg R fun B hB ↦ ?_
  obtain ⟨s, rfl⟩ := hB
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, adjoin_empty]
    exact (Algebra.botEquivOfInjective (FaithfulSMul.algebraMap_injective R A)).toRingEquiv
      |>.ringKrullDim.le
  | @insert x t _ ih =>
    let C := adjoin R (t : Set A)
    have : IsNoetherianRing C := isNoetherianRing_of_fg (Subalgebra.fg_adjoin_finset t)
    have : FaithfulSMul R C := FaithfulSMul.tower_bot R C A
    have hx : IsAlgebraic C x := (Algebra.IsAlgebraic.isAlgebraic (R := R) x).extendScalars
      (FaithfulSMul.algebraMap_injective R C)
    rw [Finset.coe_insert, Set.insert_eq, Set.union_comm, adjoin_union_eq_adjoin_adjoin]
    exact hx.ringKrullDim_adjoin_le.trans ih

end TauCeti
