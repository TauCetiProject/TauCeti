/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.RingTheory.KrullDimension.Basic

import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Krull dimension of algebraic extensions of Noetherian domains

A domain algebraic over a Noetherian subring has dimension at most that of the subring.
Dimension can drop, for example on passing to the fraction field of a discrete valuation
ring. The bound applies to valuation rings algebraic over a finitely generated subring,
even when the valuation ring itself is far from Noetherian.

We use `TauCeti.ringKrullDim_le_of_forall_fg` to reduce to
finitely many generators. Adjoining one algebraic element cannot increase dimension, since the
nonzero polynomial relation lowers the dimension of the polynomial ring by at least one.

In the other direction, extending the constants of an algebraic algebra keeps it
zero-dimensional: for a base change `B = A ⊗[K] K'` along a field extension `K'/K` and an ideal
`p` of `A` with `A ⧸ p` algebraic over `K`, the quotient `B ⧸ p B = K' ⊗[K] (A ⧸ p)` is integral
over the field `K'`, so it has Krull dimension zero
(`Ideal.krullDimLE_zero_quotient_map_of_isPushout`).
-/

public section

open Algebra Polynomial

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

namespace TauCeti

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
    -- Restricting scalars from C to R leaves the underlying ring of adjoin C {x}
    -- definitionally unchanged, so its Krull dimension is the one bounded by hx.
    exact hx.ringKrullDim_adjoin_le.trans ih

end TauCeti

namespace Ideal

variable {K B : Type*} (K' : Type*) [Field K] [Field K'] [CommRing B] [Algebra K K'] [Algebra K A]
  [Algebra A B] [Algebra K' B] [Algebra K B] [IsScalarTower K A B] [IsScalarTower K K' B]
  [Algebra.IsPushout K A K' B]

open scoped TensorProduct in
include K' in
/-- In a base change `B = A ⊗[K] K'` along a field extension, the quotient `B ⧸ p B` by the
extension of an ideal `p` with `A ⧸ p` algebraic over `K` has Krull dimension zero: it is
`K' ⊗[K] (A ⧸ p)`, which is integral over the field `K'`. -/
theorem krullDimLE_zero_quotient_map_of_isPushout (p : Ideal A) [Algebra.IsAlgebraic K (A ⧸ p)] :
    Ring.KrullDimLE 0 (B ⧸ p.map (algebraMap A B)) := by
  have hT : Ring.KrullDimLE 0 (K' ⊗[K] (A ⧸ p)) := by
    refine .mk₀ fun I hI ↦ ?_
    refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap
      (algebraMap K' (K' ⊗[K] (A ⧸ p))) Algebra.IsIntegral.isIntegral I ?_
    exact Ideal.isMaximal_of_isPrime _
  let e : K' ⊗[K] (A ⧸ p) ≃+* B ⧸ p.map (algebraMap A B) :=
    (quotientMapEquivOfIsPushout K' p).toRingEquiv
  rw [Ring.krullDimLE_iff, ← ringKrullDim_eq_of_ringEquiv e, ← Ring.krullDimLE_iff]
  exact hT

end Ideal
