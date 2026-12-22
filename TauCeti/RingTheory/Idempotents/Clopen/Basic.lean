/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import TauCeti.Order.Disjoint

/-!
# Clopen subsets of `PrimeSpectrum` and idempotents

Mathlib's `PrimeSpectrum.isIdempotentElemEquivClopens` identifies idempotents `e : R` of a
commutative ring with clopen subsets `U` of `Spec R` via `U = D(e)`. This file records
compatibility of that identification with membership in prime ideals, disjoint unions, and complete
orthogonal families of idempotents.

## Main results

* `PrimeSpectrum.mem_asIdeal_isIdempotentElemEquivClopens_symm_iff`: `e_U ∈ p` iff `p ∉ U`.
* `PrimeSpectrum.isIdempotentElemEquivClopens_symm_mul_eq_zero_of_disjoint`: disjoint clopens give
  orthogonal idempotents.
* `PrimeSpectrum.isIdempotentElemEquivClopens_symm_finset_sup`: finite disjoint unions correspond
  to sums of idempotents.
* `PrimeSpectrum.completeOrthogonalIdempotents_isIdempotentElemEquivClopens_symm`: finite clopen
  partitions of `Spec R` give complete orthogonal families of idempotents.
-/

public section

open TopologicalSpace

namespace PrimeSpectrum

section CommRing

variable {R : Type*} [CommRing R]

/-- The idempotent of a clopen `U` lies in a prime ideal `p` if and only if `p ∉ U`. -/
theorem mem_asIdeal_isIdempotentElemEquivClopens_symm_iff
    (U : Clopens (PrimeSpectrum R)) (p : PrimeSpectrum R) :
    (isIdempotentElemEquivClopens.symm U).val ∈ p.asIdeal ↔ p ∉ U := by
  have h : p ∈ basicOpen (isIdempotentElemEquivClopens.symm U).val ↔ p ∈ U := by
    rw [basicOpen_isIdempotentElemEquivClopens_symm, ← SetLike.mem_coe, Clopens.coe_toOpens,
      SetLike.mem_coe]
  exact (not_iff_comm.1 h).symm

/-- Disjoint clopens have orthogonal idempotents. -/
theorem isIdempotentElemEquivClopens_symm_mul_eq_zero_of_disjoint
    {U V : Clopens (PrimeSpectrum R)} (h : Disjoint U V) :
    (isIdempotentElemEquivClopens.symm U).val * (isIdempotentElemEquivClopens.symm V).val = 0 := by
  have hinf := congrArg Subtype.val (isIdempotentElemEquivClopens_symm_inf (R := R) U V)
  rw [h.eq_bot, isIdempotentElemEquivClopens_symm_bot] at hinf
  exact hinf.symm

/-- The idempotent of a disjoint union of two clopens is the sum of their idempotents. -/
theorem isIdempotentElemEquivClopens_symm_sup_of_disjoint
    {U V : Clopens (PrimeSpectrum R)} (h : Disjoint U V) :
    (isIdempotentElemEquivClopens.symm (U ⊔ V)).val =
      (isIdempotentElemEquivClopens.symm U).val + (isIdempotentElemEquivClopens.symm V).val := by
  rw [congrArg Subtype.val (isIdempotentElemEquivClopens_symm_sup (R := R) U V)]
  dsimp only
  rw [isIdempotentElemEquivClopens_symm_mul_eq_zero_of_disjoint h, sub_zero]

/-- The idempotent of a finite pairwise-disjoint union of clopens is the sum of their
idempotents. -/
theorem isIdempotentElemEquivClopens_symm_finset_sup {ι : Type*} (s : Finset ι)
    (U : ι → Clopens (PrimeSpectrum R)) (hdisj : (s : Set ι).PairwiseDisjoint U) :
    (isIdempotentElemEquivClopens.symm (s.sup U)).val =
      ∑ i ∈ s, (isIdempotentElemEquivClopens.symm (U i)).val :=
  hdisj.map_finset_sup (fun V ↦ (isIdempotentElemEquivClopens.symm V).val)
    (congrArg Subtype.val isIdempotentElemEquivClopens_symm_bot)
    fun _ _ h ↦ isIdempotentElemEquivClopens_symm_sup_of_disjoint h

/-- A finite clopen partition of `Spec R` gives a complete orthogonal family of idempotents. -/
theorem completeOrthogonalIdempotents_isIdempotentElemEquivClopens_symm {ι : Type*} [Fintype ι]
    (U : ι → Clopens (PrimeSpectrum R)) (hdisj : Pairwise (Function.onFun Disjoint U))
    (hcover : Finset.univ.sup U = ⊤) :
    CompleteOrthogonalIdempotents fun i ↦ (isIdempotentElemEquivClopens.symm (U i)).val where
  idem i := (isIdempotentElemEquivClopens.symm (U i)).property
  ortho _ _ hij := isIdempotentElemEquivClopens_symm_mul_eq_zero_of_disjoint (hdisj hij)
  complete := by
    rw [← isIdempotentElemEquivClopens_symm_finset_sup Finset.univ U (fun _ _ _ _ h ↦ hdisj h),
      hcover, isIdempotentElemEquivClopens_symm_top]

end CommRing

end PrimeSpectrum
