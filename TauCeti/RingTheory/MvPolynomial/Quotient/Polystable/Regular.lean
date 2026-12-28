/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.MvPolynomial.Quotient.Polystable
import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.RegularLocalRing.Hypersurface
import TauCeti.RingTheory.RegularLocalRing.OfQuotient

/-!
# Regularity of a polystable block

Let `R` be a commutative ring, `σ` a nonempty finite type and `ϖ : R`. If `R` and `R ⧸ (ϖ)` are
regular and `ϖ` is a nonzerodivisor, for instance if `ϖ` is a uniformizer of a discrete valuation
ring, then the polystable block `R[X_i : i ∈ σ] / (∏ i, X_i - ϖ)` is regular
(`TauCeti.PolystableBlock.isRegularRing`).
-/

public section

namespace TauCeti.PolystableBlock

open _root_.MvPolynomial

variable {R σ : Type*} [CommRing R] [Fintype σ] {ϖ : R}

/-- **Regularity of a semistable block.** If `R` and `R ⧸ (ϖ)` are regular and `ϖ` is a
nonzerodivisor, then the block `R[X_i] / (∏ X_i - ϖ)` in at least one variable is regular. -/
theorem isRegularRing [Nonempty σ] [IsRegularRing R] [IsRegularRing (R ⧸ Ideal.span {ϖ})]
    (hϖ : ϖ ∈ nonZeroDivisors R) : IsRegularRing (PolystableBlock R σ ϖ) := by
  classical
  refine isRegularRing_iff.2 fun Q _ ↦ ?_
  by_cases hQ : ∃ i, Ideal.Quotient.mk _ (X i) ∈ Q
  · -- the quotient by a coordinate in `Q` is a polynomial ring over `R ⧸ (ϖ)`
    obtain ⟨i, hi⟩ := hQ
    have : IsRegularRing (PolystableBlock R σ ϖ ⧸
        Ideal.span {(Ideal.Quotient.mk _ (X i) : PolystableBlock R σ ϖ)}) := by
      have e := quotientSpanXImageEquiv (ϖ := ϖ) (Set.singleton_nonempty i)
      rw [Set.image_singleton] at e
      exact .of_ringEquiv e.symm.toRingEquiv
    refine IsRegularLocalRing.localization_of_isRegularRing_quotient ?_ Q hi
    -- the coordinate divides `ϖ`, which is a nonzerodivisor because the block is flat over `R`
    obtain ⟨z, hz⟩ : Ideal.Quotient.mk _ (X i) ∣ algebraMap R (PolystableBlock R σ ϖ) ϖ :=
      (map_dvd _ (Finset.dvd_prod_of_mem X (Finset.mem_univ i))).trans (mk_prod_X ϖ).dvd
    exact (mul_mem_nonZeroDivisors.1 (hz ▸ Module.Flat.algebraMap_mem_nonZeroDivisors hϖ)).1
  · -- the derivative `∏_{j ≠ i} X_j` of the relation is invertible at `Q`
    push Not at hQ
    let i := Classical.arbitrary σ
    refine Ideal.isRegularLocalRing_localization_of_derivation_notMem Q (D := pderiv i) ?_
    have h := (pderiv (R := R) i).apply_mul_prod_of_apply_eq i
      (x := X) (fun j ↦ by rw [pderiv_X, Pi.single_apply]) 1
    simp only [one_mul, Derivation.map_one_eq_zero, mul_zero, add_zero] at h
    rw [map_sub, h, pderiv_C, sub_zero, Ideal.mem_comap, map_prod, Ideal.IsPrime.prod_mem_iff]
    exact fun ⟨j, _, hj⟩ ↦ hQ j hj

end TauCeti.PolystableBlock
