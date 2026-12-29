/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.RingTheory.Huber.Pair.Reduction

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Reduction of the least ring of integral elements

Let `A` be a Huber ring whose canonical reduction `A° ⧸ A°°` is a `ZMod n`-algebra.
These results give the ring calculation for the residue field criterion for partial properness.

* `TauCeti.Huber.ringOfIntegralElementsOrderIso_plusClosure_empty`: for nonzero `n`, the image
  of the least ring of integral elements is the integral closure of `ZMod n` in the reduction.
* `TauCeti.Huber.plusClosure_empty_eq_powerBoundedSubring_iff`: for prime `n`, the least ring
  equals `A°` exactly when the reduction is algebraic over `ZMod n`.

## References

* P. Scholze, *Étale cohomology of diamonds*, Definition 18.4 and Remark 18.5.
* `TauCeti.Huber.ringOfIntegralElementsOrderIso` for the correspondence under reduction.
-/

public section

namespace TauCeti.Huber

variable (A : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]

-- The modulus is a parameter that cannot be inferred from the left side.
/-- If the canonical reduction is a `ZMod n`-algebra for nonzero `n`, the least ring of integral
elements maps to the integral closure of `ZMod n` in the reduction. -/
theorem ringOfIntegralElementsOrderIso_plusClosure_empty (n : ℕ) [NeZero n]
    [Algebra (ZMod n) (CanonicalReduction A)] :
    (ringOfIntegralElementsOrderIso A
      ⟨plusClosure ∅, isRingOfIntegralElements_plusClosure (Set.empty_subset _)⟩).val =
        (integralClosure (ZMod n) (CanonicalReduction A)).toSubring := by
  let e := ringOfIntegralElementsOrderIso A
  let P := (⟨plusClosure ∅, isRingOfIntegralElements_plusClosure (Set.empty_subset _)⟩ :
    {R : Subring A // IsRingOfIntegralElements R})
  let S := (integralClosure (ZMod n) (CanonicalReduction A)).toSubring
  let T := e.symm ⟨S, inferInstance⟩
  apply le_antisymm
  · have := T.property.isIntegrallyClosedIn
    have h : P ≤ T := plusClosure_le T.property.isOpen (Set.empty_subset _)
    exact e.le_symm_apply.mp h
  · have := (e P).property
    refine Subring.integralClosure_le_iff.mpr fun x ↦ ?_
    rw [← ZMod.natCast_zmod_val x, map_natCast]
    exact natCast_mem _ _

-- The prime is a parameter that cannot be inferred from the left side.
/-- If the canonical reduction is a `ZMod p`-algebra for prime `p`, the least ring of integral
elements equals the power-bounded subring iff the reduction is algebraic over `ZMod p`. -/
theorem plusClosure_empty_eq_powerBoundedSubring_iff (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) (CanonicalReduction A)] :
    plusClosure (∅ : Set A) = powerBoundedSubring A ↔
      Algebra.IsAlgebraic (ZMod p) (CanonicalReduction A) := by
  have hmem (a : powerBoundedSubring A) :
      Ideal.Quotient.mk (topologicallyNilpotentIdeal A) a ∈
        integralClosure (ZMod p) (CanonicalReduction A) ↔ (a : A) ∈ plusClosure ∅ := by
    have h := mk_mem_ringOfIntegralElementsOrderIso_iff (A := A)
      ⟨plusClosure ∅, isRingOfIntegralElements_plusClosure (Set.empty_subset _)⟩ a
    rw [ringOfIntegralElementsOrderIso_plusClosure_empty A p] at h
    exact h
  rw [Algebra.isAlgebraic_iff_isIntegral, ← integralClosure_eq_top_iff]
  constructor
  · intro h
    refine top_unique fun x _ ↦ ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply (hmem a).mpr
    rw [h]
    exact a.property
  · intro h
    refine le_antisymm (isRingOfIntegralElements_plusClosure
      (Set.empty_subset _)).le_powerBoundedSubring fun a ha ↦ (hmem ⟨a, ha⟩).mp ?_
    rw [h]
    trivial

end TauCeti.Huber
