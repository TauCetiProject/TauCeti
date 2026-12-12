/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.RingTheory.AdjoinRoot.Factors
public import TauCeti.Algebra.Ring.IsFormallyReal
import TauCeti.Algebra.Polynomial.RealClosed.Map
import TauCeti.Algebra.Ring.Pi

/-!
# Formally real polynomial quotients over real closed fields

If the algebra obtained by adjoining a root of a polynomial is formally real, the polynomial
splits. For a nonzero polynomial the quotient is reduced, so the Chinese remainder isomorphism
`AdjoinRoot.equivPiFactors` applies. Each field factor is formally real by its inclusion into
the product, hence can only come from a linear factor over a real closed field.

This detects splitting of the minimal polynomial in a formally real algebra without assuming
that the algebra is a domain.
-/

public section

namespace Polynomial

/-- Over a real closed field, a polynomial whose root algebra is formally real splits. -/
theorem splits_of_isFormallyReal_adjoinRoot {K : Type*} [Field K] [IsRealClosed K]
    (f : K[X]) [IsFormallyReal (AdjoinRoot f)] : f.Splits := by
  classical
  by_cases hf : f = 0
  · exact hf.symm ▸ Splits.zero
  have hsq := (isRadical_iff_squarefree_of_ne_zero hf).mp
    (AdjoinRoot.isReduced_iff_isRadical.mp inferInstance)
  let e := AdjoinRoot.equivPiFactors hf hsq
  have : IsFormallyReal ((p : f.Factors) → AdjoinRoot (p : K[X])) :=
    IsFormallyReal.of_injective e.symm e.symm.injective
  let : Fintype f.Factors := @Fintype.ofFinite _ (Factors.finite hf)
  have ha := Factors.associated_prod hsq
  refine Splits.of_dvd (Splits.prod ?_) (ha.ne_zero_iff.mpr hf) ha.symm.dvd
  intro p _
  have : IsFormallyReal (AdjoinRoot (p : K[X])) :=
    IsFormallyReal.of_injective
      (NonUnitalRingHom.single (fun q : f.Factors ↦ AdjoinRoot (q : K[X])) p)
      (by rw [NonUnitalRingHom.coe_single]; exact Pi.single_injective p)
  apply Splits.of_natDegree_eq_one
  by_contra h
  exact p.irreducible.not_isRoot_map_of_natDegree_ne_one h _ _ (AdjoinRoot.isRoot_root _)

end Polynomial
