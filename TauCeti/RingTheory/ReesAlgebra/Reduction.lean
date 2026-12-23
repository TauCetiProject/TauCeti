/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.Reduction
public import TauCeti.RingTheory.ReesAlgebra.Grading

/-!
# Reductions and finite inclusions of Rees algebras

For a finitely generated ideal `I`, a subideal `J` is a reduction precisely when
`R[Jt] → R[It]` is finite. This gives a finiteness criterion that passes to the fibre cone
by taking the quotient by the maximal ideal. The proof uses the coefficient criterion
`Ideal.mem_integralClosure_reesAlgebra_iff` and the characterization of reductions by
integral closure.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*,
  Corollary 1.2.5 and Proposition 5.2.1.
* The corresponding result for reductions on modules is formalized in
  google-deepmind/formal-papers (PaperLib, commit `91adefe`),
  `PaperLib/RingTheory/ReesAlgebra/FiberCone.lean`, as
  `reesAlgebra.finite_inclusionAlgHom_iff_isReductionOn`.
-/

public section

open Polynomial

variable {R : Type*} [CommRing R] {I J : Ideal R}

/-- The Rees algebra is monotone in the ideal. -/
@[gcongr]
theorem reesAlgebra_mono (h : J ≤ I) : reesAlgebra J ≤ reesAlgebra I := by
  intro f hf
  exact (mem_reesAlgebra_iff I f).mpr fun n ↦
    Ideal.pow_right_mono h n ((mem_reesAlgebra_iff J f).mp hf n)

/-- A subideal of a finitely generated ideal is a reduction exactly when the inclusion
of their Rees algebras is finite. -/
theorem Ideal.isReductionOf_iff_finite_reesAlgebra (hI : I.FG) (hJI : J ≤ I) :
    J.IsReductionOf I ↔ (Subalgebra.inclusion (reesAlgebra_mono hJI)).Finite := by
  let ι := Subalgebra.inclusion (reesAlgebra_mono hJI)
  have hint (f : reesAlgebra I) :
      ι.toRingHom.IsIntegralElem f ↔ ∀ n, f.val.coeff n ∈ (J ^ n).integralClosure := by
    rw [← RingHom.IsIntegralElem.map_iff (g := (reesAlgebra I).val.toRingHom)
      Subtype.val_injective, ← Ideal.mem_integralClosure_reesAlgebra_iff,
      _root_.mem_integralClosure_iff]
    -- The composite with the inclusion into R[t] is the structure map for R[Jt].
    exact Iff.rfl
  constructor
  · intro h
    have hi : ι.toRingHom.IsIntegral := fun f ↦ (hint f).mpr fun n ↦
      J.integralClosure_pow_le n (Ideal.pow_right_mono (h.le_integralClosure hI) n
        ((mem_reesAlgebra_iff I _).mp f.property n))
    apply hi.to_finite
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap R (reesAlgebra J))
    rw [AlgHom.toRingHom_eq_coe, ι.comp_algebraMap, RingHom.finiteType_algebraMap]
    exact reesAlgebra.finiteType_of_fg hI
  · intro h
    refine Ideal.isReductionOf_of_le_integralClosure hI hJI fun x hx ↦ ?_
    have hi : ι.toRingHom.IsIntegral := RingHom.Finite.to_isIntegral h
    simpa using (hint _).mp (hi (reesAlgebra.monomialDegreeOne hx)) 1
