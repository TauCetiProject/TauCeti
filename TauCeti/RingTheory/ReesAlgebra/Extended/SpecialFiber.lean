/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ReesAlgebra.Extended
import TauCeti.RingTheory.ReesAlgebra.AssociatedGraded
import TauCeti.RingTheory.ReesAlgebra.Extended.Inclusion

/-!
# The special fibre of the extended Rees algebra

Let `I` be an ideal of a commutative ring `R`. The quotient `R[It, t⁻¹] ⧸ (t⁻¹)` of the extended
Rees algebra by its parameter is the associated graded ring of `I`
(`Ideal.extendedReesAlgebra.quotientEquivAssociatedGraded`). Its spectrum is the special fibre of
the deformation to the normal cone. This file presents it as a quotient of the ordinary Rees
algebra: the composite `R[It] → R[It, t⁻¹] → R[It, t⁻¹] ⧸ (t⁻¹)` is surjective with kernel
`I R[It]`.

## Main declarations

* `Ideal.extendedReesAlgebra.reesToSpecialFiber I`: the homomorphism
  `R[It] → R[It, t⁻¹] ⧸ (t⁻¹)`, with `reesToSpecialFiber_surjective` and `ker_reesToSpecialFiber`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Chapter 5.
-/

public section

namespace Ideal.extendedReesAlgebra

universe u

variable {R : Type u} [CommRing R] {I : Ideal R}

variable (I) in
/-- The homomorphism from the Rees algebra `R[It]` to the quotient `R[It, t⁻¹] ⧸ (t⁻¹)` of the
extended Rees algebra by its parameter. -/
noncomputable def reesToSpecialFiber :
    reesAlgebra I →ₐ[R] I.extendedReesAlgebra ⧸ Ideal.span {tInv I} :=
  (Ideal.Quotient.mkₐ R (Ideal.span {tInv I})).comp (toExtendedRees I)

/-- The homomorphism `reesToSpecialFiber I` sends a Rees polynomial to its class. -/
theorem reesToSpecialFiber_apply (x : reesAlgebra I) :
    reesToSpecialFiber I x = Ideal.Quotient.mk (Ideal.span {tInv I}) (toExtendedRees I x) :=
  (rfl)

/-- The Rees algebra maps onto `R[It, t⁻¹] ⧸ (t⁻¹)`. -/
theorem reesToSpecialFiber_surjective : Function.Surjective (reesToSpecialFiber I) := by
  intro y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x, hx⟩ := reesAlgebra.toAssociatedGraded_surjective I (toAssociatedGraded I y)
  refine ⟨x, ?_⟩
  rw [reesToSpecialFiber_apply, Ideal.Quotient.eq, ← ker_toAssociatedGraded, RingHom.mem_ker,
    map_sub, sub_eq_zero]
  exact (toAssociatedGraded_toExtendedRees I x).trans hx

/-- The kernel of `R[It] → R[It, t⁻¹] ⧸ (t⁻¹)` is the ideal `I R[It]`. -/
theorem ker_reesToSpecialFiber :
    RingHom.ker (reesToSpecialFiber I).toRingHom =
      I.map (algebraMap R (reesAlgebra I)) := by
  rw [← reesAlgebra.ker_toAssociatedGraded]
  ext x
  rw [RingHom.mem_ker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    RingHom.coe_coe, reesToSpecialFiber_apply,
    Ideal.Quotient.eq_zero_iff_mem, ← ker_toAssociatedGraded, RingHom.mem_ker]
  exact (toAssociatedGraded_toExtendedRees I x).congr_left

end Ideal.extendedReesAlgebra
