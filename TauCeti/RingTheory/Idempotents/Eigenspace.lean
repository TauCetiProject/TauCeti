/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.JointEigenspace
public import TauCeti.RingTheory.Idempotents.Module

/-!
# Joint eigenspaces of modules over a split algebra

For an algebra identified with a product of copies of its scalar semiring, the joint
eigenspace for each coordinate character is the image of the corresponding idempotent.
For a finite product these eigenspaces form an internal direct sum, with projections given by
multiplication by the coordinate idempotents. The description uses the given splitting and the
module's existing scalar actions.

* `AlgEquiv.jointEigenspace_evalAlgHom_comp_eq_smul_top` identifies an individual eigenspace,
  even for an infinite product.
* `AlgEquiv.isInternal_jointEigenspace_evalAlgHom_comp` gives the internal direct sum for a
  finite product.
-/

public section

open scoped DirectSum Pointwise

namespace AlgEquiv

variable {R A ι M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M] [DecidableEq ι]

/-- On a coordinate idempotent, multiplication by an element of a split algebra is scalar
multiplication by the corresponding coordinate of that element. -/
theorem mul_symm_single_one (e : A ≃ₐ[R] (ι → R)) (i : ι) (a : A) :
    a * e.symm (Pi.single i 1) = algebraMap R A (e a i) * e.symm (Pi.single i 1) := by
  apply e.injective
  simp only [map_mul, apply_symm_apply, commutes, Pi.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, ← Pi.single_mul_right, mul_one]

/-- The joint eigenspace for the `i`-th character of a split algebra is the image of the
coordinate idempotent. -/
theorem jointEigenspace_evalAlgHom_comp_eq_smul_top (e : A ≃ₐ[R] (ι → R)) (i : ι) :
    ((Pi.evalAlgHom R (fun _ : ι ↦ R) i).comp e.toAlgHom).jointEigenspace R M =
      e.symm (Pi.single i 1) • (⊤ : Submodule R M) := by
  let p := e.symm (Pi.single i 1)
  have hp : IsIdempotentElem p := by
    refine e.injective ?_
    simp [p, ← map_mul, ← Pi.single_mul]
  ext x
  rw [hp.mem_smul_top_iff_smul_eq_self, AlgHom.mem_jointEigenspace]
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, Pi.evalAlgHom_apply]
  refine ⟨fun h ↦ ?_, fun h a ↦ ?_⟩
  · simpa [p] using h p
  · have hm : a * p = algebraMap R A (e a i) * p := e.mul_symm_single_one i a
    calc
      a • x = a • (p • x) := congrArg (a • ·) h.symm
      _ = (algebraMap R A (e a i) * p) • x := by rw [← mul_smul, hm]
      _ = (e a i) • x := by rw [mul_smul, algebraMap_smul, h]

variable [Finite ι]

/-- A module over a finite split algebra is the internal direct sum of the joint eigenspaces
for the coordinate characters. -/
theorem isInternal_jointEigenspace_evalAlgHom_comp (e : A ≃ₐ[R] (ι → R)) :
    DirectSum.IsInternal
      (fun i ↦ ((Pi.evalAlgHom R (fun _ : ι ↦ R) i).comp e.toAlgHom).jointEigenspace R M) := by
  let := Fintype.ofFinite ι
  simp_rw [e.jointEigenspace_evalAlgHom_comp_eq_smul_top]
  exact TauCeti.isInternal_smul_top ((CompleteOrthogonalIdempotents.single
    (fun _ : ι ↦ R)).map e.symm.toAlgHom.toRingHom)

-- Run before simplification erases composition with the identity splitting.
/-- In the joint eigenspace decomposition, the `i`-th component is multiplication by the
`i`-th coordinate idempotent. -/
@[simp↓]
theorem coe_ofBijective_coeLinearMap_symm_apply_jointEigenspace_evalAlgHom_comp
    (e : A ≃ₐ[R] (ι → R)) (x : M) (i : ι) :
    (((LinearEquiv.ofBijective (DirectSum.coeLinearMap
        (fun j ↦ ((Pi.evalAlgHom R (fun _ : ι ↦ R) j).comp e.toAlgHom).jointEigenspace R M))
        e.isInternal_jointEigenspace_evalAlgHom_comp).symm x i) : M) =
      e.symm (Pi.single i 1) • x := by
  let := Fintype.ofFinite ι
  let p (j : ι) := e.symm (Pi.single j 1)
  have hp : CompleteOrthogonalIdempotents p :=
    (CompleteOrthogonalIdempotents.single (fun _ : ι ↦ R)).map e.symm.toAlgHom.toRingHom
  have h (P : ι → Submodule R M) (hP : P = fun j ↦ p j • ⊤)
      (hI : DirectSum.IsInternal P) :
      (((LinearEquiv.ofBijective (DirectSum.coeLinearMap P) hI).symm x i) : M) = p i • x := by
    subst P
    exact TauCeti.coe_ofBijective_coeLinearMap_symm_apply_smul_top hp x i
  exact h _ (funext e.jointEigenspace_evalAlgHom_comp_eq_smul_top) _

end AlgEquiv
