/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildCohomology.Bimodule
public import TauCeti.RingTheory.HochschildCohomology.Functoriality
import TauCeti.Algebra.Algebra.Subalgebra.Basic

/-!
# The centre of an algebra as its Hochschild cohomology in degree zero

Let `A` be an algebra over a commutative ring `R`. A Hochschild cochain of degree zero with
coefficients in `A` is an element of `A`, and it is a cocycle exactly when this element is central.
There are no coboundaries in degree zero, so `HH⁰(A, A)` is the centre of `A`. Multiplying the
values of a cocycle with coefficients in any bimodule by a central element of `A` gives a cocycle.

## Main definitions

* `TauCeti.hochschildBimoduleCohomology.centerEquiv`: the isomorphism of the centre of `A` with
  `HH⁰(A, A)`, which sends a central element `z` to the class of the cochain `z`.

## Main results

* `TauCeti.smul_mem_hochschildBimoduleCocycles_of_mem_center`: central multiples of cocycles are
  cocycles.
* `AlgEquiv.hochschildBimoduleCohomologyCongr_centerEquiv`: the isomorphism of the centre with
  `HH⁰(A, A)` is natural for isomorphisms of algebras.

## References

* J.-L. Loday, *Cyclic Homology*, §1.5.
-/

public section

noncomputable section

namespace TauCeti

section Cochain

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- The cochain of degree zero with value `z : A` is a cocycle exactly when `z` is central. -/
theorem constOfIsEmpty_mem_hochschildBimoduleCocycles_zero_iff {z : A} :
    MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) z ∈
      hochschildBimoduleCocycles R A A 0 ↔ z ∈ Subalgebra.center R A := by
  rw [mem_hochschildBimoduleCocycles_zero_iff, Subalgebra.mem_center_iff]
  simp

/-- Multiplying the values of a Hochschild cocycle by a central element of the algebra gives a
cocycle. -/
theorem smul_mem_hochschildBimoduleCocycles_of_mem_center {R A M : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] {z : A}
    (hz : z ∈ Subalgebra.center R A) {n : ℕ} {ψ : (Fin n → A) →ₘₗ[R] M}
    (hψ : ψ ∈ hochschildBimoduleCocycles R A M n) :
    z • ψ ∈ hochschildBimoduleCocycles R A M n := by
  have h := (NonUnitalAlgHom.id R A).mapLinearMap_mem_hochschildBimoduleCocycles
    (DistribSMul.toLinearMap R M z)
    (fun a x ↦ by simp [smul_smul, Subalgebra.mem_center_iff.1 hz a])
    (fun a x ↦ by simp [smul_comm z]) hψ
  convert h using 1
  ext a
  simp

end Cochain

namespace hochschildBimoduleCohomology

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- **Hochschild cohomology in degree zero is the centre**: the isomorphism `Z(A) ≃ HH⁰(A, A)`
which sends a central element `z` to the class of the cochain of degree zero with value `z`
(`TauCeti.hochschildBimoduleCohomology.centerEquiv_apply`). -/
def centerEquiv : Subalgebra.center R A ≃ₗ[R] hochschildBimoduleCohomology R A A 0 :=
  (Subalgebra.center R A).toSubmoduleEquiv.symm ≪≫ₗ
    LinearEquiv.ofEq _ _ (map_hochschildBimoduleCocycles_zero_self R A).symm ≪≫ₗ
    ((MultilinearMap.constLinearEquivOfIsEmpty R (RingHom.id R)
      (fun _ : Fin 0 ↦ A) A).symm.submoduleMap (hochschildBimoduleCocycles R A A 0)).symm ≪≫ₗ
    zeroEquiv R A A

variable {R A}

/-- The class in `HH⁰(A, A)` of a central element `z` is the class of the cocycle `z`. -/
theorem centerEquiv_apply (z : Subalgebra.center R A) :
    centerEquiv R A z = mk R A A 0 ⟨MultilinearMap.constOfIsEmpty (RingHom.id R) _ (z : A),
      constOfIsEmpty_mem_hochschildBimoduleCocycles_zero_iff.2 z.property⟩ := by
  rw [centerEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    zeroEquiv_apply]
  exact congrArg _ ((LinearEquiv.symm_apply_eq _).2 (Subtype.ext (by simp)))

/-- The central element of the class of a cocycle of degree zero is its value. -/
@[simp]
theorem coe_centerEquiv_symm_mk (ψ : hochschildBimoduleCocycles R A A 0) :
    ((centerEquiv R A).symm (mk R A A 0 ψ) : A) = ψ.val 0 := by
  have h : centerEquiv R A ⟨ψ.val 0, Subalgebra.mem_center_iff.2 fun x ↦ by
      simpa using (mem_hochschildBimoduleCocycles_zero_iff ψ.val).1 ψ.property x⟩ =
      mk R A A 0 ψ := by
    rw [centerEquiv_apply]
    exact congrArg _ (Subtype.ext (MultilinearMap.ext fun v ↦ by simp [Subsingleton.elim v 0]))
  rw [← h, LinearEquiv.symm_apply_apply]

end hochschildBimoduleCohomology

end TauCeti

namespace AlgEquiv

open TauCeti

universe u v

variable {R : Type u} {A B : Type v} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- On `HH⁰(A, A)`, which is the centre of `A`, the transport along `e` is the isomorphism of
centres induced by `e`. -/
@[simp]
theorem hochschildBimoduleCohomologyCongr_centerEquiv (e : A ≃ₐ[R] B)
    (z : Subalgebra.center R A) :
    e.hochschildBimoduleCohomologyCongr e.toLinearEquiv (fun a x ↦ by simp) (fun a x ↦ by simp) 0
        (hochschildBimoduleCohomology.centerEquiv R A z) =
      hochschildBimoduleCohomology.centerEquiv R B (Subalgebra.centerCongr e z) := by
  rw [hochschildBimoduleCohomology.centerEquiv_apply,
    hochschildBimoduleCohomology.centerEquiv_apply, hochschildBimoduleCohomologyCongr_mk]
  have hz : (Subalgebra.centerCongr e z : B) = e z :=
    Subalgebra.centerCongr_symm_apply_coe e.symm z
  exact congrArg _ (Subtype.ext (MultilinearMap.ext fun a ↦ by simp [hz]))

end AlgEquiv
