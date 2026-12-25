/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.CyclicQuotient
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.LinearAlgebra.TensorPower.Basic
public import TauCeti.RingTheory.CyclicCohomology.PrecyclicBar.Basic
import TauCeti.Algebra.Homology.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# Hochschild homology in degree zero

Let `A` be an associative algebra over a commutative ring `R`, not necessarily unital. The
Hochschild complex of its precyclic bar construction starts with

```text
A ⊗ A ⟶ A,   a ⊗ b ↦ a b - b a,
```

so its homology in degree zero is the cyclic quotient `A / [A, A]`. The term of degree zero is the
first tensor power of `A`, which `TauCeti.TensorPower.oneEquiv` identifies with `A`.

## Main definitions

* `TauCeti.precyclicBar.homologyZeroEquiv`: Hochschild homology in degree zero is `A / [A, A]`.

## Main results

* `TauCeti.precyclicBar.homologyZeroEquiv_homologyMap_precyclicBarMap`: the identification is
  natural in homomorphisms of nonunital algebras.

## References

* J.-L. Loday, *Cyclic Homology*, §1.1.
-/

public section

open CategoryTheory PiTensorProduct
open scoped TensorProduct

namespace TauCeti.precyclicBar

universe v u

variable (R : Type u) [CommRing R] (A : Type v) [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

variable {R A} in
/-- The Hochschild boundary from degree one to degree zero is the commutator. -/
lemma oneEquiv_hochschildBoundary_tprod (a : Fin 2 → A) :
    TensorPower.oneEquiv R A (((precyclicBar R A).hochschildBoundary 0).hom (tprod R a)) =
      a 0 * a 1 - a 1 * a 0 := by
  rw [precyclicBar.hochschildBoundary_tprod, hochschildCoboundary_zero_apply, map_sub,
    TensorPower.oneEquiv_tprod, TensorPower.oneEquiv_tprod]

/-- The image of the differential of the Hochschild complex in degree zero is the commutator
submodule. -/
lemma map_range_hochschildComplex_d_one_zero :
    (LinearMap.range ((precyclicBar R A).hochschildComplex.d 1 0).hom).map
      (TensorPower.oneEquiv R A).toLinearMap = commutatorSubmodule R A := by
  rw [PrecyclicObject.hochschildComplex_d]
  refine le_antisymm ?_ (commutatorSubmodule_le_iff.2 fun x y ↦
    ⟨_, LinearMap.mem_range_self _ (tprod R ![x, y]), by
      simpa using oneEquiv_hochschildBoundary_tprod ![x, y]⟩)
  rw [Submodule.map_le_iff_le_comap, LinearMap.range_le_iff_comap, eq_top_iff,
    ← span_tprod_eq_top (R := R) (s := fun _ : Fin 2 ↦ A), Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    oneEquiv_hochschildBoundary_tprod]
  exact mul_sub_mul_mem_commutatorSubmodule R A _ _

/-- The Hochschild homology of `A` in degree zero is the cyclic quotient `A / [A, A]`. -/
noncomputable def homologyZeroEquiv :
    (precyclicBar R A).hochschildComplex.homology 0 ≃ₗ[R] cyclicQuotient R A :=
  ((precyclicBar R A).hochschildComplex.homologyZeroIsoCokernel ≪≫
      ModuleCat.cokernelIsoRangeQuotient _).toLinearEquiv ≪≫ₗ
    Submodule.Quotient.equiv _ _ (TensorPower.oneEquiv R A)
      (map_range_hochschildComplex_d_one_zero R A)

variable {R A}

/-- `homologyZeroEquiv` sends the class of a cycle, which in degree zero is any element of `A`, to
its class modulo commutators. -/
@[simp]
lemma homologyZeroEquiv_homologyπ (z : (precyclicBar R A).hochschildComplex.cycles 0) :
    homologyZeroEquiv R A (((precyclicBar R A).hochschildComplex.homologyπ 0).hom z) =
      Submodule.Quotient.mk
        (TensorPower.oneEquiv R A (((precyclicBar R A).hochschildComplex.iCycles 0).hom z)) := by
  have h := (precyclicBar R A).hochschildComplex.homologyπ_comp_homologyZeroIsoCokernel_hom =≫
    (ModuleCat.cokernelIsoRangeQuotient _).hom
  rw [Category.assoc, Category.assoc, ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom] at h
  rw [homologyZeroEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, Iso.trans_hom,
    ← ConcreteCategory.comp_apply, h, ConcreteCategory.comp_apply]
  simp

/-- The inverse of `homologyZeroEquiv` sends the class of `x` modulo commutators to the homology
class of `x`, regarded as a cycle of degree zero. -/
@[simp]
lemma homologyZeroEquiv_symm_mk (x : A) :
    (homologyZeroEquiv R A).symm (Submodule.Quotient.mk x) =
      ((precyclicBar R A).hochschildComplex.homologyπ 0).hom
        ((precyclicBar R A).hochschildComplex.cycles₀Iso.inv.hom (tprod R fun _ ↦ x)) := by
  rw [LinearEquiv.symm_apply_eq, homologyZeroEquiv_homologyπ,
    ChainComplex.moduleCat_iCycles_cycles₀Iso_inv_apply, TensorPower.oneEquiv_tprod]

/-- If a morphism of precyclic bar constructions acts in degree zero, modulo commutators, as a
linear map `φ` of cyclic quotients, then it induces `φ` on Hochschild homology in degree zero. -/
lemma homologyZeroEquiv_homologyMap {B : Type v} [NonUnitalRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] (f : precyclicBar R A ⟶ precyclicBar R B)
    (φ : cyclicQuotient R A →ₗ[R] cyclicQuotient R B)
    (h : ∀ x : A, φ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (TensorPower.oneEquiv R B ((f.app 0).hom (tprod R fun _ ↦ x))))
    (y : (precyclicBar R A).hochschildComplex.homology 0) :
    homologyZeroEquiv R B ((HomologicalComplex.homologyMap
        (PrecyclicObject.hochschildComplexMap f) 0).hom y) = φ (homologyZeroEquiv R A y) := by
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ _ y
  obtain ⟨x, hx⟩ := (TensorPower.oneEquiv R A).symm.surjective
    (((precyclicBar R A).hochschildComplex.iCycles 0).hom z)
  rw [TensorPower.oneEquiv_symm_apply] at hx
  rw [HomologicalComplex.moduleCat_homologyMap_homologyπ, homologyZeroEquiv_homologyπ,
    homologyZeroEquiv_homologyπ, HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, ← hx]
  simp [h]

/-- The identification of Hochschild homology in degree zero with the cyclic quotient is natural in
homomorphisms of nonunital algebras. -/
@[simp]
lemma homologyZeroEquiv_homologyMap_precyclicBarMap {B : Type v} [NonUnitalRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] (f : A →ₙₐ[R] B)
    (y : (precyclicBar R A).hochschildComplex.homology 0) :
    homologyZeroEquiv R B ((HomologicalComplex.homologyMap
        (PrecyclicObject.hochschildComplexMap (precyclicBarMap f)) 0).hom y) =
      cyclicQuotientMap R f (homologyZeroEquiv R A y) :=
  homologyZeroEquiv_homologyMap _ _ (fun x ↦ by simp) y

end TauCeti.precyclicBar
