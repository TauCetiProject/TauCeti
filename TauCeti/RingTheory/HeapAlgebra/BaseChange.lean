/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HeapAlgebra.Basic
import TauCeti.RingTheory.TensorProduct.LiftEquiv

/-!
# Scalar extension of affine heaps

For a heap algebra `A` over `R` and a commutative `R`-algebra `S`, the points of
`S ⊗[R] A` in an `S`-algebra `B` are the points of `A` in `B` viewed as an `R`-algebra.
We construct the co-operation by applying the original heap law to the restrictions of
the three universal points. The resulting identification respects the heap operation
and is natural in both the value algebra and the heap algebra.

In particular, after scalar extension to `A` itself there is a tautological point
corresponding to the identity of `A`. This supplies an origin over the heap even when
the heap has no rational point over the base.

## References

* A. Huber and S. Müller-Stach, *On the relation between Nori motives and Kontsevich
  periods*, Appendix A, Proposition A.6.
-/

public section

namespace TauCeti.HeapAlgebra

open Algebra.TensorProduct WithConv Heap
open scoped TensorProduct

variable {R S A B C : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [CommSemiring A] [Algebra R A] [HeapAlgebra R A]
  [CommSemiring B] [Algebra S B] [Algebra R B] [IsScalarTower R S B]
  [CommSemiring C] [Algebra S C] [Algebra R C] [IsScalarTower R S C]

variable (R S A) in
/-- The co-operation after extending scalars, obtained by evaluating the original heap
on the three universal points over `S`. -/
private noncomputable def baseChangeCoheap :
    S ⊗[R] A →ₐ[S] (S ⊗[R] A) ⊗[S] ((S ⊗[R] A) ⊗[S] (S ⊗[R] A)) :=
  let X := S ⊗[R] A
  let T := X ⊗[S] (X ⊗[S] X)
  let _ : CommSemiring T := inferInstance
  let res := (AlgHom.liftEquiv R S A T).symm
  AlgHom.liftEquiv R S A T ((productMap (res includeLeft)
    (productMap (res (includeRight.comp includeLeft))
      (res (includeRight.comp includeRight)))).comp coheap)

private theorem restrict_productMap_baseChangeCoheap (x y z : S ⊗[R] A →ₐ[S] B) :
    let res := (AlgHom.liftEquiv R S A B).symm
    res ((productMap x (productMap y z)).comp (baseChangeCoheap R S A)) =
      (heap (toConv (res x)) (toConv (res y)) (toConv (res z))).ofConv := by
  let X := S ⊗[R] A
  let T := X ⊗[S] (X ⊗[S] X)
  let _ : CommSemiring T := inferInstance
  let res := (AlgHom.liftEquiv R S A T).symm
  let p := productMap x (productMap y z)
  have he (f : X →ₐ[S] T) : (p.restrictScalars R).comp (res f) =
      (AlgHom.liftEquiv R S A B).symm (p.comp f) := by
    ext a
    simp [res]
  ext a
  have hp (f : A ⊗[R] (A ⊗[R] A) →ₐ[R] T) (a : A ⊗[R] (A ⊗[R] A)) :
      p (f a) = ((p.restrictScalars R).comp f) a := by simp
  simp only [baseChangeCoheap, AlgHom.liftEquiv_symm_apply, AlgHom.comp_apply,
    AlgHom.liftEquiv_tmul, one_smul, heap_def, ofConv_toConv]
  rw [hp, comp_productMap, comp_productMap, he, he, he]
  simp [p, ← AlgHom.comp_assoc]

variable (R S A) in
/-- Scalar extension of a heap algebra. -/
@[no_expose]
noncomputable instance baseChange : HeapAlgebra S (S ⊗[R] A) :=
  ofPoints (baseChangeCoheap R S A)
    (fun {B} _ _ x y z u v ↦ by
      let := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
      let : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      apply (AlgHom.liftEquiv R S A B).symm.injective
      simp only [restrict_productMap_baseChangeCoheap, toConv_ofConv, heap_assoc])
    (fun {B} _ _ x y ↦ by
      let := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
      let : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      apply (AlgHom.liftEquiv R S A B).symm.injective
      simp only [restrict_productMap_baseChangeCoheap, heap_self_left, ofConv_toConv])
    (fun {B} _ _ x y ↦ by
      let := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
      let : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      apply (AlgHom.liftEquiv R S A B).symm.injective
      simp only [restrict_productMap_baseChangeCoheap, heap_self_right, ofConv_toConv])

/-- On a pure tensor, apply the original co-operation and insert each of its factors
into the corresponding copy of the extended algebra. -/
theorem coheap_baseChange_tmul (s : S) (a : A) :
    let X := S ⊗[R] A
    let T := X ⊗[S] (X ⊗[S] X)
    let _ : CommSemiring T := inferInstance
    let res := (AlgHom.liftEquiv R S A T).symm
    coheap (R := S) (s ⊗ₜ[R] a) = s • productMap (res includeLeft)
      (productMap (res (includeRight.comp includeLeft))
        (res (includeRight.comp includeRight))) (coheap (R := R) a) := by
  simp only [ofPoints_coheap, baseChangeCoheap, AlgHom.liftEquiv_tmul,
    AlgHom.comp_apply]

/-- Restricting points along `a ↦ 1 ⊗ a` preserves the ternary operation. -/
@[simp]
theorem _root_.WithConv.liftEquiv_symm_heap (x y z : WithConv (S ⊗[R] A →ₐ[S] B)) :
    (AlgHom.liftEquiv R S A B).symm (heap x y z).ofConv =
      (heap (toConv ((AlgHom.liftEquiv R S A B).symm x.ofConv))
        (toConv ((AlgHom.liftEquiv R S A B).symm y.ofConv))
        (toConv ((AlgHom.liftEquiv R S A B).symm z.ofConv))).ofConv := by
  rw [heap_def, ofConv_toConv, baseChange, ofPoints_coheap]
  exact restrict_productMap_baseChangeCoheap _ _ _

variable (S) in
/-- The extension of a point by `s ⊗ a ↦ s • x(a)` preserves the ternary operation. -/
@[simp]
theorem liftEquiv_heap (x y z : WithConv (A →ₐ[R] B)) :
    AlgHom.liftEquiv R S A B (heap x y z).ofConv =
      (heap (toConv (AlgHom.liftEquiv R S A B x.ofConv))
        (toConv (AlgHom.liftEquiv R S A B y.ofConv))
        (toConv (AlgHom.liftEquiv R S A B z.ofConv))).ofConv := by
  apply (AlgHom.liftEquiv R S A B).symm.injective
  simp

/-- Extension of heap points is natural in the value algebra. -/
theorem _root_.AlgHom.compHeapHom_liftEquiv (f : B →ₐ[S] C) (x : WithConv (A →ₐ[R] B)) :
    compHeapHom (S ⊗[R] A) f (toConv (AlgHom.liftEquiv R S A B x.ofConv)) =
      toConv (AlgHom.liftEquiv R S A C (compHeapHom A (f.restrictScalars R) x).ofConv) := by
  ext a
  simp

end TauCeti.HeapAlgebra

namespace TauCeti.HeapAlgHom

open Algebra.TensorProduct WithConv Heap HeapAlgebra
open scoped TensorProduct

variable {R : Type*} (S : Type*) {A A' A'' : Type*} [CommSemiring R] [CommSemiring S]
  [Algebra R S] [CommSemiring A] [Algebra R A] [HeapAlgebra R A]
  [CommSemiring A'] [Algebra R A'] [HeapAlgebra R A']
  [CommSemiring A''] [Algebra R A''] [HeapAlgebra R A'']

/-- Extension of a map of heap algebras by the identity on the new scalars. -/
noncomputable def baseChange (f : HeapAlgHom R A A') :
    HeapAlgHom S (S ⊗[R] A) (S ⊗[R] A') :=
  AlgHom.toHeapAlgHomOfPoints (map (.id S S) f.toAlgHom) fun {B} _ _ x y z ↦ by
    let := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
    let : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hr (g : S ⊗[R] A' →ₐ[S] B) :
        (AlgHom.liftEquiv R S A B).symm (g.comp (map (.id S S) f.toAlgHom)) =
          ((AlgHom.liftEquiv R S A' B).symm g).comp f.toAlgHom := by
      ext a
      simp
    apply (AlgHom.liftEquiv R S A B).symm.injective
    simp only [hr, liftEquiv_symm_heap]
    let res := (AlgHom.liftEquiv R S A' B).symm
    simpa only [pointsHeapHom_apply] using congrArg ofConv ((f.pointsHeapHom B).map_heap
      (toConv (res x.ofConv)) (toConv (res y.ofConv)) (toConv (res z.ofConv)))

@[simp]
theorem baseChange_toAlgHom (f : HeapAlgHom R A A') :
    (f.baseChange S).toAlgHom = map (.id S S) f.toAlgHom :=
  AlgHom.toHeapAlgHomOfPoints_toAlgHom _ _

@[simp]
theorem baseChange_tmul (f : HeapAlgHom R A A') (s : S) (a : A) :
    f.baseChange S (s ⊗ₜ[R] a) = s ⊗ₜ[R] f a := by
  simp [baseChange]

variable (R A) in
@[simp]
theorem baseChange_id :
    (HeapAlgHom.id R A).baseChange S = HeapAlgHom.id S (S ⊗[R] A) := by
  apply ext
  simp

theorem baseChange_comp (g : HeapAlgHom R A' A'') (f : HeapAlgHom R A A') :
    (g.comp f).baseChange S = (g.baseChange S).comp (f.baseChange S) := by
  apply ext
  simp only [baseChange_toAlgHom, comp_toAlgHom, map_id_comp]

/-- The identification of points under scalar extension is natural in the heap algebra. -/
theorem pointsHeapHom_baseChange_liftEquiv {B : Type*} [CommSemiring B] [Algebra S B]
    [Algebra R B] [IsScalarTower R S B] (f : HeapAlgHom R A A') (x : WithConv (A' →ₐ[R] B)) :
    (f.baseChange S).pointsHeapHom B (toConv (AlgHom.liftEquiv R S A' B x.ofConv)) =
      toConv (AlgHom.liftEquiv R S A B (f.pointsHeapHom B x).ofConv) := by
  simp only [pointsHeapHom_apply, ofConv_toConv, baseChange_toAlgHom, AlgHom.liftEquiv_comp_map]

end TauCeti.HeapAlgHom
