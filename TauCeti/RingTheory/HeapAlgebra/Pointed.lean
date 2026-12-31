/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HeapAlgebra.Basic
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The group of a pointed affine heap

An origin `e` on an affine heap gives a group with product `[x,e,y]` and inverse `[e,x,e]`.
On the coordinate algebra we construct `TauCeti.HeapAlgebra.pointedHopfAlgebra` with
counit `e`. Its group law recovers the original ternary operation on all points.

When changing the origin from `e` to `f`, the group isomorphism `x ↦ [x,e,f]` acts
contravariantly on coordinates. Its pullback intertwines the two comultiplications
and satisfies the cocycle identity for three origins. This is the comparison needed
to glue the pointed groups over a cover on which the heap acquires a point.

## References

* A. Huber and S. Müller-Stach, *On the relation between Nori motives and Kontsevich
  periods*, Appendix A, Proposition A.6.
-/

public section

namespace TauCeti.HeapAlgebra

open Algebra.TensorProduct WithConv Heap
open scoped TensorProduct

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [HeapAlgebra R A]
  [CommSemiring B] [Algebra R B] (e f g : A →ₐ[R] R)

/-- Comultiplication for the group law with origin `e`. -/
noncomputable def pointedComul : A →ₐ[R] A ⊗[R] A :=
  (heap (toConv includeLeft) (toConv ((Algebra.ofId R _).comp e)) (toConv includeRight)).ofConv

theorem pointedComul_def : pointedComul e =
    (heap (toConv includeLeft) (toConv ((Algebra.ofId R _).comp e))
      (toConv includeRight)).ofConv :=
  (rfl)

/-- Evaluating the comultiplication at two points gives their pointed product. -/
@[simp]
theorem productMap_comp_pointedComul (x y : A →ₐ[R] B) :
    (productMap x y).comp (pointedComul e) =
      (heap (toConv x) (toConv ((Algebra.ofId R B).comp e)) (toConv y)).ofConv := by
  simp [pointedComul_def, ← AlgHom.comp_assoc]

private theorem pointedComul_coassoc :
    (Algebra.TensorProduct.assoc R R R A A A).toAlgHom.comp
      ((map (pointedComul e) (.id R A)).comp (pointedComul e)) =
      (map (.id R A) (pointedComul e)).comp (pointedComul e) := by
  let T := A ⊗[R] (A ⊗[R] A)
  let x : A →ₐ[R] T := includeLeft
  let y : A →ₐ[R] T := includeRight.comp includeLeft
  let z : A →ₐ[R] T := includeRight.comp includeRight
  have hl : (Algebra.TensorProduct.assoc R R R A A A).toAlgHom.comp
      (map (pointedComul e) (.id R A)) =
        productMap ((productMap x y).comp (pointedComul e)) z := by
    have h : (Algebra.TensorProduct.assoc R R R A A A).toAlgHom =
        productMap (productMap x y) z := by
      ext <;> simp [x, y, z, T, one_def, tmul_mul_tmul]
    rw [h, AlgHom.productMap_comp_map, AlgHom.comp_id]
  have hr : map (.id R A) (pointedComul e) =
      productMap x ((productMap y z).comp (pointedComul e)) := by
    have h : productMap y z = (includeRight : A ⊗[R] A →ₐ[R] T) :=
      AlgHom.productMap_comp_includeLeft_includeRight _
    rw [h]
    ext <;> simp [x, T]
  rw [← AlgHom.comp_assoc, hl, hr]
  simp [T]

private theorem pointedComul_counit_left :
    (map e (.id R A)).comp (pointedComul e) = (Algebra.TensorProduct.lid R A).symm.toAlgHom := by
  apply (AlgHom.cancel_left (f := (Algebra.TensorProduct.lid R A).toAlgHom)
    (Algebra.TensorProduct.lid R A).injective).mp
  have h : (Algebra.TensorProduct.lid R A).toAlgHom.comp (map e (.id R A)) =
      productMap ((Algebra.ofId R A).comp e) (.id R A) := by
    ext <;> simp [Algebra.smul_def]
  rw [← AlgHom.comp_assoc, h]
  simp

private theorem pointedComul_counit_right :
    (map (.id R A) e).comp (pointedComul e) = (Algebra.TensorProduct.rid R R A).symm.toAlgHom := by
  apply (AlgHom.cancel_left (f := (Algebra.TensorProduct.rid R R A).toAlgHom)
    (Algebra.TensorProduct.rid R R A).injective).mp
  have h : (Algebra.TensorProduct.rid R R A).toAlgHom.comp (map (.id R A) e) =
      productMap (.id R A) ((Algebra.ofId R A).comp e) := by
    ext <;> simp [Algebra.smul_def]
  rw [← AlgHom.comp_assoc, h]
  simp

/-- The Hopf algebra of the affine group with chosen origin `e`. It retains the algebra
structure of `A` and is intended for use as a local instance. -/
noncomputable abbrev pointedHopfAlgebra : HopfAlgebra R A :=
  letI := Bialgebra.ofAlgHom (pointedComul e) e (by exact pointedComul_coassoc e)
    (by exact pointedComul_counit_left e) (by exact pointedComul_counit_right e)
  let e' := toConv ((Algebra.ofId R A).comp e)
  let inv := (heap e' (toConv (.id R A)) e').ofConv
  HopfAlgebra.ofAlgHom inv
    (by
      -- The convolution uses the tensor lift underlying the commutative product map.
      suffices (productMap inv (.id R A)).comp (pointedComul e) =
          (Algebra.ofId R A).comp e from this
      simp [inv, e'])
    (by
      suffices (productMap (.id R A) inv).comp (pointedComul e) =
          (Algebra.ofId R A).comp e from this
      simp [inv, e'])

/-- The selected point is the counit. -/
theorem pointedHopfAlgebra_counitAlgHom :
    letI := pointedHopfAlgebra e
    Bialgebra.counitAlgHom R A = e :=
  (rfl)

/-- The coproduct inserts the selected point in the middle slot. -/
theorem pointedHopfAlgebra_comulAlgHom :
    letI := pointedHopfAlgebra e
    Bialgebra.comulAlgHom R A = pointedComul e :=
  (rfl)

/-- The antipode inserts the selected point in both outer slots. -/
theorem pointedHopfAlgebra_antipodeAlgHom :
    letI := pointedHopfAlgebra e
    let e' := toConv ((Algebra.ofId R A).comp e)
    HopfAlgebra.antipodeAlgHom R A = (heap e' (toConv (.id R A)) e').ofConv :=
  (rfl)

variable (B) in
/-- The identity on points is the image of the origin. -/
theorem pointedHopfAlgebra_one :
    letI := pointedHopfAlgebra e
    (1 : WithConv (A →ₐ[R] B)) = toConv ((Algebra.ofId R B).comp e) := by
  let := pointedHopfAlgebra e
  rw [AlgHom.convOne_def, pointedHopfAlgebra_counitAlgHom]

/-- Convolution with the pointed coproduct is the pointed group multiplication. -/
theorem pointedHopfAlgebra_mul (x y : WithConv (A →ₐ[R] B)) :
    letI := pointedHopfAlgebra e
    x * y = heap x (toConv ((Algebra.ofId R B).comp e)) y := by
  let := pointedHopfAlgebra e
  rw [AlgHom.convMul_def, ← AlgHom.comp_assoc, ← productMap_eq_comp_map]
  simp [pointedHopfAlgebra_comulAlgHom]

/-- Inversion on the group of points with origin `e`. -/
theorem pointedHopfAlgebra_inv (x : WithConv (A →ₐ[R] B)) :
    letI := pointedHopfAlgebra e
    let e' := toConv ((Algebra.ofId R B).comp e)
    x⁻¹ = heap e' x e' := by
  let := pointedHopfAlgebra e
  apply inv_eq_of_mul_eq_one_right
  rw [pointedHopfAlgebra_mul e, pointedHopfAlgebra_one B e]
  simp

/-- Forgetting the origin of the pointed group recovers the original heap on all points. -/
theorem pointedHopfAlgebra_heap (x y z : WithConv (A →ₐ[R] B)) :
    letI := pointedHopfAlgebra e
    heap x y z = x * y⁻¹ * z := by
  let := pointedHopfAlgebra e
  simp only [pointedHopfAlgebra_mul e, pointedHopfAlgebra_inv e, heap_assoc,
    heap_heap_cancel, heap_self_left]

/-- Forgetting the origin on coordinates recovers the initial ternary co-operation. -/
theorem pointedHopfAlgebra_hopfCoheap :
    letI := pointedHopfAlgebra e
    hopfCoheap R A = coheap (R := R) (A := A) := by
  let := pointedHopfAlgebra e
  apply toConv_injective
  rw [toConv_coheap, pointedHopfAlgebra_heap e, hopfCoheap_def, toConv_ofConv]

/-- Pullback of functions by the change of origin `x ↦ [x,e,f]`. -/
noncomputable def changeOrigin : A ≃ₐ[R] A :=
  let t (a b : A →ₐ[R] R) := (heap (toConv (.id R A))
    (toConv ((Algebra.ofId R A).comp a)) (toConv ((Algebra.ofId R A).comp b))).ofConv
  AlgEquiv.ofAlgHom (t e f) (t f e)
    (by simp [t, ← AlgHom.comp_assoc]) (by simp [t, ← AlgHom.comp_assoc])

theorem changeOrigin_toAlgHom :
    (changeOrigin e f).toAlgHom = (heap (toConv (.id R A))
      (toConv ((Algebra.ofId R A).comp e)) (toConv ((Algebra.ofId R A).comp f))).ofConv :=
  (rfl)

theorem changeOrigin_apply (a : A) :
    changeOrigin e f a = heap (toConv (.id R A)) (toConv ((Algebra.ofId R A).comp e))
      (toConv ((Algebra.ofId R A).comp f)) a :=
  DFunLike.congr_fun (changeOrigin_toAlgHom e f) a

/-- Evaluation of the pullback on arbitrary points. -/
theorem comp_changeOrigin (x : A →ₐ[R] B) :
    x.comp (changeOrigin e f).toAlgHom = (heap (toConv x)
      (toConv ((Algebra.ofId R B).comp e)) (toConv ((Algebra.ofId R B).comp f))).ofConv := by
  simp [changeOrigin_toAlgHom, ← AlgHom.comp_assoc]

@[simp]
theorem changeOrigin_self : changeOrigin e e = AlgEquiv.refl := by
  apply AlgEquiv.coe_toAlgHom_injective
  simp [changeOrigin_toAlgHom]

@[simp]
theorem changeOrigin_symm : (changeOrigin e f).symm = changeOrigin f e :=
  (rfl)

/-- Successive pullbacks on a function compose in the reverse order of the origins. -/
@[simp]
theorem changeOrigin_changeOrigin (a : A) :
    changeOrigin e f (changeOrigin f g a) = changeOrigin e g a := by
  have h : (changeOrigin e f).toAlgHom.comp (changeOrigin f g).toAlgHom =
      (changeOrigin e g).toAlgHom := by
    simp [changeOrigin_toAlgHom, ← AlgHom.comp_assoc]
  simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] using DFunLike.congr_fun h a

/-- The cocycle law for the transition maps, in the pullback direction. -/
@[simp]
theorem changeOrigin_trans :
    (changeOrigin f g).trans (changeOrigin e f) = changeOrigin e g := by
  ext a
  simp

/-- The transition respects the counits. -/
@[simp]
theorem counit_comp_changeOrigin : e.comp (changeOrigin e f).toAlgHom = f := by
  simp [comp_changeOrigin]

/-- The transition intertwines the group laws for the two origins. -/
theorem map_comp_pointedComul_changeOrigin :
    (map (changeOrigin e f).toAlgHom (changeOrigin e f).toAlgHom).comp (pointedComul f) =
      (pointedComul e).comp (changeOrigin e f).toAlgHom := by
  simp [pointedComul_def, changeOrigin_toAlgHom, ← AlgHom.comp_assoc]

/-- The action `(x,y) ↦ [x,e,y]` is unchanged if the group element is transported
to the new origin while the heap point is kept fixed. -/
theorem map_changeOrigin_id_comp_pointedComul :
    (map (changeOrigin e f).toAlgHom (.id R A)).comp (pointedComul f) = pointedComul e := by
  simp [pointedComul_def, changeOrigin_toAlgHom, ← AlgHom.comp_assoc]

end TauCeti.HeapAlgebra
