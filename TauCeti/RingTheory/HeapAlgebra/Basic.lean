/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Algebra.Heap.Basic

import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Heap algebras

A heap algebra over `R` is a commutative `R`-algebra `A` with an algebra map
`A → A ⊗ (A ⊗ A)`, the ternary co-operation, which satisfies the duals of the heap axioms. It is
the coordinate algebra of an affine heap over `R`: for each commutative `R`-algebra `B` the
`B`-points of `A` form a heap. A Hopf algebra is a heap algebra with a chosen point, the counit,
and its points have the heap operation `x * y⁻¹ * z` for the convolution product.

A heap algebra has no counit, so it need not have a point with values in `R`. When `A` is
faithfully flat over `R`, it is the coordinate algebra of a torsor without a chosen point. In
general `A` may be zero, which gives the empty heap.

The points are written in `WithConv (A →ₐ[R] B)`, as in Mathlib's convolution monoid of the
points of a bialgebra and in the convolution group of the points of a Hopf algebra.

## Main definitions

* `TauCeti.HeapAlgebra R A`: the ternary co-operation `HeapAlgebra.coheap R A` with its axioms.
* The heap structure on `WithConv (A →ₐ[R] B)`.
* `TauCeti.HeapAlgebra.compHeapHom`: an algebra map `B → B'` gives a map of heaps on points.
* `TauCeti.HeapAlgebra.ofPoints`: a co-operation whose operation on points satisfies the heap
  axioms defines a heap algebra.
* `TauCeti.HeapAlgebra.hopfCoheap`: the ternary co-operation of a commutative Hopf algebra.
* `TauCeti.HeapAlgebra.ofHopfAlgebra`: the heap algebra of a commutative Hopf algebra.
* `TauCeti.HeapAlgHom`: algebra maps that respect the co-operations.
* `AlgHom.toHeapAlgHomOfPoints`: recognize such maps by their action on points.

## Main results

* `AlgHom.comp_heap_ofConv` and `TauCeti.HeapAlgHom.heap_ofConv_comp`: postcomposition and
  precomposition preserve the heap operation on points.
* `TauCeti.HeapAlgebra.ofHopfAlgebra_heap`, `TauCeti.HeapAlgebra.instHeapPoints_ofHopfAlgebra`:
  the heap of points of a Hopf algebra is the heap of its convolution group.

## References

* A. Huber and S. Müller-Stach, *On the relation between Nori motives and Kontsevich periods*,
  Appendix A.
-/

public section

namespace TauCeti

open Algebra.TensorProduct WithConv
open scoped TensorProduct

universe u v w

/-- A heap algebra: a commutative `R`-algebra with a ternary co-operation `A → A ⊗ (A ⊗ A)` that
satisfies the duals of para-associativity and of the two Mal'cev identities. The zero algebra is
allowed; it is the coordinate algebra of the empty heap. -/
class HeapAlgebra (R : Type u) (A : Type v) [CommSemiring R] [CommSemiring A] [Algebra R A] where
  /-- The ternary co-operation of a heap algebra. -/
  coheap : A →ₐ[R] A ⊗[R] (A ⊗[R] A)
  /-- The dual of para-associativity. -/
  coheap_coassoc :
    ((map (.id R A) (Algebra.TensorProduct.assoc R R R A A (A ⊗[R] A)).toAlgHom).comp
      ((Algebra.TensorProduct.assoc R R R A (A ⊗[R] A) (A ⊗[R] A)).toAlgHom.comp
        (map coheap (.id R (A ⊗[R] A))))).comp coheap =
      (map (.id R A) (map (.id R A) coheap)).comp coheap
  /-- The dual of the left Mal'cev identity `heap x x y = y`. -/
  coheap_self_left :
    (productMap includeLeft (productMap includeLeft includeRight)).comp coheap =
      (includeRight : A →ₐ[R] A ⊗[R] A)
  /-- The dual of the right Mal'cev identity `heap x y y = x`. -/
  coheap_self_right :
    (productMap includeLeft (productMap includeRight includeRight)).comp coheap =
      (includeLeft : A →ₐ[R] A ⊗[R] A)

namespace HeapAlgebra

variable {R : Type u} {A : Type v} {B B' : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [CommSemiring B] [Algebra R B] [CommSemiring B'] [Algebra R B']

section Coassoc

variable (δ : A →ₐ[R] A ⊗[R] (A ⊗[R] A)) (x y z u v : A →ₐ[R] B)

/-- The left side of the coassociativity law, on five points. -/
private theorem productMap_comp_coassoc_left :
    (productMap x (productMap y (productMap z (productMap u v)))).comp
      ((map (.id R A) (Algebra.TensorProduct.assoc R R R A A (A ⊗[R] A)).toAlgHom).comp
        ((Algebra.TensorProduct.assoc R R R A (A ⊗[R] A) (A ⊗[R] A)).toAlgHom.comp
          (map δ (.id R (A ⊗[R] A))))) =
      productMap ((productMap x (productMap y z)).comp δ) (productMap u v) := by
  have h : ((productMap x (productMap y (productMap z (productMap u v)))).comp
      (map (.id R A) (Algebra.TensorProduct.assoc R R R A A (A ⊗[R] A)).toAlgHom)).comp
        (Algebra.TensorProduct.assoc R R R A (A ⊗[R] A) (A ⊗[R] A)).toAlgHom =
      productMap (productMap x (productMap y z)) (productMap u v) := by
    ext <;> simp [Algebra.TensorProduct.one_def]
  rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, h, AlgHom.productMap_comp_map,
    AlgHom.comp_id]

/-- The right side of the coassociativity law, on five points. -/
private theorem productMap_comp_coassoc_right :
    (productMap x (productMap y (productMap z (productMap u v)))).comp
      (map (.id R A) (map (.id R A) δ)) =
      productMap x (productMap y ((productMap z (productMap u v)).comp δ)) := by
  rw [AlgHom.productMap_comp_map, AlgHom.productMap_comp_map, AlgHom.comp_id, AlgHom.comp_id]

/-- Coassociativity gives para-associativity for the operation on points. -/
private theorem productMap_comp_assoc
    (h : ((map (.id R A) (Algebra.TensorProduct.assoc R R R A A (A ⊗[R] A)).toAlgHom).comp
      ((Algebra.TensorProduct.assoc R R R A (A ⊗[R] A) (A ⊗[R] A)).toAlgHom.comp
        (map δ (.id R (A ⊗[R] A))))).comp δ = (map (.id R A) (map (.id R A) δ)).comp δ) :
    (productMap ((productMap x (productMap y z)).comp δ) (productMap u v)).comp δ =
      (productMap x (productMap y ((productMap z (productMap u v)).comp δ))).comp δ := by
  have h' := congrArg (productMap x (productMap y (productMap z (productMap u v)))).comp h
  rw [← productMap_comp_coassoc_left δ x y z u v, ← productMap_comp_coassoc_right δ x y z u v]
  simpa only [AlgHom.comp_assoc] using h'

/-- Para-associativity on points gives coassociativity after a map `e` of the last three factors.
The target is generic, because instance search does not reach a fivefold tensor product. -/
private theorem comp_coassoc_of_points {A : Type v} [CommSemiring A] [Algebra R A]
    (δ : A →ₐ[R] A ⊗[R] (A ⊗[R] A))
    (h_assoc : ∀ {C : Type v} [CommSemiring C] [Algebra R C] (x y z u v : A →ₐ[R] C),
      (productMap ((productMap x (productMap y z)).comp δ) (productMap u v)).comp δ =
        (productMap x (productMap y ((productMap z (productMap u v)).comp δ))).comp δ)
    {T : Type v} [CommSemiring T] [Algebra R T] (e : A ⊗[R] (A ⊗[R] A) →ₐ[R] T) :
    (map (.id R A) (map (.id R A) e)).comp
        (((map (.id R A) (Algebra.TensorProduct.assoc R R R A A (A ⊗[R] A)).toAlgHom).comp
          ((Algebra.TensorProduct.assoc R R R A (A ⊗[R] A) (A ⊗[R] A)).toAlgHom.comp
            (map δ (.id R (A ⊗[R] A))))).comp δ) =
      (map (.id R A) (map (.id R A) e)).comp
        ((map (.id R A) (map (.id R A) δ)).comp δ) := by
  let x : A →ₐ[R] A ⊗[R] (A ⊗[R] T) := includeLeft
  let y : A →ₐ[R] A ⊗[R] (A ⊗[R] T) := includeRight.comp includeLeft
  let j : A ⊗[R] (A ⊗[R] A) →ₐ[R] A ⊗[R] (A ⊗[R] T) :=
    (includeRight.comp includeRight).comp e
  let z : A →ₐ[R] A ⊗[R] (A ⊗[R] T) := j.comp includeLeft
  let u : A →ₐ[R] A ⊗[R] (A ⊗[R] T) := j.comp (includeRight.comp includeLeft)
  let v : A →ₐ[R] A ⊗[R] (A ⊗[R] T) := j.comp (includeRight.comp includeRight)
  have hj : productMap z (productMap u v) = j := by
    ext <;> simp [z, u, v, ← map_mul]
  have he : productMap x (productMap y (productMap z (productMap u v))) =
      map (.id R A) (map (.id R A) e) := by
    rw [hj]
    ext <;> simp [x, y, j]
  have h := h_assoc x y z u v
  rw [← productMap_comp_coassoc_left δ x y z u v, ← productMap_comp_coassoc_right δ x y z u v,
    he] at h
  simpa only [AlgHom.comp_assoc] using h

end Coassoc

section Points

variable [HeapAlgebra R A]

/-- The points of a heap algebra with values in a commutative algebra form a heap. -/
instance instHeapPoints : Heap (WithConv (A →ₐ[R] B)) where
  heap x y z := toConv ((productMap x.ofConv (productMap y.ofConv z.ofConv)).comp (coheap (A := A)))
  heap_assoc x y z u v := by
    simpa only [ofConv_toConv] using congrArg toConv
      (productMap_comp_assoc coheap x.ofConv y.ofConv z.ofConv u.ofConv v.ofConv coheap_coassoc)
  heap_self_left x y := by
    ext a
    have h := DFunLike.congr_fun (congrArg (productMap x.ofConv y.ofConv).comp
      (coheap_self_left (R := R) (A := A))) a
    simpa [← AlgHom.comp_assoc] using h
  heap_self_right x y := by
    ext a
    have h := DFunLike.congr_fun (congrArg (productMap x.ofConv y.ofConv).comp
      (coheap_self_right (R := R) (A := A))) a
    simpa [← AlgHom.comp_assoc] using h

/-- The heap operation on points is the co-operation followed by the product of the points. -/
theorem heap_def (x y z : WithConv (A →ₐ[R] B)) :
    Heap.heap x y z =
      toConv ((productMap x.ofConv (productMap y.ofConv z.ofConv)).comp (coheap (A := A))) :=
  (rfl)

/-- The heap operation on points, on an element of the heap algebra. -/
theorem heap_apply (x y z : WithConv (A →ₐ[R] B)) (a : A) :
    Heap.heap x y z a = productMap x.ofConv (productMap y.ofConv z.ofConv) (coheap (R := R) a) :=
  (rfl)

variable (A) in
/-- An algebra map `B → B'` induces a map of heaps from the `B`-points to the `B'`-points. -/
def compHeapHom (f : B →ₐ[R] B') :
    HeapHom (WithConv (A →ₐ[R] B)) (WithConv (A →ₐ[R] B')) where
  toFun x := toConv (f.comp x.ofConv)
  map_heap' x y z := by simp [heap_def, ← AlgHom.comp_assoc]

@[simp]
theorem compHeapHom_apply (f : B →ₐ[R] B') (x : WithConv (A →ₐ[R] B)) :
    compHeapHom A f x = toConv (f.comp x.ofConv) :=
  (rfl)

/-- Postcomposition distributes over the heap law on the underlying algebra maps. -/
@[simp]
theorem _root_.AlgHom.comp_heap_ofConv (f : B →ₐ[R] B') (x y z : WithConv (A →ₐ[R] B)) :
    f.comp (Heap.heap x y z).ofConv =
      (Heap.heap (toConv (f.comp x.ofConv)) (toConv (f.comp y.ofConv))
        (toConv (f.comp z.ofConv))).ofConv := by
  simpa only [compHeapHom_apply] using congrArg ofConv ((compHeapHom A f).map_heap x y z)

variable (R A B) in
/-- The identity of `B` induces the identity on the `B`-points. -/
@[simp]
theorem compHeapHom_id : compHeapHom A (.id R B) = HeapHom.id (WithConv (A →ₐ[R] B)) :=
  HeapHom.ext fun x ↦ by simp

/-- The maps on points induced by algebra maps respect composition. -/
theorem compHeapHom_comp {B'' : Type*} [CommSemiring B''] [Algebra R B'']
    (g : B' →ₐ[R] B'') (f : B →ₐ[R] B') :
    compHeapHom A (g.comp f) = (compHeapHom A g).comp (compHeapHom A f) :=
  HeapHom.ext fun x ↦ by simp [AlgHom.comp_assoc]

/-- The co-operation is the heap operation on the three universal points of `A ⊗ (A ⊗ A)`. -/
theorem toConv_coheap : toConv (coheap (R := R) (A := A)) =
    Heap.heap (toConv includeLeft) (toConv (includeRight.comp includeLeft))
      (toConv (includeRight.comp includeRight)) := by
  rw [heap_def]
  congr 1
  convert (AlgHom.id_comp _).symm using 2
  ext <;> simp

end Points

/-- **Heap algebras from their points.** An algebra map `δ : A → A ⊗ (A ⊗ A)` is the co-operation
of a heap algebra when the operation that it defines on the points with values in each commutative
`R`-algebra satisfies the heap axioms. It is enough to test algebras in the universe of `A`. -/
@[implicit_reducible]
def ofPoints (δ : A →ₐ[R] A ⊗[R] (A ⊗[R] A))
    (h_assoc : ∀ {C : Type v} [CommSemiring C] [Algebra R C] (x y z u v : A →ₐ[R] C),
      (productMap ((productMap x (productMap y z)).comp δ) (productMap u v)).comp δ =
        (productMap x (productMap y ((productMap z (productMap u v)).comp δ))).comp δ)
    (h_left : ∀ {C : Type v} [CommSemiring C] [Algebra R C] (x y : A →ₐ[R] C),
      (productMap x (productMap x y)).comp δ = y)
    (h_right : ∀ {C : Type v} [CommSemiring C] [Algebra R C] (x y : A →ₐ[R] C),
      (productMap x (productMap y y)).comp δ = x) :
    HeapAlgebra R A where
  coheap := δ
  coheap_coassoc := by
    simpa using comp_coassoc_of_points δ h_assoc (.id R (A ⊗[R] (A ⊗[R] A)))
  coheap_self_left := h_left _ _
  coheap_self_right := h_right _ _

/-- The co-operation of `ofPoints δ` is `δ`. -/
@[simp]
theorem ofPoints_coheap (δ : A →ₐ[R] A ⊗[R] (A ⊗[R] A)) (h_assoc) (h_left) (h_right) :
    (ofPoints δ h_assoc h_left h_right).coheap = δ :=
  (rfl)

section Hopf

variable (R) (H : Type v) [CommSemiring H] [HopfAlgebra R H]

/-- The co-operation of a Hopf algebra: the product `x * y⁻¹ * z` of the three universal points. -/
noncomputable def hopfCoheap : H →ₐ[R] H ⊗[R] (H ⊗[R] H) :=
  (toConv (includeLeft : H →ₐ[R] H ⊗[R] (H ⊗[R] H)) *
    (toConv (includeRight.comp includeLeft))⁻¹ * toConv (includeRight.comp includeRight)).ofConv

/-- The co-operation of a Hopf algebra is the product `x * y⁻¹ * z` of the universal points. -/
theorem hopfCoheap_def : hopfCoheap R H =
    (toConv (includeLeft : H →ₐ[R] H ⊗[R] (H ⊗[R] H)) *
      (toConv (includeRight.comp includeLeft))⁻¹ *
        toConv (includeRight.comp includeRight)).ofConv :=
  (rfl)

variable {R H}

/-- The co-operation of a Hopf algebra, evaluated at three points, is their product `x * y⁻¹ * z`
in the convolution group. -/
theorem productMap_comp_hopfCoheap (x y z : H →ₐ[R] B) :
    (productMap x (productMap y z)).comp (hopfCoheap R H) =
      (toConv x * (toConv y)⁻¹ * toConv z).ofConv := by
  have h (a : WithConv (H →ₐ[R] H ⊗[R] (H ⊗[R] H))) :
      (productMap x (productMap y z)).comp a.ofConv =
        (AlgHom.mapValue (productMap x (productMap y z)) a).ofConv := by
    rw [AlgHom.mapValue_apply, ofConv_toConv]
  have hinv (a : WithConv (H →ₐ[R] H ⊗[R] (H ⊗[R] H))) :
      AlgHom.mapValue (productMap x (productMap y z)) a⁻¹ =
        (AlgHom.mapValue (productMap x (productMap y z)) a)⁻¹ :=
    map_inv _ a
  rw [hopfCoheap_def, h, map_mul, map_mul, hinv]
  simp [AlgHom.mapValue_apply, ← AlgHom.comp_assoc]

variable (R H)

/-- The heap algebra of a commutative Hopf algebra. This is not an instance, as for the heap of a
group; it is reducible, so that it can serve as a local instance. -/
noncomputable abbrev ofHopfAlgebra : HeapAlgebra R H :=
  ofPoints (hopfCoheap R H)
    (fun x y z u v ↦ by simp only [productMap_comp_hopfCoheap, toConv_ofConv, mul_assoc])
    (fun x y ↦ by
      rw [productMap_comp_hopfCoheap, mul_inv_cancel, one_mul, ofConv_toConv])
    (fun x y ↦ by
      rw [productMap_comp_hopfCoheap, mul_assoc, inv_mul_cancel, mul_one, ofConv_toConv])

/-- The co-operation of the heap algebra of a Hopf algebra is `hopfCoheap`. -/
theorem ofHopfAlgebra_coheap : (ofHopfAlgebra R H).coheap = hopfCoheap R H :=
  ofPoints_coheap _ _ _ _

variable {R H}

/-- The heap operation on the points of a Hopf algebra is `x * y⁻¹ * z` in its convolution
group. -/
theorem ofHopfAlgebra_heap (x y z : WithConv (H →ₐ[R] B)) :
    letI := ofHopfAlgebra R H
    Heap.heap x y z = x * y⁻¹ * z := by
  refine (letI := ofHopfAlgebra R H; heap_def x y z).trans ?_
  rw [ofHopfAlgebra_coheap, productMap_comp_hopfCoheap]

variable (R H B) in
/-- The heap of points of a Hopf algebra is the heap of its convolution group. -/
theorem instHeapPoints_ofHopfAlgebra :
    letI := ofHopfAlgebra R H
    (instHeapPoints : Heap (WithConv (H →ₐ[R] B))) = Heap.ofGroup (WithConv (H →ₐ[R] B)) :=
  Heap.ext (funext fun x ↦ funext fun y ↦ funext fun z ↦
    (ofHopfAlgebra_heap x y z).trans (Heap.ofGroup_heap x y z).symm)

end Hopf

end HeapAlgebra

/-- A map of heap algebras: an algebra map that respects the ternary co-operations. -/
structure HeapAlgHom (R : Type u) (A : Type v) (A' : Type w) [CommSemiring R] [CommSemiring A]
    [Algebra R A] [HeapAlgebra R A] [CommSemiring A'] [Algebra R A'] [HeapAlgebra R A']
    extends A →ₐ[R] A' where
  /-- The algebra map respects the co-operations. -/
  map_comp_coheap : (map toAlgHom (map toAlgHom toAlgHom)).comp HeapAlgebra.coheap =
    HeapAlgebra.coheap.comp toAlgHom

namespace HeapAlgHom

variable {R : Type u} {A : Type v} {A' : Type w} {A'' : Type*} {B : Type*} [CommSemiring R]
  [CommSemiring A] [Algebra R A] [HeapAlgebra R A]
  [CommSemiring A'] [Algebra R A'] [HeapAlgebra R A']
  [CommSemiring A''] [Algebra R A''] [HeapAlgebra R A'']
  [CommSemiring B] [Algebra R B]

@[ext]
theorem ext {f g : HeapAlgHom R A A'} (h : f.toAlgHom = g.toAlgHom) : f = g := by
  cases f; cases g; congr

instance : FunLike (HeapAlgHom R A A') A A' where
  coe f := f.toAlgHom
  coe_injective _ _ h := ext (DFunLike.coe_injective h)

instance : AlgHomClass (HeapAlgHom R A A') R A A' where
  map_mul f := map_mul f.toAlgHom
  map_one f := map_one f.toAlgHom
  map_add f := map_add f.toAlgHom
  map_zero f := map_zero f.toAlgHom
  commutes f := f.toAlgHom.commutes

@[simp]
theorem coe_toAlgHom (f : HeapAlgHom R A A') : ⇑f.toAlgHom = f :=
  (rfl)

/-- A map of heap algebras respects the co-operations, on an element. -/
@[simp]
theorem map_coheap (f : HeapAlgHom R A A') (a : A) :
    map f.toAlgHom (map f.toAlgHom f.toAlgHom) (HeapAlgebra.coheap (R := R) a) =
      HeapAlgebra.coheap (R := R) (f a) :=
  DFunLike.congr_fun f.map_comp_coheap a

variable (R A) in
/-- The identity map of a heap algebra. -/
protected def id : HeapAlgHom R A A where
  toAlgHom := .id R A
  map_comp_coheap := by simp

@[simp]
theorem id_toAlgHom : (HeapAlgHom.id R A).toAlgHom = .id R A :=
  (rfl)

@[simp]
theorem coe_id : ⇑(HeapAlgHom.id R A) = id :=
  (rfl)

/-- The composite of two maps of heap algebras. -/
def comp (g : HeapAlgHom R A' A'') (f : HeapAlgHom R A A') : HeapAlgHom R A A'' where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  map_comp_coheap := by
    rw [map_comp, map_comp, AlgHom.comp_assoc, f.map_comp_coheap, ← AlgHom.comp_assoc,
      g.map_comp_coheap, AlgHom.comp_assoc]

@[simp]
theorem comp_toAlgHom (g : HeapAlgHom R A' A'') (f : HeapAlgHom R A A') :
    (g.comp f).toAlgHom = g.toAlgHom.comp f.toAlgHom :=
  (rfl)

@[simp]
theorem coe_comp (g : HeapAlgHom R A' A'') (f : HeapAlgHom R A A') : ⇑(g.comp f) = g ∘ f :=
  (rfl)

@[simp]
theorem id_comp (f : HeapAlgHom R A A') : (HeapAlgHom.id R A').comp f = f :=
  ext (AlgHom.id_comp f.toAlgHom)

@[simp]
theorem comp_id (f : HeapAlgHom R A A') : f.comp (HeapAlgHom.id R A) = f :=
  ext (AlgHom.comp_id f.toAlgHom)

variable (B) in
/-- A map of heap algebras `A → A'` induces, by composition, a map of heaps from the points of
`A'` to the points of `A`. -/
def pointsHeapHom (f : HeapAlgHom R A A') :
    HeapHom (WithConv (A' →ₐ[R] B)) (WithConv (A →ₐ[R] B)) where
  toFun x := toConv (x.ofConv.comp f.toAlgHom)
  map_heap' x y z := by
    rw [HeapAlgebra.heap_def, HeapAlgebra.heap_def, ofConv_toConv, AlgHom.comp_assoc,
      ← f.map_comp_coheap, ← AlgHom.comp_assoc]
    congr 2
    ext <;> simp

@[simp]
theorem pointsHeapHom_apply (f : HeapAlgHom R A A') (x : WithConv (A' →ₐ[R] B)) :
    f.pointsHeapHom B x = toConv (x.ofConv.comp f.toAlgHom) :=
  (rfl)

/-- Precomposition by a heap algebra map distributes over the heap law on points. -/
@[simp]
theorem heap_ofConv_comp (f : HeapAlgHom R A A') (x y z : WithConv (A' →ₐ[R] B)) :
    (Heap.heap x y z).ofConv.comp f.toAlgHom =
      (Heap.heap (toConv (x.ofConv.comp f.toAlgHom)) (toConv (y.ofConv.comp f.toAlgHom))
        (toConv (z.ofConv.comp f.toAlgHom))).ofConv := by
  simpa only [pointsHeapHom_apply] using congrArg ofConv ((f.pointsHeapHom B).map_heap x y z)

variable (R A B) in
/-- The identity of a heap algebra induces the identity on points. -/
@[simp]
theorem pointsHeapHom_id :
    (HeapAlgHom.id R A).pointsHeapHom B = HeapHom.id (WithConv (A →ₐ[R] B)) :=
  HeapHom.ext fun x ↦ by simp

/-- The maps on points induced by maps of heap algebras respect composition, in the opposite
order. -/
theorem pointsHeapHom_comp (g : HeapAlgHom R A' A'') (f : HeapAlgHom R A A') :
    (g.comp f).pointsHeapHom B = (f.pointsHeapHom B).comp (g.pointsHeapHom B) :=
  HeapHom.ext fun x ↦ by simp [AlgHom.comp_assoc]

/-- The map on points induced by a map of heap algebras is natural in the value algebra. -/
theorem compHeapHom_comp_pointsHeapHom {B' : Type*} [CommSemiring B'] [Algebra R B']
    (h : B →ₐ[R] B') (f : HeapAlgHom R A A') :
    (HeapAlgebra.compHeapHom A h).comp (f.pointsHeapHom B) =
      (f.pointsHeapHom B').comp (HeapAlgebra.compHeapHom A' h) :=
  HeapHom.ext fun x ↦ by simp [AlgHom.comp_assoc]

/-- An algebra map is a map of heap algebras if precomposition preserves the heap
operation on points. It suffices to test value algebras in the universe of the target. -/
def _root_.AlgHom.toHeapAlgHomOfPoints (f : A →ₐ[R] A')
    (h : ∀ {C : Type w} [CommSemiring C] [Algebra R C] (x y z : WithConv (A' →ₐ[R] C)),
      (Heap.heap x y z).ofConv.comp f =
        (Heap.heap (toConv (x.ofConv.comp f)) (toConv (y.ofConv.comp f))
          (toConv (z.ofConv.comp f))).ofConv) : HeapAlgHom R A A' where
  toAlgHom := f
  map_comp_coheap := by
    have hu := h (toConv (includeLeft : A' →ₐ[R] A' ⊗[R] (A' ⊗[R] A')))
      (toConv (includeRight.comp includeLeft)) (toConv (includeRight.comp includeRight))
    rw [← HeapAlgebra.toConv_coheap, HeapAlgebra.heap_def] at hu
    rw [hu]
    congr 1
    ext <;> simp

@[simp]
theorem _root_.AlgHom.toHeapAlgHomOfPoints_toAlgHom (f : A →ₐ[R] A') (h) :
    (AlgHom.toHeapAlgHomOfPoints f h).toAlgHom = f :=
  (rfl)

@[simp]
theorem _root_.AlgHom.toHeapAlgHomOfPoints_apply (f : A →ₐ[R] A') (h) (a : A) :
    AlgHom.toHeapAlgHomOfPoints f h a = f a :=
  (rfl)

end HeapAlgHom

end TauCeti
