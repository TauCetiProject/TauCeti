/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import TauCeti.Algebra.Heap.Basic

/-!
# Heap algebras

A heap algebra over `R` is a commutative `R`-algebra `A` with an algebra map
`A → A ⊗ (A ⊗ A)`, the ternary co-operation, which satisfies the duals of the heap axioms. It is
the coordinate algebra of an affine heap over `R`: for each commutative `R`-algebra `B` the
`B`-points of `A` form a heap. A Hopf algebra is a heap algebra with a chosen point, the counit,
and its points have the heap operation `x * y⁻¹ * z` for the convolution product.

A heap algebra has no counit, so it need not have a point with values in `R`. This makes it the
coordinate algebra of a torsor without a chosen point.

The points are written in `WithConv (A →ₐ[R] B)`, as in Mathlib's convolution monoid of the
points of a bialgebra.

## Main definitions

* `TauCeti.HeapAlgebra R A`: the ternary co-operation `HeapAlgebra.coheap R A` with its axioms.
* The heap structure on `WithConv (A →ₐ[R] B)`.
* `TauCeti.HeapAlgebra.compHeapHom`: an algebra map `B → B'` gives a map of heaps on points.
* `TauCeti.HeapAlgebra.ofPoints`: a co-operation whose operation on points satisfies the heap
  axioms defines a heap algebra.
* `TauCeti.HeapAlgebra.hopfCoheap`: the ternary co-operation of a commutative Hopf algebra.
* `TauCeti.HeapAlgebra.ofHopfAlgebra`: the heap algebra of a commutative Hopf algebra.
* `TauCeti.HeapAlgHom`: algebra maps that respect the co-operations.

## Main results

* `TauCeti.HeapAlgebra.ofHopfAlgebra_heap`: the heap of points of a Hopf algebra is the heap of
  its convolution monoid.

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

private theorem productMap_comp_map {A₁ A₂ A₃ A₄ : Type*} [Semiring A₁] [Algebra R A₁]
    [Semiring A₂] [Algebra R A₂] [Semiring A₃] [Algebra R A₃] [Semiring A₄] [Algebra R A₄]
    (f : A₁ →ₐ[R] B) (g : A₂ →ₐ[R] B) (h : A₃ →ₐ[R] A₁) (k : A₄ →ₐ[R] A₂) :
    (productMap f g).comp (map h k) = productMap (f.comp h) (g.comp k) := by
  ext <;> simp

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
  rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, h, productMap_comp_map, AlgHom.comp_id]

/-- The right side of the coassociativity law, on five points. -/
private theorem productMap_comp_coassoc_right :
    (productMap x (productMap y (productMap z (productMap u v)))).comp
      (map (.id R A) (map (.id R A) δ)) =
      productMap x (productMap y ((productMap z (productMap u v)).comp δ)) := by
  rw [productMap_comp_map, productMap_comp_map, AlgHom.comp_id, AlgHom.comp_id]

/-- Coassociativity gives para-associativity for the operation on points. -/
private theorem productMap_comp_assoc
    (h : ((map (.id R A) (Algebra.TensorProduct.assoc R R R A A (A ⊗[R] A)).toAlgHom).comp
      ((Algebra.TensorProduct.assoc R R R A (A ⊗[R] A) (A ⊗[R] A)).toAlgHom.comp
        (map δ (.id R (A ⊗[R] A))))).comp δ = (map (.id R A) (map (.id R A) δ)).comp δ) :
    (productMap ((productMap x (productMap y z)).comp δ) (productMap u v)).comp δ =
      (productMap x (productMap y ((productMap z (productMap u v)).comp δ))).comp δ := by
  have h' := congrArg (productMap x (productMap y (productMap z (productMap u v)))).comp h
  rw [← productMap_comp_coassoc_left δ x y z u v, ← productMap_comp_coassoc_right δ x y z u v]
  exact h'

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
  exact h

end Coassoc

section Points

variable [HeapAlgebra R A]

/-- The points of a heap algebra with values in a commutative algebra form a heap. -/
instance : Heap (WithConv (A →ₐ[R] B)) where
  heap x y z := toConv ((productMap x.ofConv (productMap y.ofConv z.ofConv)).comp (coheap (A := A)))
  heap_assoc x y z u v := by
    exact WithConv.ext <|
      productMap_comp_assoc coheap x.ofConv y.ofConv z.ofConv u.ofConv v.ofConv coheap_coassoc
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

section Hopf

variable (R) (H : Type v) [CommSemiring H] [HopfAlgebra R H]

/-- The co-operation of a Hopf algebra: the product `x * y⁻¹ * z` of the three universal points. -/
noncomputable def hopfCoheap : H →ₐ[R] H ⊗[R] (H ⊗[R] H) :=
  (toConv (includeLeft : H →ₐ[R] H ⊗[R] (H ⊗[R] H)) *
    toConv ((includeRight.comp includeLeft).comp (HopfAlgebra.antipodeAlgHom R H)) *
    toConv (includeRight.comp includeRight)).ofConv

variable {R H}

private theorem toConv_mul_antipode (x : H →ₐ[R] B) :
    toConv x * toConv (x.comp (HopfAlgebra.antipodeAlgHom R H)) = 1 := by
  have h := AlgHom.comp_convMul_distrib x (toConv (.id R H))
    (toConv (HopfAlgebra.antipodeAlgHom R H))
  rw [AlgHom.id_antipode_cancel] at h
  refine WithConv.ext (Eq.trans h.symm ?_)
  ext a
  simp [AlgHom.convOne_def]

private theorem antipode_mul_toConv (x : H →ₐ[R] B) :
    toConv (x.comp (HopfAlgebra.antipodeAlgHom R H)) * toConv x = 1 := by
  have h := AlgHom.comp_convMul_distrib x (toConv (HopfAlgebra.antipodeAlgHom R H))
    (toConv (.id R H))
  rw [AlgHom.antipode_id_cancel] at h
  refine WithConv.ext (Eq.trans h.symm ?_)
  ext a
  simp [AlgHom.convOne_def]

private theorem productMap_comp_hopfCoheap (x y z : H →ₐ[R] B) :
    (productMap x (productMap y z)).comp (hopfCoheap R H) =
      (toConv x * toConv (y.comp (HopfAlgebra.antipodeAlgHom R H)) * toConv z).ofConv := by
  rw [hopfCoheap, AlgHom.comp_convMul_distrib, AlgHom.comp_convMul_distrib]
  simp [← AlgHom.comp_assoc]

variable (R H)

/-- The heap algebra of a commutative Hopf algebra. This is not an instance, as for the heap of a
group; it is reducible, so that it can serve as a local instance. -/
noncomputable abbrev ofHopfAlgebra : HeapAlgebra R H :=
  ofPoints (hopfCoheap R H)
    (fun x y z u v ↦ by simp only [productMap_comp_hopfCoheap, toConv_ofConv, mul_assoc])
    (fun x y ↦ by
      rw [productMap_comp_hopfCoheap, toConv_mul_antipode, one_mul])
    (fun x y ↦ by
      rw [productMap_comp_hopfCoheap, mul_assoc, antipode_mul_toConv, mul_one])

/-- The heap of points of a Hopf algebra is the heap `x * y⁻¹ * z` of its convolution monoid, where
`y⁻¹` is the composite of `y` with the antipode. -/
theorem ofHopfAlgebra_heap (x y z : WithConv (H →ₐ[R] B)) :
    letI := ofHopfAlgebra R H
    Heap.heap x y z =
      x * toConv (y.ofConv.comp (HopfAlgebra.antipodeAlgHom R H)) * z :=
  WithConv.ext (productMap_comp_hopfCoheap x.ofConv y.ofConv z.ofConv)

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

variable (R A) in
/-- The identity map of a heap algebra. -/
protected def id : HeapAlgHom R A A where
  toAlgHom := .id R A
  map_comp_coheap := by simp

@[simp]
theorem id_toAlgHom : (HeapAlgHom.id R A).toAlgHom = .id R A :=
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

end HeapAlgHom

end TauCeti
