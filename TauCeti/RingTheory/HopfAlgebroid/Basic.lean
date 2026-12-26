/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid
public import TauCeti.RingTheory.TensorProduct.AlgHomPushout

/-!
# Commutative Hopf algebroids

A groupoid scheme that acts on an affine scheme `S = Spec B` over `k`, with affine scheme of arrows
`Spec L`, is the same as a commutative Hopf algebroid `(B, L)` over `k`. The source, the target, the
identities, the composition and the inverse of the groupoid are homomorphisms of `k`-algebras: two
maps `B → L`, the counit `L → B`, the comultiplication `L → L ⊗_B L` and the antipode `L → L`. In
`L ⊗_B L`, the left factor is a `B`-algebra through the target and the right factor through the
source, because its spectrum is the scheme of composable pairs. So the tensor product is
`AlgHom.Pushout target source`.

The `R`-points of the groupoid, for a commutative `k`-algebra `R`, form a groupoid with objects
`S(R)`, and a homomorphism `R → R'` defines a functor.

The example is the groupoid `S × S`, with exactly one arrow between two points. Its ring is
`B ⊗_k B`, and its representations are the modules with a descent datum along `k → B`.

## Main definitions

* `TauCeti.CommHopfAlgebroid`: a commutative Hopf algebroid.
* `TauCeti.CommHopfAlgebroid.mul`: the composite of two composable points.
* `TauCeti.CommHopfAlgebroid.Points`: the groupoid of `R`-points.
* `TauCeti.CommHopfAlgebroid.mapPoints`: the functor that `R → R'` defines.
* `TauCeti.CommHopfAlgebroid.codiscrete`: the Hopf algebroid `(B, B ⊗_k B)` of `S × S`.

## References

* P. Deligne, *Catégories tannakiennes*, The Grothendieck Festschrift II (1990), 1.6 and 1.14.
* D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, Appendix A1.1.
-/

public section

noncomputable section

open AlgHom (Pushout)
open CategoryTheory
open scoped TensorProduct

namespace TauCeti

/-- A **commutative Hopf algebroid** `(B, L)` over `k`: the rings of functions of a groupoid of
affine `k`-schemes with objects `Spec B` and arrows `Spec L`. The first factor of a composable pair
is the first arrow, so that its target is the source of the second one. -/
structure CommHopfAlgebroid (k B L : Type*) [CommRing k] [CommRing B] [CommRing L] [Algebra k B]
    [Algebra k L] where
  /-- The source of an arrow, on functions. -/
  source : B →ₐ[k] L
  /-- The target of an arrow, on functions. -/
  target : B →ₐ[k] L
  /-- The identity arrows, on functions. -/
  counit : L →ₐ[k] B
  /-- The composition of arrows, on functions. -/
  comul : L →ₐ[k] Pushout target source
  /-- The inverse of an arrow, on functions. -/
  antipode : L →ₐ[k] L
  counit_comp_source : counit.comp source = .id k B
  counit_comp_target : counit.comp target = .id k B
  comul_comp_source : comul.comp source = (Pushout.inl target source).comp source
  comul_comp_target : comul.comp target = (Pushout.inr target source).comp target
  antipode_comp_source : antipode.comp source = target
  antipode_comp_target : antipode.comp target = source
  /-- An identity on the left of an arrow. -/
  lift_counit_id_comp_comul :
    (Pushout.lift (source.comp counit) (.id k L) (by
      rw [AlgHom.comp_assoc, counit_comp_target, AlgHom.comp_id, AlgHom.id_comp])).comp comul =
        .id k L
  /-- An identity on the right of an arrow. -/
  lift_id_counit_comp_comul :
    (Pushout.lift (.id k L) (target.comp counit) (by
      rw [AlgHom.comp_assoc, counit_comp_source, AlgHom.comp_id, AlgHom.id_comp])).comp comul =
        .id k L
  /-- The composition is associative. Both sides are homomorphisms to the ring of functions on the
  composable triples. -/
  coassoc :
    (Pushout.lift ((Pushout.inl ((Pushout.inr target source).comp target) source).comp comul)
      (Pushout.inr ((Pushout.inr target source).comp target) source) (by
        rw [AlgHom.comp_assoc, comul_comp_target, Pushout.inl_comp])).comp comul =
    (Pushout.lift
      ((Pushout.inl ((Pushout.inr target source).comp target) source).comp
        (Pushout.inl target source))
      ((Pushout.lift
        ((Pushout.inl ((Pushout.inr target source).comp target) source).comp
          (Pushout.inr target source))
        (Pushout.inr ((Pushout.inr target source).comp target) source) (by
          rw [AlgHom.comp_assoc, Pushout.inl_comp])).comp comul) (by
        rw [AlgHom.comp_assoc, AlgHom.comp_assoc, comul_comp_source, ← AlgHom.comp_assoc _ _ source,
          Pushout.lift_comp_inl, Pushout.inl_comp, AlgHom.comp_assoc])).comp comul
  /-- An arrow followed by its inverse. -/
  lift_id_antipode_comp_comul :
    (Pushout.lift (.id k L) antipode (by
      rw [antipode_comp_source, AlgHom.id_comp])).comp comul = source.comp counit
  /-- The inverse of an arrow followed by the arrow. -/
  lift_antipode_id_comp_comul :
    (Pushout.lift antipode (.id k L) (by
      rw [antipode_comp_target, AlgHom.id_comp])).comp comul = target.comp counit

namespace CommHopfAlgebroid

variable {k B L R S : Type*} [CommRing k] [CommRing B] [CommRing L] [CommRing R] [CommRing S]
  [Algebra k B] [Algebra k L] [Algebra k R] [Algebra k S] (H : CommHopfAlgebroid k B L)

/-- The composite of two points of the scheme of arrows, if the target of the first one is the
source of the second one. -/
def mul (g h : L →ₐ[k] R) (hgh : g.comp H.target = h.comp H.source) : L →ₐ[k] R :=
  (Pushout.lift g h hgh).comp H.comul

/-- A homomorphism `R → S` commutes with the composition of points. -/
theorem comp_mul (φ : R →ₐ[k] S) (g h : L →ₐ[k] R) (hgh : g.comp H.target = h.comp H.source) :
    φ.comp (H.mul g h hgh) = H.mul (φ.comp g) (φ.comp h)
      (by rw [AlgHom.comp_assoc, hgh, AlgHom.comp_assoc]) := by
  rw [mul, ← AlgHom.comp_assoc, Pushout.comp_lift, mul]

/-- The source of a composite is the source of the first arrow. -/
@[simp]
theorem mul_comp_source (g h : L →ₐ[k] R) (hgh : g.comp H.target = h.comp H.source) :
    (H.mul g h hgh).comp H.source = g.comp H.source := by
  rw [mul, AlgHom.comp_assoc, H.comul_comp_source, ← AlgHom.comp_assoc, Pushout.lift_comp_inl]

/-- The target of a composite is the target of the second arrow. -/
@[simp]
theorem mul_comp_target (g h : L →ₐ[k] R) (hgh : g.comp H.target = h.comp H.source) :
    (H.mul g h hgh).comp H.target = h.comp H.target := by
  rw [mul, AlgHom.comp_assoc, H.comul_comp_target, ← AlgHom.comp_assoc, Pushout.lift_comp_inr]

/-- The composition of points is associative. -/
theorem mul_assoc (g h l : L →ₐ[k] R) (hgh : g.comp H.target = h.comp H.source)
    (hhl : h.comp H.target = l.comp H.source) :
    H.mul (H.mul g h hgh) l (by rw [mul_comp_target, hhl]) =
      H.mul g (H.mul h l hhl) (by rw [mul_comp_source, hgh]) := by
  -- the homomorphism from the ring of composable triples that `g`, `h` and `l` define
  let φ := Pushout.lift (f := (Pushout.inr H.target H.source).comp H.target) (g := H.source)
    (Pushout.lift g h hgh) l (by rw [← AlgHom.comp_assoc, Pushout.lift_comp_inr, hhl])
  have key := congrArg φ.comp H.coassoc
  simpa only [mul, ← AlgHom.comp_assoc, Pushout.comp_lift, φ, Pushout.lift_comp_inl,
    Pushout.lift_comp_inr] using key

/-- The `R`-points of the scheme of objects `Spec B`, as the objects of a groupoid. -/
structure Points (H : CommHopfAlgebroid k B L) (R : Type*) [CommRing R] [Algebra k R] where
  /-- The homomorphism that a point is. -/
  toAlgHom : B →ₐ[k] R

/-- The arrows between two points: the points of `Spec L` with this source and target. -/
@[ext]
structure Points.Hom {H : CommHopfAlgebroid k B L} (x y : H.Points R) where
  /-- The homomorphism that an arrow is. -/
  toAlgHom : L →ₐ[k] R
  comp_source : toAlgHom.comp H.source = x.toAlgHom
  comp_target : toAlgHom.comp H.target = y.toAlgHom

/-- **The groupoid of `R`-points** of a commutative Hopf algebroid. -/
instance : Groupoid (H.Points R) where
  Hom := Points.Hom
  id x := ⟨x.toAlgHom.comp H.counit,
    by rw [AlgHom.comp_assoc, H.counit_comp_source, AlgHom.comp_id],
    by rw [AlgHom.comp_assoc, H.counit_comp_target, AlgHom.comp_id]⟩
  comp g h := ⟨H.mul g.toAlgHom h.toAlgHom (g.comp_target.trans h.comp_source.symm),
    by rw [mul_comp_source, g.comp_source], by rw [mul_comp_target, h.comp_target]⟩
  inv g := ⟨g.toAlgHom.comp H.antipode,
    by rw [AlgHom.comp_assoc, H.antipode_comp_source, g.comp_target],
    by rw [AlgHom.comp_assoc, H.antipode_comp_target, g.comp_source]⟩
  id_comp g := Points.Hom.ext <| by
    have h := congrArg g.toAlgHom.comp H.lift_counit_id_comp_comul
    simpa only [mul, ← AlgHom.comp_assoc, Pushout.comp_lift, AlgHom.comp_id, g.comp_source] using h
  comp_id g := Points.Hom.ext <| by
    have h := congrArg g.toAlgHom.comp H.lift_id_counit_comp_comul
    simpa only [mul, ← AlgHom.comp_assoc, Pushout.comp_lift, AlgHom.comp_id, g.comp_target] using h
  assoc g h l := Points.Hom.ext (H.mul_assoc _ _ _ _ _)
  inv_comp g := Points.Hom.ext <| by
    have h := congrArg g.toAlgHom.comp H.lift_antipode_id_comp_comul
    simpa only [mul, ← AlgHom.comp_assoc, Pushout.comp_lift, AlgHom.comp_id, g.comp_target] using h
  comp_inv g := Points.Hom.ext <| by
    have h := congrArg g.toAlgHom.comp H.lift_id_antipode_comp_comul
    simpa only [mul, ← AlgHom.comp_assoc, Pushout.comp_lift, AlgHom.comp_id, g.comp_source] using h

@[simp]
theorem Points.id_toAlgHom (x : H.Points R) :
    Points.Hom.toAlgHom (𝟙 x) = x.toAlgHom.comp H.counit :=
  (rfl)

@[simp]
theorem Points.comp_toAlgHom {x y z : H.Points R} (g : x ⟶ y) (h : y ⟶ z) :
    Points.Hom.toAlgHom (g ≫ h) =
      H.mul g.toAlgHom h.toAlgHom (g.comp_target.trans h.comp_source.symm) :=
  (rfl)

/-- The functor between the groupoids of points that a homomorphism `R → S` defines. -/
def mapPoints (φ : R →ₐ[k] S) : H.Points R ⥤ H.Points S where
  obj x := ⟨φ.comp x.toAlgHom⟩
  map g := ⟨φ.comp g.toAlgHom, by rw [AlgHom.comp_assoc, g.comp_source],
    by rw [AlgHom.comp_assoc, g.comp_target]⟩
  map_id x := Points.Hom.ext (AlgHom.comp_assoc _ _ _).symm
  map_comp g h := Points.Hom.ext (H.comp_mul φ _ _ _)

@[simp]
theorem mapPoints_obj_toAlgHom (φ : R →ₐ[k] S) (x : H.Points R) :
    ((H.mapPoints φ).obj x).toAlgHom = φ.comp x.toAlgHom :=
  (rfl)

@[simp]
theorem mapPoints_map_toAlgHom (φ : R →ₐ[k] S) {x y : H.Points R} (g : x ⟶ y) :
    Points.Hom.toAlgHom ((H.mapPoints φ).map g) = φ.comp (Points.Hom.toAlgHom g) :=
  (rfl)

section Codiscrete

open Algebra.TensorProduct (includeLeft includeRight)

variable (k B)

/-- **The groupoid `S × S`** for `S = Spec B`, with one arrow between two points: the Hopf algebroid
`(B, B ⊗_k B)`. Its comultiplication sends `a ⊗ b` to `(a ⊗ 1) ⊗ (1 ⊗ b)`. -/
def codiscrete : CommHopfAlgebroid k B (B ⊗[k] B) where
  source := includeLeft
  target := includeRight
  counit := Algebra.TensorProduct.lmul' k
  comul := Algebra.TensorProduct.lift ((Pushout.inl _ _).comp includeLeft)
    ((Pushout.inr _ _).comp includeRight) fun _ _ ↦ .all _ _
  antipode := (Algebra.TensorProduct.comm k B B).toAlgHom
  counit_comp_source := by ext; simp
  counit_comp_target := by ext; simp
  comul_comp_source := by ext; simp
  comul_comp_target := by ext; simp
  antipode_comp_source := by ext; simp
  antipode_comp_target := by ext; simp
  lift_counit_id_comp_comul := by
    apply Algebra.TensorProduct.ext <;> ext a <;> simp
  lift_id_counit_comp_comul := by
    apply Algebra.TensorProduct.ext <;> ext a <;> simp
  coassoc := by
    apply Algebra.TensorProduct.ext <;> ext a <;> simp [_root_.mul_assoc]
  lift_id_antipode_comp_comul := by
    apply Algebra.TensorProduct.ext <;> ext a <;> simp
  lift_antipode_id_comp_comul := by
    apply Algebra.TensorProduct.ext <;> ext a <;> simp

@[simp]
theorem codiscrete_source : (codiscrete k B).source = includeLeft := (rfl)

@[simp]
theorem codiscrete_target : (codiscrete k B).target = includeRight := (rfl)

@[simp]
theorem codiscrete_counit : (codiscrete k B).counit = Algebra.TensorProduct.lmul' k := (rfl)

@[simp]
theorem codiscrete_antipode :
    (codiscrete k B).antipode = (Algebra.TensorProduct.comm k B B).toAlgHom := (rfl)

/-- Between two points of `S × S` there is exactly one arrow. -/
instance (x y : (codiscrete k B).Points R) : Unique (x ⟶ y) where
  default := ⟨Algebra.TensorProduct.lift x.toAlgHom y.toAlgHom fun _ _ ↦ .all _ _,
    by ext; simp, by ext; simp⟩
  uniq g := Points.Hom.ext <| Algebra.TensorProduct.ext
    (by have h := g.comp_source; rw [codiscrete_source] at h; rw [h]; ext; simp)
    (by have h := g.comp_target; rw [codiscrete_target] at h; ext a; simp [← h])

end Codiscrete

end CommHopfAlgebroid

end TauCeti
