/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.CategoryTheory.Sites.GroupoidObject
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

The points of the groupoid scheme form a groupoid object in presheaves of sets on the opposite of
the category of commutative `k`-algebras, `CommHopfAlgebroid.toGroupoidObject`. So the groupoid of
`R`-points, with objects `S(R)`, is `GroupoidObject.Fiber`, and the functor that a homomorphism
`R → R'` defines is `GroupoidObject.pullFunctor`, from
`TauCeti.CategoryTheory.Sites.Descent.GroupoidObject`.

The example is the groupoid `S × S`, with exactly one arrow between two points. Its ring is
`B ⊗_k B`, and its representations are the modules with a descent datum along `k → B`.

## Main definitions

* `TauCeti.CommHopfAlgebroid`: a commutative Hopf algebroid.
* `TauCeti.CommHopfAlgebroid.mul`: the composite of two composable points.
* `TauCeti.CommHopfAlgebroid.toGroupoidObject`: the groupoid object of the points.
* `TauCeti.CommHopfAlgebroid.codiscrete`: the Hopf algebroid `(B, B ⊗_k B)` of `S × S`.

## References

* P. Deligne, *Catégories tannakiennes*, The Grothendieck Festschrift II (1990), 1.6 and 1.14.
* D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, Appendix A1.1.
-/

public section

noncomputable section

universe u v w

open AlgHom (Pushout)
open CategoryTheory Opposite TauCeti.CategoryTheory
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

attribute [simp] counit_comp_source counit_comp_target comul_comp_source comul_comp_target
  antipode_comp_source antipode_comp_target

section Mul

variable {k B L R S : Type*} [CommRing k] [CommRing B] [CommRing L] [CommRing R] [CommRing S]
  [Algebra k B] [Algebra k L] [Algebra k R] [Algebra k S] (H : CommHopfAlgebroid k B L)

/-- The composite of two points of the scheme of arrows, if the target of the first one is the
source of the second one. -/
def mul (g h : L →ₐ[k] R) (hgh : g.comp H.target = h.comp H.source) : L →ₐ[k] R :=
  (Pushout.lift g h hgh).comp H.comul

/-- The composite of two points is the comultiplication, followed by the homomorphism that the two
points define. -/
theorem mul_def (g h : L →ₐ[k] R) (hgh : g.comp H.target = h.comp H.source) :
    H.mul g h hgh = (Pushout.lift g h hgh).comp H.comul :=
  (rfl)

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

/-- The identity of the source of a point, followed by the point. -/
@[simp]
theorem counit_mul (g : L →ₐ[k] R) :
    H.mul ((g.comp H.source).comp H.counit) g (by
      rw [AlgHom.comp_assoc, H.counit_comp_target, AlgHom.comp_id]) = g := by
  have h := congrArg g.comp H.lift_counit_id_comp_comul
  simpa only [mul, ← AlgHom.comp_assoc, Pushout.comp_lift, AlgHom.comp_id] using h

/-- A point, followed by the identity of its target. -/
@[simp]
theorem mul_counit (g : L →ₐ[k] R) :
    H.mul g ((g.comp H.target).comp H.counit) (by
      rw [AlgHom.comp_assoc _ _ H.source, H.counit_comp_source, AlgHom.comp_id]) = g := by
  have h := congrArg g.comp H.lift_id_counit_comp_comul
  simpa only [mul, ← AlgHom.comp_assoc, Pushout.comp_lift, AlgHom.comp_id] using h

/-- A point, followed by its inverse. -/
@[simp]
theorem mul_antipode (g : L →ₐ[k] R) :
    H.mul g (g.comp H.antipode) (by rw [AlgHom.comp_assoc, H.antipode_comp_source]) =
      (g.comp H.source).comp H.counit := by
  have h := congrArg g.comp H.lift_id_antipode_comp_comul
  simpa only [mul, ← AlgHom.comp_assoc, Pushout.comp_lift, AlgHom.comp_id] using h

/-- The inverse of a point, followed by the point. -/
@[simp]
theorem antipode_mul (g : L →ₐ[k] R) :
    H.mul (g.comp H.antipode) g (by rw [AlgHom.comp_assoc, H.antipode_comp_target]) =
      (g.comp H.target).comp H.counit := by
  have h := congrArg g.comp H.lift_antipode_id_comp_comul
  simpa only [mul, ← AlgHom.comp_assoc, Pushout.comp_lift, AlgHom.comp_id] using h

/-- A left inverse of a point agrees with its inverse in the groupoid. -/
theorem antipode_eq_of_mul_left (g l : L →ₐ[k] R) (hl : l.comp H.target = g.comp H.source)
    (left : H.mul l g hl = (g.comp H.target).comp H.counit) :
    g.comp H.antipode = l := by
  have hr : g.comp H.target = (g.comp H.antipode).comp H.source := by
    rw [AlgHom.comp_assoc, H.antipode_comp_source]
  have assoc := H.mul_assoc l g (g.comp H.antipode) hl hr
  simp only [left, H.mul_antipode] at assoc
  have h₁ := H.mul_counit l
  have h₂ := H.counit_mul (g.comp H.antipode)
  simp only [hl] at h₁
  simp only [← hr] at h₂
  exact h₂.symm.trans (assoc.trans h₁)

end Mul

section Points

variable {k : Type w} {B L : Type u} [CommRing k] [CommRing B] [CommRing L]
  [Algebra k B] [Algebra k L] (H : CommHopfAlgebroid k B L)

/-- **The groupoid object of the points** of a commutative Hopf algebroid. Over the opposite of the
category of commutative `k`-algebras, the presheaf of objects is `R ↦ (B →ₐ[k] R)` and the presheaf
of arrows is `R ↦ (L →ₐ[k] R)`. The groupoid of the `R`-points is
`GroupoidObject.Fiber H.toGroupoidObject (op (op (CommAlgCat.of k R)))`.

It is an abbreviation because the sections of the two presheaves are, by definition, homomorphisms
of algebras, and statements about the points compose them with the maps of `H`. -/
abbrev toGroupoidObject : GroupoidObject.{max u v} (CommAlgCat.{v} k)ᵒᵖ where
  X :=
    { obj R := B →ₐ[k] R.unop.unop
      map f := ↾fun x ↦ f.unop.unop.hom.comp x }
  R :=
    { obj R := L →ₐ[k] R.unop.unop
      map f := ↾fun g ↦ f.unop.unop.hom.comp g }
  s := { app _ := ↾fun g ↦ g.comp H.source }
  t := { app _ := ↾fun g ↦ g.comp H.target }
  e := { app _ := ↾fun x ↦ x.comp H.counit }
  i := { app _ := ↾fun g ↦ g.comp H.antipode }
  c _ g h hgh := H.mul g h hgh
  map_c _ _ f g h hgh := H.comp_mul f.unop.unop.hom g h hgh
  s_e _ x := (AlgHom.comp_assoc _ _ _).trans
    ((congrArg x.comp H.counit_comp_source).trans x.comp_id)
  t_e _ x := (AlgHom.comp_assoc _ _ _).trans
    ((congrArg x.comp H.counit_comp_target).trans x.comp_id)
  s_c _ g h hgh := H.mul_comp_source g h hgh
  t_c _ g h hgh := H.mul_comp_target g h hgh
  e_c _ g := H.counit_mul g
  c_e _ g := H.mul_counit g
  c_assoc _ g h l hgh hhl := H.mul_assoc g h l hgh hhl
  s_i _ g := (AlgHom.comp_assoc _ _ _).trans (congrArg g.comp H.antipode_comp_source)
  t_i _ g := (AlgHom.comp_assoc _ _ _).trans (congrArg g.comp H.antipode_comp_target)
  c_i _ g := H.mul_antipode g
  i_c _ g := H.antipode_mul g

end Points

section Codiscrete

open Algebra.TensorProduct (includeLeft includeRight)

variable (k : Type w) (B : Type u) [CommRing k] [CommRing B] [Algebra k B]

/-- **The groupoid `S × S`** for `S = Spec B`, with one arrow between two points: the Hopf algebroid
`(B, B ⊗_k B)`. Its comultiplication sends `a ⊗ b` to `(a ⊗ 1) ⊗ (1 ⊗ b)`. -/
def codiscrete : CommHopfAlgebroid k B (B ⊗[k] B) where
  source := includeLeft
  target := includeRight
  counit := Algebra.TensorProduct.lmul' k
  comul := Algebra.TensorProduct.productMap ((Pushout.inl _ _).comp includeLeft)
    ((Pushout.inr _ _).comp includeRight)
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
    apply Algebra.TensorProduct.ext <;> ext a <;> simp [← Algebra.TensorProduct.one_def]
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

theorem codiscrete_comul :
    (codiscrete k B).comul = Algebra.TensorProduct.productMap
      ((Pushout.inl (codiscrete k B).target (codiscrete k B).source).comp includeLeft)
      ((Pushout.inr (codiscrete k B).target (codiscrete k B).source).comp includeRight) :=
  (rfl)

@[simp]
theorem codiscrete_comul_tmul (a b : B) :
    (codiscrete k B).comul (a ⊗ₜ b) =
      Pushout.inl (codiscrete k B).target (codiscrete k B).source (a ⊗ₜ 1) *
        Pushout.inr (codiscrete k B).target (codiscrete k B).source (1 ⊗ₜ b) := by
  rw [codiscrete_comul, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply,
    AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply]

variable {k B}

/-- An arrow of `S × S` is determined by its source and its target. -/
theorem codiscrete_hom_ext {R : Type*} [CommRing R] [Algebra k R] {g h : B ⊗[k] B →ₐ[k] R}
    (hs : g.comp (codiscrete k B).source = h.comp (codiscrete k B).source)
    (ht : g.comp (codiscrete k B).target = h.comp (codiscrete k B).target) : g = h := by
  rw [codiscrete_source] at hs
  rw [codiscrete_target] at ht
  exact Algebra.TensorProduct.ext hs (AlgHom.ext fun b ↦ DFunLike.congr_fun ht b)

/-- Two points of `S` are the source and the target of an arrow of `S × S`. -/
theorem exists_codiscrete_comp_eq {R : Type*} [CommRing R] [Algebra k R] (x y : B →ₐ[k] R) :
    ∃ g : B ⊗[k] B →ₐ[k] R,
      g.comp (codiscrete k B).source = x ∧ g.comp (codiscrete k B).target = y :=
  ⟨Algebra.TensorProduct.productMap x y,
    by rw [codiscrete_source, Algebra.TensorProduct.productMap_left],
    by rw [codiscrete_target, Algebra.TensorProduct.productMap_right]⟩

/-- Between two points of `S × S` there is exactly one arrow. -/
instance {R : (CommAlgCat.{v} k)ᵒᵖᵒᵖ} (x y : (codiscrete k B).toGroupoidObject.Fiber R) :
    Unique (x ⟶ y) :=
  haveI : Nonempty (x ⟶ y) :=
    let ⟨g, hs, ht⟩ := exists_codiscrete_comp_eq (k := k) (B := B) x.as y.as
    ⟨⟨g, hs, ht⟩⟩
  haveI : Subsingleton (x ⟶ y) :=
    ⟨fun g h ↦ GroupoidObject.Fiber.hom_ext
      (codiscrete_hom_ext (g.s_arr.trans h.s_arr.symm) (g.t_arr.trans h.t_arr.symm))⟩
  Classical.choice (nonempty_unique (x ⟶ y))

end Codiscrete

end CommHopfAlgebroid

end TauCeti
