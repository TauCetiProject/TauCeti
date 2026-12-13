/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.Etale.JacobianOpen

/-!
# Pointed étale neighbourhoods

Étale algebras with a map to a fixed commutative algebra form the indexing category for strict
henselization. For `R : Type u` and `Ω : Type v`, source algebras live in `Type (max u v)`. The
target is lifted to this universe, so the base algebra and tensor-product refinements belong to
the same category even when the base and target have different universes. The structure map of a
neighbourhood therefore lands in `ULift Ω`, and `Neighbourhood.point` is the corresponding
`R`-algebra map to `Ω`.

Localizing a neighbourhood at an element whose point is a unit gives a refinement in which that
element is a unit. A polynomial with a simple root at the point has a root with that same image in
a further neighbourhood.

This file records the underlying `R`-algebra map to `Ω` (`Neighbourhood.point`), constructors
`Neighbourhood.mk'` and `Neighbourhood.homMk'` from algebra maps compatible with the points, an
extensionality lemma for morphisms, and the refinement `Neighbourhood.away` of a neighbourhood by
inverting an element that is a unit at the point.

## References

* Stacks Project, Tags 04GP and 04GW.
* `TauCeti.JacobianOpenAlgebra`, for adjoining a root and inverting its derivative without a
  monicness assumption.
* Taylor Dupuy, Thomas Tucker, and Zhuoran Wang, pcfawd-formalization at `9a20b3f`,
  `StrictHenselizationConstruction.lean`, `PointedEtaleNeighborhood`.
-/

public section

open CategoryTheory

universe u v

namespace TauCeti.StrictHenselization

variable (R : Type u) (Ω : Type v) [CommRing R] [CommRing Ω] [Algebra R Ω]

/-- An étale algebra equipped with a point valued in the universe lift of `Ω`. -/
def IsPointedNeighbourhood : ObjectProperty (Over (CommAlgCat.of R (ULift.{u} Ω))) :=
  fun point ↦ Algebra.Etale R point.left

/-- The category of pointed étale neighbourhoods. -/
abbrev Neighbourhood := (IsPointedNeighbourhood R Ω).FullSubcategory

/-- The defining property of a pointed neighbourhood. -/
@[simp]
theorem isPointedNeighbourhood_iff (point : Over (CommAlgCat.of R (ULift.{u} Ω))) :
    IsPointedNeighbourhood R Ω point ↔ Algebra.Etale R point.left :=
  Iff.rfl

namespace Neighbourhood

variable {R Ω}

/-- The source algebra of a pointed neighbourhood is étale over the base. -/
instance etale (B : Neighbourhood R Ω) : Algebra.Etale R B.obj.left :=
  (isPointedNeighbourhood_iff R Ω B.obj).mp B.property

/-- The `R`-algebra map to `Ω` underlying the point of a pointed neighbourhood. -/
def point (B : Neighbourhood R Ω) : B.obj.left →ₐ[R] Ω :=
  ULift.algEquiv.toAlgHom.comp B.obj.hom.hom

/-- The point of a neighbourhood is the structure map followed by `ULift.down`. -/
theorem point_apply (B : Neighbourhood R Ω) (x : B.obj.left) :
    B.point x = (B.obj.hom.hom x).down :=
  (rfl)

/-- Pointed neighbourhoods agree when their source algebras and point maps agree. -/
@[ext]
theorem ext {B C : Neighbourhood R Ω}
    (hleft : B.obj.left = C.obj.left)
    (hpoint : HEq B.point C.point) : B = C := by
  rcases B with ⟨⟨Bleft, ⟨⟨⟩⟩, Bhom⟩, Bprop⟩
  rcases C with ⟨⟨Cleft, ⟨⟨⟩⟩, Chom⟩, Cprop⟩
  cases hleft
  have hhom : Bhom = Chom := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    exact ULift.ext <| (point_apply ⟨⟨Bleft, ⟨⟨⟩⟩, Bhom⟩, Bprop⟩ x).symm.trans <|
      (DFunLike.congr_fun (eq_of_heq hpoint) x).trans
        (point_apply ⟨⟨Bleft, ⟨⟨⟩⟩, Chom⟩, Cprop⟩ x)
  cases hhom
  rfl

/-- Morphisms of pointed neighbourhoods are determined by their underlying algebra maps. -/
@[ext]
theorem hom_ext {B C : Neighbourhood R Ω} {f g : B ⟶ C}
    (h : f.hom.left.hom = g.hom.left.hom) : f = g := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  exact CommAlgCat.hom_ext h

/-- Morphisms of pointed neighbourhoods are compatible with the points. -/
@[simp]
theorem point_comp_hom {B C : Neighbourhood R Ω} (f : B ⟶ C) :
    C.point.comp f.hom.left.hom = B.point := by
  ext x
  exact congrArg ULift.down (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom f.hom.w) x)

/-- The elementwise form of `point_comp_hom`. -/
@[simp]
theorem point_hom_apply {B C : Neighbourhood R Ω} (f : B ⟶ C) (x : B.obj.left) :
    C.point (f.hom.left.hom x) = B.point x :=
  DFunLike.congr_fun (point_comp_hom f) x

/-- If a morphism of pointed neighbourhoods sends an element to a unit, its image at the point is
a unit. -/
theorem isUnit_point_of_isUnit_hom {B C : Neighbourhood R Ω} {y : B.obj.left} (f : B ⟶ C)
    (hf : IsUnit (f.hom.left.hom y)) : IsUnit (B.point y) := by
  rw [← point_hom_apply f y]
  exact hf.map C.point

/-- The pointed neighbourhood given by an étale `R`-algebra `A` and an `R`-algebra map
`A → Ω`. -/
-- Exposed because the carrier of `mk' A pt` is `A` by definitional unfolding.
@[expose] def mk' (A : Type (max u v)) [CommRing A] [Algebra R A] [Algebra.Etale R A]
    (pt : A →ₐ[R] Ω) : Neighbourhood R Ω :=
  ⟨Over.mk (CommAlgCat.ofHom (ULift.algEquiv.symm.toAlgHom.comp pt)),
    (isPointedNeighbourhood_iff R Ω _).2 (by simpa only [Over.mk_left] using ‹Algebra.Etale R A›)⟩

/-- The point of `mk' A pt` is `pt`. -/
@[simp]
theorem point_mk' (A : Type (max u v)) [CommRing A] [Algebra R A] [Algebra.Etale R A]
    (pt : A →ₐ[R] Ω) : (mk' A pt).point = pt :=
  (rfl)

/-- A morphism of pointed neighbourhoods given by an algebra map compatible with the points. -/
def homMk' {B C : Neighbourhood R Ω} (f : B.obj.left →ₐ[R] C.obj.left)
    (h : C.point.comp f = B.point) : B ⟶ C :=
  ObjectProperty.homMk (Over.homMk (CommAlgCat.ofHom f)
    (CommAlgCat.hom_ext (by
      ext x
      exact DFunLike.congr_fun h x)))

/-- The underlying algebra map of `homMk' f h` is `f`. -/
@[simp]
theorem homMk'_hom_left_hom {B C : Neighbourhood R Ω} (f : B.obj.left →ₐ[R] C.obj.left)
    (h : C.point.comp f = B.point) : (homMk' f h).hom.left.hom = f :=
  (rfl)

/-- Inverting an element `y` of a pointed neighbourhood that is a unit at the point gives a
pointed neighbourhood, with the point extended to the localization. -/
-- Exposed because `point_away` and `awayHom` state the carrier is `Localization.Away y`.
@[expose] noncomputable def away (B : Neighbourhood R Ω) (y : B.obj.left)
    (hy : IsUnit (B.point y)) : Neighbourhood R Ω :=
  mk' (Localization.Away y) (IsLocalization.Away.liftAlgHom y (f := B.point) hy)

/-- The point of `away B y hy` extends the point of `B`. -/
@[simp]
theorem point_away (B : Neighbourhood R Ω) (y : B.obj.left) (hy : IsUnit (B.point y)) :
    (away B y hy).point =
      IsLocalization.Away.liftAlgHom (S := Localization.Away y) y (f := B.point) hy :=
  (rfl)

/-- The refinement from a pointed neighbourhood to its inversion at `y`. -/
noncomputable def awayHom (B : Neighbourhood R Ω) (y : B.obj.left)
    (hy : IsUnit (B.point y)) : B ⟶ away B y hy :=
  homMk' (IsScalarTower.toAlgHom R B.obj.left (Localization.Away y)) (by
    rw [point_away]
    ext x
    exact IsLocalization.Away.lift_eq (S := Localization.Away y) _ hy x)

/-- The refinement `awayHom` is the localization map. -/
@[simp]
theorem awayHom_hom_left_hom (B : Neighbourhood R Ω) (y : B.obj.left)
    (hy : IsUnit (B.point y)) :
    (awayHom B y hy).hom.left.hom = IsScalarTower.toAlgHom R B.obj.left (Localization.Away y) :=
  (rfl)

/-- The refinement `awayHom` sends `y` to a unit. -/
theorem isUnit_awayHom (B : Neighbourhood R Ω) (y : B.obj.left) (hy : IsUnit (B.point y)) :
    IsUnit ((awayHom B y hy).hom.left.hom y) := by
  rw [awayHom_hom_left_hom]
  exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away y) y

/-- The universal property of `away`: a morphism `f : B ⟶ C` that sends `y` to a unit factors
through `awayHom B y _`. -/
noncomputable def awayLift {B C : Neighbourhood R Ω} (y : B.obj.left)
    (f : B ⟶ C) (hf : IsUnit (f.hom.left.hom y)) :
    away B y (isUnit_point_of_isUnit_hom f hf) ⟶ C :=
  homMk' (IsLocalization.Away.liftAlgHom y (f := f.hom.left.hom) hf :
      Localization.Away y →ₐ[R] C.obj.left) (by
    rw [point_away]
    refine Localization.algHom_ext (Submonoid.powers y) ?_
    ext x
    simp only [AlgHom.comp_apply, IsLocalization.Away.coe_liftAlgHom]
    -- `simp` leaves `Algebra.algHom R _ _ x` unreduced to `algebraMap _ _ x`, so `lift_eq` does
    -- not fire; the two forms agree by `rfl`, which the `exact` below uses.
    exact (congrArg C.point (IsLocalization.Away.lift_eq (S := Localization.Away y) y hf x)).trans
      ((point_hom_apply f x).trans
        (IsLocalization.Away.lift_eq (S := Localization.Away y) y
          (isUnit_point_of_isUnit_hom f hf) x).symm))

/-- The underlying algebra map of `awayLift` is the localization lift of the underlying map of
`f`. -/
@[simp]
theorem awayLift_hom_left_hom {B C : Neighbourhood R Ω} (y : B.obj.left)
    (f : B ⟶ C) (hf : IsUnit (f.hom.left.hom y)) :
    (awayLift y f hf).hom.left.hom =
      IsLocalization.Away.liftAlgHom (S := Localization.Away y) y (f := f.hom.left.hom) hf :=
  (rfl)

/-- The factorization `awayLift` composed with `awayHom` is the original morphism. -/
@[simp]
theorem awayHom_comp_awayLift {B C : Neighbourhood R Ω} (y : B.obj.left)
    (f : B ⟶ C) (hf : IsUnit (f.hom.left.hom y)) :
    awayHom B y (isUnit_point_of_isUnit_hom f hf) ≫ awayLift y f hf = f := by
  apply hom_ext
  ext x
  exact IsLocalization.Away.lift_eq (S := Localization.Away y) y hf x

/-- Morphisms out of `away B y hy` are determined by their composite with `awayHom`. -/
theorem away_hom_ext {B C : Neighbourhood R Ω} {y : B.obj.left} {hy : IsUnit (B.point y)}
    {g h : away B y hy ⟶ C} (H : awayHom B y hy ≫ g = awayHom B y hy ≫ h) : g = h :=
  hom_ext (Localization.algHom_ext (Submonoid.powers y) (congrArg (fun k => k.hom.left.hom) H))

/-- A stage element whose point is a unit becomes a unit in a further pointed étale
neighbourhood, obtained by localizing at that element. -/
theorem exists_refinement_isUnit (B : Neighbourhood R Ω) (b : B.obj.left)
    (hpoint : IsUnit (B.point b)) :
    ∃ (target : Neighbourhood R Ω) (refinement : B ⟶ target),
      IsUnit (refinement.hom.left.hom b) :=
  ⟨away B b hpoint, awayHom B b hpoint, isUnit_awayHom B b hpoint⟩

/-- A simple root at the point of a pointed étale neighbourhood lifts to a root in a further
pointed étale neighbourhood, with exactly the prescribed image under its point. Inverting the
derivative after adjoining the root makes the refinement étale even when `p` is not monic. -/
theorem exists_refinement_isRoot (B : Neighbourhood R Ω)
    (p : Polynomial B.obj.left) (a : Ω)
    (ha : p.eval₂ B.point.toRingHom a = 0)
    (hderiv : IsUnit (p.derivative.eval₂ B.point.toRingHom a)) :
    ∃ (C : Neighbourhood R Ω) (f : B ⟶ C) (c : C.obj.left),
      (p.map f.hom.left.hom.toRingHom).IsRoot c ∧ C.point c = a := by
  -- Adjoin a root and invert the derivative via the 1-variable Jacobian-open algebra.
  let _ : Algebra B.obj.left Ω := B.point.toRingHom.toAlgebra
  have : IsScalarTower R B.obj.left Ω := .of_algebraMap_eq fun r ↦ (B.point.commutes r).symm
  let q : Unit → MvPolynomial Unit B.obj.left := fun _ ↦ Polynomial.aeval (MvPolynomial.X ()) p
  have heval (r : Polynomial B.obj.left) :
      MvPolynomial.aeval (R := B.obj.left) (fun _ : Unit ↦ a)
        (Polynomial.aeval (MvPolynomial.X ()) r) = r.eval₂ B.point.toRingHom a := by
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Polynomial.aeval_def,
      RingHom.algebraMap_toAlgebra]
  have hq_eval (i : Unit) : MvPolynomial.aeval (fun _ : Unit ↦ a) (q i) = 0 := by
    simpa only [q, heval] using ha
  have hq_jac : IsUnit (MvPolynomial.aeval (fun _ : Unit ↦ a) (TauCeti.jacobian q)) := by
    have hpartial : MvPolynomial.pderiv () (q ()) =
        Polynomial.aeval (MvPolynomial.X ()) p.derivative := by
      simp only [q, Derivation.map_aeval, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one]
    rw [TauCeti.aeval_jacobian, Matrix.det_unique, Matrix.of_apply, hpartial, heval]
    exact hderiv
  let A := TauCeti.JacobianOpenAlgebra q
  have : Algebra.Etale R A := Algebra.Etale.comp R B.obj.left A
  let pt : A →ₐ[B.obj.left] Ω := TauCeti.JacobianOpenAlgebra.lift (fun _ ↦ a) hq_eval hq_jac
  have hcommA : (pt.restrictScalars R).comp (IsScalarTower.toAlgHom R B.obj.left A) = B.point := by
    ext b
    simp [pt.commutes, RingHom.algebraMap_toAlgebra]
  have hcomm : (mk' A (pt.restrictScalars R)).point.comp
      (IsScalarTower.toAlgHom R B.obj.left A) = B.point := by
    rw [point_mk']
    exact hcommA
  let f : B ⟶ mk' A (pt.restrictScalars R) :=
    homMk' (IsScalarTower.toAlgHom R B.obj.left A) hcomm
  have hf : f.hom.left.hom.toRingHom = algebraMap B.obj.left A := by
    rw [congrArg AlgHom.toRingHom (homMk'_hom_left_hom _ hcomm)]
    exact RingHom.ext (IsScalarTower.toAlgHom_apply R B.obj.left A)
  have hrootA : (p.map (algebraMap B.obj.left A)).IsRoot
      (TauCeti.JacobianOpenAlgebra.ofMvPolynomial q (MvPolynomial.X ())) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply]
    simpa only [q] using TauCeti.JacobianOpenAlgebra.ofMvPolynomial_apply_self q ()
  have hptA : (pt.restrictScalars R)
      (TauCeti.JacobianOpenAlgebra.ofMvPolynomial q (MvPolynomial.X ())) = a := by
    rw [AlgHom.coe_restrictScalars', TauCeti.JacobianOpenAlgebra.lift_ofMvPolynomial,
      MvPolynomial.aeval_X]
  refine ⟨mk' A (pt.restrictScalars R), f,
    TauCeti.JacobianOpenAlgebra.ofMvPolynomial q (MvPolynomial.X ()), ?_, ?_⟩
  · rw [hf]
    exact hrootA
  · rw [point_mk']
    exact hptA

end Neighbourhood

end TauCeti.StrictHenselization
