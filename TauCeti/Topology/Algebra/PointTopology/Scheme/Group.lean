/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Points
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Reduction

/-!
# The group of points of a group scheme

Let `A` be a group scheme over `Spec k`, that is a group object of the category of schemes over
`Spec k`, and let `R` be a `k`-algebra. The `R`-points of `A`
(`TauCeti.SchemePointTopology.Points`) are the morphisms `Spec R ⟶ A` over `Spec k`
(`TauCeti.SchemePointTopology.overHomEquiv`), so they form a group, commutative when `A` is. This
file transports the group structure that Mathlib puts on the morphisms into a group object
(`CategoryTheory.Hom.group`) to the points, and shows that it is functorial: a homomorphism of
group schemes and a homomorphism of coefficient algebras both induce homomorphisms of groups of
points. The unit, the product and the inverse of points are the unit section, the multiplication
and the inversion of `A` applied to the points.

Everything that does not mention inverses is stated for monoid schemes. No topology is used here,
and no hypothesis on `R`.

The same group appears as the value of the functor of algebra-valued points of a group scheme,
`TauCeti.GroupScheme.algebraPointsFunctor`, on groups of morphisms from relative spectra. Here it
lives on the type `Points`, on which the point topology and the analytic families are defined;
`TauCeti.SchemePointTopology.algebraPointsMulEquiv` identifies the two, naturally in the algebra.

## Main definitions

* The instances `Monoid (Points (R := R) A.hom)` for a monoid scheme `A` over `Spec k`,
  `Group (Points (R := R) A.hom)` for a group scheme, and `CommMonoid`, `CommGroup` for commutative
  ones.
* `TauCeti.SchemePointTopology.overHomMulEquiv`: the identification of the points with the
  morphisms from `Spec R` over `Spec k`, as an isomorphism of monoids.
* `TauCeti.SchemePointTopology.mapMonoidHom`: the homomorphism of monoids of points induced by a
  homomorphism of monoid schemes.
* `TauCeti.SchemePointTopology.mapAlgHomMonoidHom`: the homomorphism of monoids of points induced
  by a homomorphism of coefficient algebras.
* `TauCeti.SchemePointTopology.sectionPointHom`: a section of a monoid scheme over `Spec k` as an
  `R`-point, multiplicatively, compatibly with morphisms of the scheme
  (`TauCeti.SchemePointTopology.sectionPointHom_comp`) and with change of coefficient algebra
  (`TauCeti.SchemePointTopology.mapAlgHom_sectionPointHom`).
* `TauCeti.SchemePointTopology.algebraPointsMulEquiv`: the value at `R` of
  `TauCeti.GroupScheme.algebraPointsFunctor k G` is the group of `R`-points of `G`.

## Main results

* `TauCeti.SchemePointTopology.one_val`, `TauCeti.SchemePointTopology.mul_val`,
  `TauCeti.SchemePointTopology.inv_val`: the unit point, the product of two points and the inverse
  of a point, as morphisms of schemes.
* `TauCeti.SchemePointTopology.homEquivAlgHom_symm_ofId_comp_counitAlgHom`: the unit point of the
  spectrum of a bialgebra is the point of the counit.
* `TauCeti.SchemePointTopology.point_tensorObj_eq_one_iff`: a point of a product of monoid schemes
  is trivial exactly when its two projections are.
* `TauCeti.SchemePointTopology.inv_eq_map_inv`: the inverse of a point is its image under the
  inversion of `A` (`TauCeti.SchemePointTopology.map`).
* `TauCeti.SchemePointTopology.mapMonoidHom_comp`,
  `TauCeti.SchemePointTopology.mapAlgHomMonoidHom_comp`: the two functorialities are compatible
  with composition, and `TauCeti.SchemePointTopology.mapMonoidHom_comp_mapAlgHomMonoidHom`: they
  commute with each other.
* `TauCeti.SchemePointTopology.mapAlgHom_one`, `TauCeti.SchemePointTopology.mapAlgHom_mul`,
  `TauCeti.SchemePointTopology.mapAlgHom_pow`, `TauCeti.SchemePointTopology.mapAlgHom_inv`,
  `TauCeti.SchemePointTopology.mapAlgHom_div`, `TauCeti.SchemePointTopology.mapAlgHom_zpow`:
  point-level preservation of monoid and group operations under `mapAlgHom`.
* `TauCeti.SchemePointTopology.algebraPointsMulEquiv_map`: the comparison with the functor of
  algebra-valued points is natural in the algebra.

## References

* M. Demazure, P. Gabriel, *Groupes algébriques*, II, §1, no. 1, for the group of points of a
  group scheme with values in an algebra.
-/

public section

open CategoryTheory AlgebraicGeometry MonObj

universe u

namespace TauCeti.SchemePointTopology

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

section Monoid

variable (A : Over (Spec (.of k))) [MonObj A]

/-- The `R`-points of a monoid scheme `A` over `Spec k` form a monoid: the structure is that of
the morphisms `Spec R ⟶ A` over `Spec k`. -/
noncomputable instance : Monoid (Points (R := R) A.hom) :=
  (overHomEquiv R A).symm.monoid

variable (R) in
/-- The identification `overHomEquiv` of the `R`-points of a monoid scheme with the morphisms from
`Spec R` over `Spec k`, as an isomorphism of monoids. -/
noncomputable def overHomMulEquiv :
    (Over.mk (Spec.algebraMap k R) ⟶ A) ≃* Points (R := R) A.hom :=
  (overHomEquiv R A).symm.mulEquiv.symm

/-- The isomorphism `overHomMulEquiv` is the bijection `overHomEquiv`. -/
@[simp]
theorem coe_overHomMulEquiv : ⇑(overHomMulEquiv R A) = overHomEquiv R A :=
  (rfl)

/-- The inverse of the isomorphism `overHomMulEquiv` is the inverse of `overHomEquiv`. -/
@[simp]
theorem coe_overHomMulEquiv_symm : ⇑(overHomMulEquiv R A).symm = (overHomEquiv R A).symm :=
  (rfl)

variable {A}

/-- The unit morphism from `Spec R` over `Spec k` is the unit point. -/
@[simp]
theorem overHomEquiv_one : overHomEquiv R A 1 = 1 :=
  map_one (overHomMulEquiv R A)

/-- The point of a product of morphisms from `Spec R` over `Spec k` is the product of their
points. -/
@[simp]
theorem overHomEquiv_mul (g h : Over.mk (Spec.algebraMap k R) ⟶ A) :
    overHomEquiv R A (g * h) = overHomEquiv R A g * overHomEquiv R A h :=
  map_mul (overHomMulEquiv R A) g h

/-- The morphism over `Spec k` of the unit point is the unit morphism. -/
@[simp]
theorem overHomEquiv_symm_one : (overHomEquiv R A).symm 1 = 1 :=
  map_one (overHomMulEquiv R A).symm

/-- The morphism over `Spec k` of a product of points is the product of their morphisms. -/
@[simp]
theorem overHomEquiv_symm_mul (x y : Points (R := R) A.hom) :
    (overHomEquiv R A).symm (x * y) = (overHomEquiv R A).symm x * (overHomEquiv R A).symm y :=
  map_mul (overHomMulEquiv R A).symm x y

/-- The unit point of a monoid scheme is the structure morphism of `Spec R` followed by the unit
section. -/
theorem one_val : (1 : Points (R := R) A.hom).val = Spec.algebraMap k R ≫ η[A].left := by
  rw [← overHomEquiv_symm_apply_left, overHomEquiv_symm_one]
  simp [Hom.one_def]

/-- **The unit point of an affine monoid scheme is the counit.** For a bialgebra `H` over `k`, the
unit of the monoid of `R`-points of `Spec H` is the point of the counit of `H`, followed by the
structure map of `R`. -/
theorem homEquivAlgHom_symm_ofId_comp_counitAlgHom {H : Type u} [CommRing H] [Bialgebra k H] :
    Spec.homEquivAlgHom.symm ((Algebra.ofId k R).comp (Bialgebra.counitAlgHom k H)) =
      (1 : Points (R := R) ((Spec (.of H)).asOver (Spec (.of k))).hom) := by
  refine Subtype.ext ?_
  rw [one_val, one_spec_asOver_spec_left, Spec.homEquivAlgHom_symm_apply_val,
    AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom, Algebra.toRingHom_ofId, CommRingCat.ofHom_comp,
    Spec.map_comp]
  -- the two sides differ only in writing `H` and `k` as the carriers of `CommRingCat.of H` and
  -- `CommRingCat.of k`, which they are by definition
  rfl

/-- The unit of the monoid of `k`-points of `Spec H`, for a bialgebra `H` over `k`, is the point of
the counit of `H`. -/
@[simp]
theorem homEquivAlgHom_symm_counitAlgHom {H : Type u} [CommRing H] [Bialgebra k H] :
    Spec.homEquivAlgHom.symm (Bialgebra.counitAlgHom k H) =
      (1 : Points (R := k) ((Spec (.of H)).asOver (Spec (.of k))).hom) :=
  homEquivAlgHom_symm_ofId_comp_counitAlgHom (R := k)

/-- The unit point with values in `R'`, in the form `overHomOfAlgHom ψ` over `Spec R`, is the unit
of the monoid of morphisms over `Spec k`. -/
@[simp]
theorem overHomOfAlgHom_one {R' : Type u} [CommRing R'] [Algebra k R'] (ψ : R →ₐ[k] R') :
    overHomOfAlgHom ψ (1 : Points (R := R') A.hom) = 1 :=
  Over.OverMorphism.ext (by
    rw [overHomOfAlgHom_left, one_val, Hom.one_def, Over.comp_left, Over.toUnit_left]
    exact congrArg (· ≫ η[A].left) (Spec.map_algHom_comp_map_algebraMap ψ).symm)

/-- The trivial morphism from a scheme over `Spec k` to a monoid scheme sends every point to the
unit point. -/
@[simp]
theorem map_one_left {X : Over (Spec (.of k))} (x : Points (R := R) X.hom) :
    map (1 : X ⟶ A).left (Over.w _) x = 1 := by
  rw [← (overHomEquiv R X).apply_symm_apply x, ← overHomEquiv_comp, MonObj.comp_one,
    overHomEquiv_one]

/-- The product of two morphisms from a scheme over `Spec k` to a monoid scheme sends a point to
the product of its two images. -/
@[simp]
theorem map_mul_left {X : Over (Spec (.of k))} (x y : X ⟶ A) (q : Points (R := R) X.hom) :
    map (x * y).left (Over.w _) q = map x.left (Over.w _) q * map y.left (Over.w _) q := by
  rw [← (overHomEquiv R X).apply_symm_apply q, ← overHomEquiv_comp, MonObj.comp_mul,
    overHomEquiv_mul, overHomEquiv_comp, overHomEquiv_comp]

/-- The `n`-th power of a morphism from a scheme over `Spec k` to a monoid scheme sends a point to
the `n`-th power of its image. -/
@[simp]
theorem map_pow_left {X : Over (Spec (.of k))} (x : X ⟶ A) (n : ℕ) (q : Points (R := R) X.hom) :
    map (x ^ n).left (Over.w _) q = map x.left (Over.w _) q ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

/-- The product of two points `x` and `y` of a monoid scheme is the point `(x, y)` of the fibre
product followed by the multiplication. -/
theorem mul_val (x y : Points (R := R) A.hom) :
    (x * y).val =
      Limits.pullback.lift x.val y.val (x.property.trans y.property.symm) ≫ μ[A].left := by
  rw [← overHomEquiv_symm_apply_left, overHomEquiv_symm_mul]
  simp [Hom.mul_def]

/-- The points of a commutative monoid scheme form a commutative monoid. -/
noncomputable instance [IsCommMonObj A] : CommMonoid (Points (R := R) A.hom) where
  mul_comm x y := (overHomMulEquiv R A).symm.injective <| by
    rw [map_mul, map_mul, mul_comm]

variable {B : Over (Spec (.of k))} [MonObj B]

/-- **Functoriality in the monoid scheme.** A homomorphism `g : A ⟶ B` of monoid schemes over
`Spec k` induces a homomorphism of the monoids of `R`-points. -/
noncomputable def mapMonoidHom (g : A ⟶ B) [IsMonHom g] :
    Points (R := R) A.hom →* Points (R := R) B.hom :=
  (overHomMulEquiv R B).toMonoidHom.comp
    ((IsMonHom.monoidHom g _).comp (overHomMulEquiv R A).symm.toMonoidHom)

/-- The homomorphism `mapMonoidHom g` is the action of `g` on points. -/
@[simp]
theorem mapMonoidHom_apply (g : A ⟶ B) [IsMonHom g] (x : Points (R := R) A.hom) :
    mapMonoidHom g x = map g.left (Over.w g) x :=
  (overHomEquiv_comp _ g).trans (congrArg _ ((overHomEquiv R A).apply_symm_apply x))

/-- The identity of a monoid scheme induces the identity of its monoid of points. -/
@[simp]
theorem mapMonoidHom_id : mapMonoidHom (R := R) (𝟙 A) = MonoidHom.id _ :=
  MonoidHom.ext fun x ↦ Subtype.ext (by simp)

/-- The homomorphism of monoids of points induced by a composite is the composite of the induced
homomorphisms. -/
theorem mapMonoidHom_comp {C : Over (Spec (.of k))} [MonObj C] (g : A ⟶ B) (h : B ⟶ C)
    [IsMonHom g] [IsMonHom h] :
    mapMonoidHom (R := R) (g ≫ h) = (mapMonoidHom h).comp (mapMonoidHom g) :=
  MonoidHom.ext fun x ↦ Subtype.ext (by simp)

open MonoidalCategory CartesianMonoidalCategory in
/-- A point of a product of monoid schemes is trivial exactly when its two projections are. -/
theorem point_tensorObj_eq_one_iff (x : Points (R := R) (A ⊗ B).hom) :
    x = 1 ↔ mapMonoidHom (fst A B) x = 1 ∧ mapMonoidHom (snd A B) x = 1 := by
  refine ⟨fun h ↦ by rw [h, map_one, map_one]; exact ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := (overHomMulEquiv R (A ⊗ B)).surjective x
  rw [mapMonoidHom_apply, coe_overHomMulEquiv, ← overHomEquiv_comp, ← coe_overHomMulEquiv,
    EmbeddingLike.map_eq_one_iff] at h₁ h₂
  rw [EmbeddingLike.map_eq_one_iff]
  exact CartesianMonoidalCategory.hom_ext _ _ (by rw [h₁, MonObj.one_comp])
    (by rw [h₂, MonObj.one_comp])

/-- **Functoriality in the coefficients.** A homomorphism `ψ : R →ₐ[k] R'` of `k`-algebras induces
a homomorphism from the monoid of `R`-points of a monoid scheme to its monoid of `R'`-points. -/
noncomputable def mapAlgHomMonoidHom {R' : Type u} [CommRing R'] [Algebra k R'] (ψ : R →ₐ[k] R') :
    Points (R := R) A.hom →* Points (R := R') A.hom :=
  (overHomMulEquiv R' A).toMonoidHom.comp
    (((yonedaMonObj A).map (AlgebraicGeometry.specOverMap ψ).op).hom.comp
      (overHomMulEquiv R A).symm.toMonoidHom)

/-- The homomorphism `mapAlgHomMonoidHom ψ` is the change of coefficient algebra along `ψ`. -/
@[simp]
theorem mapAlgHomMonoidHom_apply {R' : Type u} [CommRing R'] [Algebra k R'] (ψ : R →ₐ[k] R')
    (x : Points (R := R) A.hom) : mapAlgHomMonoidHom ψ x = mapAlgHom ψ x :=
  (overHomEquiv_specOverMap_comp ψ _).trans
    (congrArg _ ((overHomEquiv R A).apply_symm_apply x))

/-- A change of coefficient algebra sends the unit point to the unit point. -/
@[simp]
theorem mapAlgHom_one {R' : Type u} [CommRing R'] [Algebra k R'] (ψ : R →ₐ[k] R') :
    mapAlgHom ψ (1 : Points (R := R) A.hom) = 1 := by
  rw [← mapAlgHomMonoidHom_apply, map_one]

/-- A change of coefficient algebra preserves products of points. -/
@[simp]
theorem mapAlgHom_mul {R' : Type u} [CommRing R'] [Algebra k R'] (ψ : R →ₐ[k] R')
    (x y : Points (R := R) A.hom) :
    mapAlgHom ψ (x * y) = mapAlgHom ψ x * mapAlgHom ψ y := by
  rw [← mapAlgHomMonoidHom_apply, map_mul, mapAlgHomMonoidHom_apply, mapAlgHomMonoidHom_apply]

/-- A change of coefficient algebra preserves natural powers of points. -/
@[simp]
theorem mapAlgHom_pow {R' : Type u} [CommRing R'] [Algebra k R'] (ψ : R →ₐ[k] R')
    (x : Points (R := R) A.hom) (n : ℕ) :
    mapAlgHom ψ (x ^ n) = mapAlgHom ψ x ^ n := by
  rw [← mapAlgHomMonoidHom_apply, map_pow, mapAlgHomMonoidHom_apply]

/-- The identity of the coefficient algebra induces the identity of the monoid of points. -/
@[simp]
theorem mapAlgHomMonoidHom_id :
    mapAlgHomMonoidHom (A := A) (AlgHom.id k R) = MonoidHom.id _ :=
  MonoidHom.ext fun x ↦ by simp

/-- The homomorphism of monoids of points induced by a composite of homomorphisms of coefficient
algebras is the composite of the induced homomorphisms. -/
theorem mapAlgHomMonoidHom_comp {R' R'' : Type u} [CommRing R'] [Algebra k R'] [CommRing R'']
    [Algebra k R''] (ψ : R →ₐ[k] R') (ψ' : R' →ₐ[k] R'') :
    mapAlgHomMonoidHom (A := A) (ψ'.comp ψ) =
      (mapAlgHomMonoidHom ψ').comp (mapAlgHomMonoidHom ψ) :=
  MonoidHom.ext fun x ↦ by simp

/-- The two functorialities commute: the homomorphism induced by a homomorphism of monoid schemes
is compatible with a change of coefficient algebra. -/
theorem mapMonoidHom_comp_mapAlgHomMonoidHom {R' : Type u} [CommRing R'] [Algebra k R']
    (g : A ⟶ B) [IsMonHom g] (ψ : R →ₐ[k] R') :
    (mapMonoidHom g).comp (mapAlgHomMonoidHom ψ) =
      (mapAlgHomMonoidHom (A := B) ψ).comp (mapMonoidHom (R := R) g) :=
  MonoidHom.ext fun x ↦ by simp [map_mapAlgHom]

section Section

open MonoidalCategory CartesianMonoidalCategory

variable (R A) in
/-- **Sections are points.** A section of `A` over `Spec k`, that is a morphism from the monoidal
unit of `Over (Spec k)`, gives an `R`-point of `A` for every `k`-algebra `R`, multiplicatively:
restriction of integral points (`TauCeti.GroupScheme.restrictIntegralPointsHom`) followed by the
identification of morphisms from `Spec R` with points. -/
noncomputable def sectionPointHom : (𝟙_ (Over (Spec (.of k))) ⟶ A) →* Points (R := R) A.hom :=
  (overHomMulEquiv R A).toMonoidHom.comp (GroupScheme.restrictIntegralPointsHom A R)

/-- The `R`-point of a section is the structure map of `Spec R` followed by the section. -/
@[simp]
theorem sectionPointHom_val (s : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    (sectionPointHom R A s).val = Spec.algebraMap k R ≫ s.left := by
  simp only [sectionPointHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    coe_overHomMulEquiv, overHomEquiv_apply_val, GroupScheme.restrictIntegralPointsHom_apply_left]

/-- The `k`-point of a section is its underlying morphism. -/
theorem sectionPointHom_self_val (s : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    (sectionPointHom k A s).val = s.left := by
  rw [sectionPointHom_val, show Spec.algebraMap k k = 𝟙 _ by simp [Spec.algebraMap],
    Category.id_comp]

/-- The point of a section composed with a morphism `f` is the image of its point under `f`. -/
@[simp]
theorem sectionPointHom_comp (s : 𝟙_ (Over (Spec (.of k))) ⟶ A) (f : A ⟶ B) :
    sectionPointHom R B (s ≫ f) = map f.left (Over.w f) (sectionPointHom R A s) :=
  Subtype.ext (by simp)

/-- Changing the coefficient algebra along `ψ` sends the `R`-point of a section to its
`R'`-point. -/
@[simp]
theorem mapAlgHom_sectionPointHom {R' : Type u} [CommRing R'] [Algebra k R'] (ψ : R →ₐ[k] R')
    (s : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    mapAlgHom ψ (sectionPointHom R A s) = sectionPointHom R' A s :=
  Subtype.ext <| by
    rw [mapAlgHom_val, sectionPointHom_val, sectionPointHom_val, ← Category.assoc]
    exact congrArg (· ≫ s.left) (Spec.map_algHom_comp_map_algebraMap ψ)

end Section

end Monoid

section Group

variable {A : Over (Spec (.of k))} [GrpObj A]

/-- **The group of points of a group scheme.** The `R`-points of a group scheme `A` over `Spec k`
form a group: the structure is that of the morphisms `Spec R ⟶ A` over `Spec k`. -/
noncomputable instance : Group (Points (R := R) A.hom) :=
  (overHomEquiv R A).symm.group

/-- The point of the inverse of a morphism from `Spec R` over `Spec k` is the inverse of its
point. -/
@[simp]
theorem overHomEquiv_inv (g : Over.mk (Spec.algebraMap k R) ⟶ A) :
    overHomEquiv R A g⁻¹ = (overHomEquiv R A g)⁻¹ :=
  map_inv (overHomMulEquiv R A) g

/-- The morphism over `Spec k` of the inverse of a point is the inverse of its morphism. -/
@[simp]
theorem overHomEquiv_symm_inv (x : Points (R := R) A.hom) :
    (overHomEquiv R A).symm x⁻¹ = ((overHomEquiv R A).symm x)⁻¹ :=
  map_inv (overHomMulEquiv R A).symm x

/-- The inverse of a point of a group scheme is the point followed by the inversion. -/
theorem inv_val (x : Points (R := R) A.hom) : x⁻¹.val = x.val ≫ ι[A].left := by
  rw [← overHomEquiv_symm_apply_left, overHomEquiv_symm_inv]
  simp [Hom.inv_def]

/-- The inverse of a morphism from a scheme over `Spec k` to a group scheme sends a point to the
inverse of its image. -/
@[simp]
theorem map_inv_left {X : Over (Spec (.of k))} (x : X ⟶ A) (q : Points (R := R) X.hom) :
    map x⁻¹.left (Over.w _) q = (map x.left (Over.w _) q)⁻¹ := by
  rw [← (overHomEquiv R X).apply_symm_apply q, ← overHomEquiv_comp, GrpObj.comp_inv,
    overHomEquiv_inv, overHomEquiv_comp]

/-- The quotient of two morphisms from a scheme over `Spec k` to a group scheme sends a point to
the quotient of its two images. -/
@[simp]
theorem map_div_left {X : Over (Spec (.of k))} (x y : X ⟶ A) (q : Points (R := R) X.hom) :
    map (x / y).left (Over.w _) q = map x.left (Over.w _) q / map y.left (Over.w _) q := by
  rw [div_eq_mul_inv, map_mul_left, map_inv_left, div_eq_mul_inv]

/-- The `n`-th power, for an integer `n`, of a morphism from a scheme over `Spec k` to a group
scheme sends a point to the `n`-th power of its image. -/
@[simp]
theorem map_zpow_left {X : Over (Spec (.of k))} (x : X ⟶ A) (n : ℤ) (q : Points (R := R) X.hom) :
    map (x ^ n).left (Over.w _) q = map x.left (Over.w _) q ^ n := by
  cases n <;> simp [zpow_negSucc]

/-- The inverse of a point of a group scheme is its image under the inversion. -/
theorem inv_eq_map_inv (x : Points (R := R) A.hom) :
    x⁻¹ = map ι[A].left (Over.w ι[A]) x :=
  Subtype.ext (by rw [inv_val, map_val])

/-- A change of coefficient algebra preserves inverses of points. -/
@[simp]
theorem mapAlgHom_inv {R' : Type u} [CommRing R'] [Algebra k R'] (ψ : R →ₐ[k] R')
    (x : Points (R := R) A.hom) :
    mapAlgHom ψ x⁻¹ = (mapAlgHom ψ x)⁻¹ := by
  rw [← mapAlgHomMonoidHom_apply, map_inv, mapAlgHomMonoidHom_apply]

/-- A change of coefficient algebra preserves quotients of points. -/
@[simp]
theorem mapAlgHom_div {R' : Type u} [CommRing R'] [Algebra k R'] (ψ : R →ₐ[k] R')
    (x y : Points (R := R) A.hom) :
    mapAlgHom ψ (x / y) = mapAlgHom ψ x / mapAlgHom ψ y := by
  rw [← mapAlgHomMonoidHom_apply, map_div, mapAlgHomMonoidHom_apply, mapAlgHomMonoidHom_apply]

/-- A change of coefficient algebra preserves integer powers of points. -/
@[simp]
theorem mapAlgHom_zpow {R' : Type u} [CommRing R'] [Algebra k R'] (ψ : R →ₐ[k] R')
    (x : Points (R := R) A.hom) (n : ℤ) :
    mapAlgHom ψ (x ^ n) = mapAlgHom ψ x ^ n := by
  rw [← mapAlgHomMonoidHom_apply, map_zpow, mapAlgHomMonoidHom_apply]

/-- The points of a commutative group scheme form a commutative group. -/
noncomputable instance [IsCommMonObj A] : CommGroup (Points (R := R) A.hom) where
  mul_comm := mul_comm

end Group

section AlgebraPoints

variable (G : Grp (Over (Spec (CommRingCat.of k))))

variable (R) in
/-- **Comparison with the functor of algebra-valued points.** The value at `R` of the functor
`TauCeti.GroupScheme.algebraPointsFunctor k G` of a group scheme `G` over `Spec k` is the group of
`R`-points of `G`. -/
noncomputable def algebraPointsMulEquiv :
    (GroupScheme.algebraPointsFunctor k G).obj (CommAlgCat.of k R) ≃* Points (R := R) G.X.hom :=
  -- Two definitional equalities make this typecheck: the object
  -- `(Spec (.of R)).asOver (Spec (.of k))` is `Over.mk (Spec.algebraMap k R)` (both are `Over.mk`
  -- of the structure morphism `Spec.map (algebraMap k R)`), and the group of the functor's value is
  -- Mathlib's `Hom.group` on morphisms into `G.X`, the group transported by `overHomMulEquiv`.
  -- Conjugating by `algSpecObjIsoOverMk` instead would add two identity isomorphisms to the
  -- statements of `algebraPointsMulEquiv_apply_val` and `algebraPointsMulEquiv_map`.
  overHomMulEquiv R G.X

/-- The point of an algebra-valued point has the same underlying morphism of schemes. -/
theorem algebraPointsMulEquiv_apply_val
    (p : (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of k)) ⟶ G.X) :
    (algebraPointsMulEquiv R G p).val = p.left :=
  overHomEquiv_apply_val p

/-- The comparison `algebraPointsMulEquiv` is natural in the coefficient algebra: the action of
the functor of algebra-valued points on a homomorphism `ψ` of `k`-algebras is the change of
coefficient algebra `mapAlgHom ψ` on points. -/
theorem algebraPointsMulEquiv_map {R' : Type u} [CommRing R'] [Algebra k R'] (ψ : R →ₐ[k] R')
    (p : (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of k)) ⟶ G.X) :
    algebraPointsMulEquiv R' G ((GroupScheme.algebraPointsFunctor k G).map (CommAlgCat.ofHom ψ) p) =
      mapAlgHom ψ (algebraPointsMulEquiv R G p) :=
  Subtype.ext (by
    simp only [mapAlgHom_val, algebraPointsMulEquiv_apply_val,
      GroupScheme.algebraPointsFunctor_map_apply, Over.comp_left, Scheme.Hom.asOver,
      OverClass.asOverHom_left, CommAlgCat.hom_ofHom]
    -- The two sides differ only in the instances `CommRing` and `Algebra k` on the carriers of
    -- `CommAlgCat.of k R` and `CommAlgCat.of k R'`, which unfold to those of `R` and `R'`.
    rfl)

end AlgebraPoints

end TauCeti.SchemePointTopology
