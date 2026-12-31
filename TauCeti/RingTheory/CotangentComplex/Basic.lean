/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Square
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.ExtendScalars.Comp
public import TauCeti.RingTheory.CotangentComplex.Model
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Homology.DerivedCategory.SingleHomology
import TauCeti.AlgebraicTopology.SimplicialObject.ExtraDegeneracy

/-!
# The cotangent complex of a homomorphism of commutative rings

For an algebra `B` over a commutative ring `A`, the cotangent complex `L_(B/A)` is the object
`Algebra.CotangentComplex A B` of the derived category of `B`-modules obtained by applying Kähler
differentials to the standard polynomial resolution `P• → B`. It is represented by the cochain
complex `Algebra.CotangentComplex.model A B`, whose term in degree `-n` is `B ⊗_(P_n) Ω_(P_n/A)`
and whose differential is the alternating sum of the maps induced by the faces of `P•`. The model
retains all the negative cohomology of `L_(B/A)`; no truncation is applied.

## Main definitions

* `Algebra.CotangentComplex A B`: the cotangent complex, in `DerivedCategory (ModuleCat B)`.
* `Algebra.CotangentComplex.model A B`: its differential model, a complex of flat `B`-modules in
  nonpositive degrees, and `Algebra.CotangentComplex.D`, the elements `1 ⊗ dx` which generate it.
* `Algebra.CotangentComplex.toKaehler`: the morphism from `L_(B/A)` to `Ω_(B/A)` in degree zero.
* `Algebra.CotangentComplex.homologyZeroIso`: the isomorphism `H⁰(L_(B/A)) ≅ Ω_(B/A)`.
* `Algebra.CotangentComplex.map`: for a commutative square of rings from `A → B` to `A' → B'`, the
  morphism from `L_(B/A)` to the restriction of scalars of `L_(B'/A')`.
* `Algebra.CotangentComplex.baseChangeMap`: the adjoint morphism `L_(B/A) ⊗^L_B B' ⟶ L_(B'/A')`.

## Main results

* `Algebra.CotangentComplex.isLE_zero`: `L_(B/A)` is connective, that is `≤ 0` for the canonical
  t-structure.
* `Algebra.CotangentComplex.isLE_neg_one`: if `B` is formally unramified over `A`, for instance a
  quotient of `A`, then `L_(B/A)` lies in degrees `≤ -1`.
* `Algebra.CotangentComplex.isIso_toKaehler_iff_quasiIso`: `toKaehler` is an isomorphism exactly
  when the differential model is a resolution of `Ω_(B/A)`.
* `Algebra.CotangentComplex.homologyπ_comp_homologyZeroIso_hom` and
  `Algebra.CotangentComplex.modelToKaehler_D`: the identification of `H⁰` sends the class of
  `1 ⊗ dx` to `d(ε x)`, for `ε : A[B] → B` the evaluation, so it preserves the universal derivation.
* `Algebra.CotangentComplex.model_d_D` and `Algebra.CotangentComplex.model_hom_ext`: the
  differential of the model sends `1 ⊗ dx` to the alternating sum of the `1 ⊗ d(δᵢ x)`, and
  morphisms out of the model are determined by their values on the elements `1 ⊗ dx`.
* `Algebra.CotangentComplex.modelMap_D`: on the model, the morphism induced by a square sends
  `1 ⊗ dx` to `1 ⊗ d(a_P x)`, where `a_P` is the induced map of standard resolutions.
* `Algebra.CotangentComplex.map_id`, `Algebra.CotangentComplex.map_comp`: identity squares induce
  identities, and composite squares induce composites, up to the comparisons of derived
  restrictions of scalars.
* `Algebra.CotangentComplex.baseChangeMap_id`, `Algebra.CotangentComplex.baseChangeMap_comp`: the
  identity and composition laws for `baseChangeMap`, through the identifications `M ⊗^L_B B ≅ M`
  and `M ⊗^L_B B'' ≅ (M ⊗^L_B B') ⊗^L_(B') B''`.
* `Algebra.CotangentComplex.baseChangeMap_eq`: since the model is K-flat, `L_(B/A) ⊗^L_B B'` is
  computed by the ordinary extension of scalars of the model, on which `baseChangeMap` is the map
  of complexes adjoint to the semilinear map of models.

## Implementation notes

The two sides of the morphism induced by a square live over different rings. The identity and
composition laws are proved first for `map`, whose target is a restriction of scalars, because
restriction of scalars is exact and is computed degreewise on complexes. The morphism
`baseChangeMap` is determined by `map` through the derived adjunction between extension and
restriction of scalars (`Algebra.CotangentComplex.homEquiv_baseChangeMap`), and its laws follow
from those of `map`.

## References

* The Stacks Project, Definition 92.3.2 (Tag 08PN), Lemma 92.4.5 (Tag 08QF) and Section 92.6
  (Tag 08QL).
* B. Bhatt and J. Lurie, *Absolute prismatic cohomology*, Appendix B, Construction B.1.
-/

public section

noncomputable section

open CategoryTheory Opposite SimplicialObject.Augmented TauCeti

universe w w' w'' u

namespace Algebra

namespace CotangentComplex

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The standard polynomial resolution of the `A`-algebra `B`: the terms are `A[B]`, `A[A[B]]`,
and so on. -/
abbrev resolution : SimplicialObject.Augmented (CommAlgCat.{u} A) :=
  (CommAlgCat.polynomialAugmentedResolution.{u, u} A).obj (.of A B)

/-- The augmentation `P_n → B` of the standard polynomial resolution in degree `n`, with target
written as `B`, so that its values act on `B`-modules. -/
abbrev resolutionAugmentation (n : ℕ) : (resolution A B).left.obj (op (.mk n)) →ₐ[A] B :=
  (resolution A B).augmentation (op (.mk n))

/-- The augmentation `A[B] → B` of the standard resolution is surjective. -/
lemma resolutionAugmentation_zero_surjective :
    Function.Surjective (resolutionAugmentation A B 0) :=
  (CommAlgCat.polynomialResolutionExtraDegeneracy.{u, u} A
    (.of A B)).hom_app_zero_surjective_of_forget

variable {A B} in
/-- Every element of the kernel of the augmentation `A[B] → B` of the standard resolution is `d₀ q`
for some `q` with `d₁ q = 0`. -/
lemma exists_resolution_δ_zero_eq_of_augmentation_eq_zero
    (t : (resolution A B).left.obj (op (.mk 0))) (ht : resolutionAugmentation A B 0 t = 0) :
    ∃ q, ((resolution A B).left.δ (n := 0) 0).hom q = t ∧
      ((resolution A B).left.δ (n := 0) 1).hom q = 0 :=
  (CommAlgCat.polynomialResolutionExtraDegeneracy.{u, u} A
    (.of A B)).exists_δ_zero_eq_of_hom_app_eq_zero ht

variable {A B} in
/-- Every element `q` of the standard resolution in simplicial degree one with both faces zero is
`d₀ t` for some `t` with `d₁ t = d₂ t = 0`. -/
lemma exists_resolution_δ_zero_eq_of_δ_eq_zero (q : (resolution A B).left.obj (op (.mk 1)))
    (h₀ : ((resolution A B).left.δ (n := 0) 0).hom q = 0)
    (h₁ : ((resolution A B).left.δ (n := 0) 1).hom q = 0) :
    ∃ t, ((resolution A B).left.δ (n := 1) 0).hom t = q ∧
      ((resolution A B).left.δ (n := 1) 1).hom t = 0 ∧
        ((resolution A B).left.δ (n := 1) 2).hom t = 0 :=
  have ⟨t, ht, ht'⟩ := (CommAlgCat.polynomialResolutionExtraDegeneracy.{u, u} A
    (.of A B)).exists_δ_zero_eq_of_δ_eq_zero (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
  ⟨t, ht, ht' 0, ht' 1⟩

/-- **The differential model** of the cotangent complex: the alternating face map complex of
`[n] ↦ B ⊗_(P_n) Ω_(P_n/A)`, for `P• → B` the standard polynomial resolution, with simplicial
degree `n` in cohomological degree `-n`. The body is exposed so that the model, its generators
and its maps are identified with those of the complex of differentials of the resolution
(`model_def`, `D_def`, `modelToKaehler_def`, `modelMap_def`). -/
@[expose] def model : CochainComplex (ModuleCat.{u} B) ℤ :=
  (resolution A B).differentialsComplex

lemma model_def : model A B = (resolution A B).differentialsComplex := (rfl)

/-- The element `1 ⊗ dx` of the term `B ⊗_(P_n) Ω_(P_n/A)` in degree `-n` of the model, for `P_n`
the `n`-th term of the standard polynomial resolution. -/
def D (n : ℕ) (x : (resolution A B).left.obj (op (.mk n))) : (model A B).X (-n) :=
  differentialsComplex.D (resolution A B) n x

lemma D_def (n : ℕ) (x : (resolution A B).left.obj (op (.mk n))) :
    D A B n x = differentialsComplex.D (resolution A B) n x := (rfl)

section D

variable {A B} (n : ℕ) (x y : (resolution A B).left.obj (op (.mk n)))

@[simp]
lemma D_add : D A B n (x + y) = D A B n x + D A B n y :=
  differentialsComplex.D_add ..

@[simp]
lemma D_sub : D A B n (x - y) = D A B n x - D A B n y :=
  differentialsComplex.D_sub ..

@[simp]
lemma D_zero : D A B n 0 = 0 :=
  differentialsComplex.D_zero ..

/-- The Leibniz rule for `x ↦ 1 ⊗ dx`, where `P_n` acts on `B` through the augmentation. -/
lemma D_mul : D A B n (x * y) =
    resolutionAugmentation A B n x • D A B n y + resolutionAugmentation A B n y • D A B n x :=
  differentialsComplex.D_mul ..

@[simp]
lemma D_algebraMap (r : A) :
    D A B n (algebraMap A ((resolution A B).left.obj (op (.mk n))) r) = 0 :=
  differentialsComplex.D_algebraMap ..

/-- The differential of the model is the alternating sum of the maps induced by the faces of the
standard resolution: it sends `1 ⊗ dx` in degree `-(n + 1)` to `∑ᵢ (-1)ⁱ (1 ⊗ d(δᵢ x))`. -/
lemma model_d_D (x : (resolution A B).left.obj (op (.mk (n + 1)))) :
    ((model A B).d (-(n + 1 : ℕ)) (-n)).hom (D A B (n + 1) x) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • D A B n (((resolution A B).left.δ i).hom x) :=
  differentialsComplex.d_D ..

variable {n} in
/-- Morphisms out of the model are determined by the images of the elements `1 ⊗ dx` in all
degrees. -/
@[ext]
lemma model_hom_ext {K : CochainComplex (ModuleCat.{u} B) ℤ} {f g : model A B ⟶ K}
    (h : ∀ (n : ℕ) (x : (resolution A B).left.obj (op (.mk n))),
      (f.f (-n)).hom (D A B n x) = (g.f (-n)).hom (D A B n x)) : f = g :=
  differentialsComplex.hom_ext h

end D

/-- The model is concentrated in nonpositive degrees. -/
instance isStrictlyLE_model : (model A B).IsStrictlyLE 0 :=
  (resolution A B).isStrictlyLE_differentialsComplex

/-- The terms of the model are flat: they are extensions of scalars of the free modules of
differentials of polynomial algebras. -/
instance flat_model_X (i : ℤ) : Module.Flat B ((model A B).X i) :=
  (resolution A B).flat_differentialsComplex_X
    (fun _ ↦ tensorDifferentials.flat_mvPolynomial (B := B) _) i

/-- The model is K-flat, being bounded above with flat terms. -/
instance isKFlat_model : (model A B).IsKFlat :=
  CochainComplex.isKFlat_of_boundedAbove_flat_moduleCat _ 0 fun _ ↦ inferInstance

/-! ### Degree zero of the model -/

variable {A B} in
/-- The augmentation of the standard resolution evaluates the variables. -/
lemma augmentation_zero (x : MvPolynomial B A) :
    resolutionAugmentation A B 0 x = MvPolynomial.aeval (_root_.id : B → B) x :=
  congrArg (fun f ↦ f x)
    (CommAlgCat.polynomialAugmentedResolution_hom_app_zero_hom.{u, u} A (.of A B))

private lemma δ_zero_apply (x : MvPolynomial (MvPolynomial B A) A) :
    ((resolution A B).left.δ (n := 0) 0).hom x =
      MvPolynomial.aeval (_root_.id : MvPolynomial B A → MvPolynomial B A) x :=
  congrArg (fun f : MvPolynomial (MvPolynomial B A) A →ₐ[A] MvPolynomial B A ↦ f x)
    (CommAlgCat.polynomialSimplicialResolution_δ_zero_hom.{u, u} A (.of A B))

private lemma δ_one_apply (x : MvPolynomial (MvPolynomial B A) A) :
    ((resolution A B).left.δ (n := 0) 1).hom x =
      MvPolynomial.rename (MvPolynomial.aeval (R := A) (_root_.id : B → B)) x :=
  congrArg (fun f : MvPolynomial (MvPolynomial B A) A →ₐ[A] MvPolynomial B A ↦ f x)
    (CommAlgCat.polynomialSimplicialResolution_δ_one_hom.{u, u} A (.of A B))

/-- The differential into degree zero sends `1 ⊗ dX_p`, for `p` in `A[B]`, to `1 ⊗ dp - 1 ⊗ dX_b`,
where `b` is the value of `p` in `B`. -/
lemma model_d_D_X (p : MvPolynomial B A) :
    ((model A B).d (-1) 0).hom (D A B 1 (MvPolynomial.X p : MvPolynomial (MvPolynomial B A) A)) =
      D A B 0 p - D A B 0 (MvPolynomial.X (MvPolynomial.aeval (_root_.id : B → B) p) :
        MvPolynomial B A) := by
  have h₀ : MvPolynomial.aeval (_root_.id : MvPolynomial B A → MvPolynomial B A)
      (MvPolynomial.X p : MvPolynomial (MvPolynomial B A) A) = p := MvPolynomial.aeval_X _ _
  have h₁ : MvPolynomial.rename (MvPolynomial.aeval (R := A) (_root_.id : B → B))
      (MvPolynomial.X p : MvPolynomial (MvPolynomial B A) A) =
        MvPolynomial.X (MvPolynomial.aeval (_root_.id : B → B) p) := MvPolynomial.rename_X _ _
  exact (differentialsComplex.d_neg_one_zero (P := resolution A B) _).trans
    (congrArg₂ (· - ·) (congrArg (D A B 0) ((δ_zero_apply A B _).trans h₀))
      (congrArg (D A B 0) ((δ_one_apply A B _).trans h₁)))

/-- The augmentation of the model: the morphism to `Ω_(B/A)` in degree zero sending `1 ⊗ dx` to
`d(ε x)`, for `ε : A[B] → B` the evaluation. -/
def modelToKaehler : model A B ⟶
    (HomologicalComplex.single _ (.up ℤ) 0).obj (ModuleCat.of B Ω[B⁄A]) :=
  (resolution A B).toKaehler

lemma modelToKaehler_def : modelToKaehler A B = (resolution A B).toKaehler := (rfl)

/-- In degree zero, `modelToKaehler` sends `1 ⊗ dx` to `d(ε x)`; in particular it sends
`1 ⊗ dX_b` to `db`. -/
lemma modelToKaehler_D (x : MvPolynomial B A) :
    ((modelToKaehler A B).f 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).hom).hom
      (D A B 0 x) = KaehlerDifferential.D A B (MvPolynomial.aeval (_root_.id : B → B) x) :=
  ((resolution A B).toKaehler_D x).trans
    (congrArg (KaehlerDifferential.D A B) (augmentation_zero x))

/-- The augmentation of the model induces an isomorphism on cohomology in degree zero. -/
instance quasiIsoAt_modelToKaehler : QuasiIsoAt (modelToKaehler A B) 0 :=
  (resolution A B).quasiIsoAt_toKaehler (resolutionAugmentation_zero_surjective A B)
    exists_resolution_δ_zero_eq_of_augmentation_eq_zero

/-! ### Functoriality of the model -/

section modelMap

variable {A B} {A' B' : Type u} [CommRing A'] [CommRing B'] [Algebra A' B']
  {A'' B'' : Type u} [CommRing A''] [CommRing B''] [Algebra A'' B'']
  (a : A →+* A') (b : B →+* B') (h : b.comp (algebraMap A B) = (algebraMap A' B').comp a)
  (a' : A' →+* A'') (b' : B' →+* B'')
  (h' : b'.comp (algebraMap A' B') = (algebraMap A'' B'').comp a')

/-- The morphism of standard resolutions induced by a commutative square of rings. -/
abbrev resolutionMap : (toCommRingCat A).obj (resolution A B) ⟶
    (toCommRingCat A').obj (resolution A' B') :=
  PolynomialResolution.squareMap (B := .of A B) (C := .of A' B') a b h

/-- The map of models induced by a commutative square of rings, semilinear along `b`. It sends
`t ⊗ dx` to `b(t) ⊗ d(a_P(x))`, where `a_P` is the induced map of standard resolutions. -/
def modelMap : model A B ⟶
    ((ModuleCat.restrictScalars.{u} b).mapHomologicalComplex (.up ℤ)).obj (model A' B') :=
  differentialsComplexMap
    (PolynomialResolution.isOver_squareMap (B := .of A B) (C := .of A' B') a b h)

lemma modelMap_def : modelMap a b h = differentialsComplexMap
    (PolynomialResolution.isOver_squareMap (B := .of A B) (C := .of A' B') a b h) := (rfl)

/-- The map of models sends `1 ⊗ dx` in degree `-n` to `1 ⊗ d(a_P x)`, where `a_P` is the induced
map of standard resolutions. -/
lemma modelMap_D (n : ℕ) (x : (resolution A B).left.obj (op (.mk n))) :
    ((modelMap a b h).f (-n)).hom (D A B n x) =
      D A' B' n (ringMap (resolutionMap a b h) (op (.mk n)) x) :=
  differentialsComplexMap_D ..

/-- The identity square induces the identity of the model. -/
lemma modelMap_id (h : (RingHom.id B).comp (algebraMap A B) =
      (algebraMap A B).comp (RingHom.id A)) :
    modelMap (RingHom.id A) (RingHom.id B) h ≫ (NatTrans.mapHomologicalComplex
      (ModuleCat.restrictScalarsId B).hom (.up ℤ)).app (model A B) = 𝟙 _ :=
  differentialsComplexMap_id (PolynomialResolution.squareMap_id (B := .of A B) h) _

/-- A composite of commutative squares induces the composite of the maps of models. -/
lemma modelMap_comp (h'' : (b'.comp b).comp (algebraMap A B) =
      (algebraMap A'' B'').comp (a'.comp a)) :
    modelMap (a'.comp a) (b'.comp b) h'' ≫ (NatTrans.mapHomologicalComplex
      (ModuleCat.restrictScalarsComp.{u} b b').hom (.up ℤ)).app (model A'' B'') =
    modelMap a b h ≫ ((ModuleCat.restrictScalars.{u} b).mapHomologicalComplex
      (.up ℤ)).map (modelMap a' b' h') :=
  differentialsComplexMap_comp (PolynomialResolution.squareMap_comp (B := .of A B) (C := .of A' B')
    (D := .of A'' B'') a b a' b' h h' h'') _ _ _

end modelMap

end CotangentComplex

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [HasDerivedCategory.{w} (ModuleCat.{u} B)]

/-- **The cotangent complex** `L_(B/A)` of an `A`-algebra `B`: the object of the derived category of
`B`-modules represented by the alternating face map complex of `[n] ↦ B ⊗_(P_n) Ω_(P_n/A)`, for
`P• → B` the standard polynomial resolution of `B` over `A`. The body is exposed so that morphisms
of complexes out of the model induce morphisms out of `L_(B/A)`. -/
@[expose] def CotangentComplex : DerivedCategory (ModuleCat.{u} B) :=
  DerivedCategory.Q.obj (CotangentComplex.model A B)

namespace CotangentComplex

lemma _root_.Algebra.cotangentComplex_def :
    CotangentComplex A B = DerivedCategory.Q.obj (model A B) := (rfl)

/-- The cohomology of the cotangent complex vanishes in positive degrees. -/
lemma isZero_homology_of_pos {n : ℤ} (hn : 0 < n) :
    Limits.IsZero ((DerivedCategory.homologyFunctor _ n).obj (CotangentComplex A B)) :=
  (((model A B).exactAt_of_isLE 0 n hn).isZero_homology).of_iso
    ((DerivedCategory.homologyFunctorFactors _ n).app (model A B))

/-- The cotangent complex is connective: it lies in degrees `≤ 0` for the canonical t-structure. -/
instance isLE_zero : (CotangentComplex A B).IsLE 0 :=
  inferInstanceAs ((DerivedCategory.Q.obj (model A B)).IsLE 0)

/-! ### Degree zero -/

/-- The morphism from the cotangent complex `L_(B/A)` to `Ω_(B/A)` in degree zero. On the
differential model it is `modelToKaehler`, sending `1 ⊗ dx` to `d(ε x)`. -/
def toKaehler : CotangentComplex A B ⟶
    (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of B Ω[B⁄A]) :=
  DerivedCategory.Q.map (modelToKaehler A B) ≫
    (DerivedCategory.singleFunctorIsoCompQ _ 0).inv.app _

lemma toKaehler_def : toKaehler A B = DerivedCategory.Q.map (modelToKaehler A B) ≫
    (DerivedCategory.singleFunctorIsoCompQ _ 0).inv.app _ := (rfl)

/-- The cotangent complex is `Ω_(B/A)` in degree zero, by the morphism `toKaehler`, exactly when the
differential model is a resolution of `Ω_(B/A)`. -/
theorem isIso_toKaehler_iff_quasiIso : IsIso (toKaehler A B) ↔ QuasiIso (modelToKaehler A B) := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, toKaehler_def]
  exact isIso_comp_right_iff _ _

/-- The morphism `toKaehler` induces an isomorphism on cohomology in degree zero. -/
instance isIso_homologyFunctor_map_toKaehler :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).map (toKaehler A B)) := by
  have : IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).map
      (DerivedCategory.Q.map (modelToKaehler A B))) :=
    (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) 0)
      (modelToKaehler A B)).2 (inferInstanceAs (IsIso
        (HomologicalComplex.homologyMap (modelToKaehler A B) 0)))
  -- The cotangent complex is by definition the image of the model in the derived category.
  change IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).map
    (X := DerivedCategory.Q.obj (model A B)) (DerivedCategory.Q.map (modelToKaehler A B) ≫ _))
  rw [Functor.map_comp]
  infer_instance

/-- **The cohomology of the cotangent complex in degree zero** is the module of Kähler
differentials. The isomorphism is induced by `toKaehler`, so on the differential model it sends
the class of `1 ⊗ dX_b` to `db`. -/
def homologyZeroIso :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).obj (CotangentComplex A B) ≅
      ModuleCat.of B Ω[B⁄A] :=
  asIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).map (toKaehler A B)) ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} B) 0).app _

lemma homologyZeroIso_hom : (homologyZeroIso A B).hom =
    (DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).map (toKaehler A B) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} B) 0).hom.app _ := (rfl)

/-- **The identification of `H⁰` preserves the universal derivation.** Every element of degree zero
of the model is a cocycle, and `homologyZeroIso` is `modelToKaehler` on cocycles. By
`modelToKaehler_D` it sends the class of `1 ⊗ dx` to `d(ε x)`. -/
lemma homologyπ_comp_homologyZeroIso_hom :
    (model A B).homologyπ 0 ≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) 0).inv.app (model A B) ≫
          (homologyZeroIso A B).hom =
      (model A B).iCycles 0 ≫ (modelToKaehler A B).f 0 ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).hom :=
  DerivedCategory.homologyπ_comp_homologyFunctor_map_single 0 (modelToKaehler A B)

/-- If `A → B` is surjective, then the cohomology of the cotangent complex in degree zero
vanishes. -/
lemma isZero_homology_zero_of_surjective (h : Function.Surjective (algebraMap A B)) :
    Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).obj
      (CotangentComplex A B)) := by
  have : Subsingleton Ω[B⁄A] := KaehlerDifferential.subsingleton_of_surjective A B h
  exact (ModuleCat.isZero_of_subsingleton _).of_iso (homologyZeroIso A B)

/-- If `B` is formally unramified over `A`, for instance a quotient of `A`, then the cotangent
complex `L_(B/A)` lies in degrees `≤ -1`: it is connective and its cohomology in degree zero is
`Ω_(B/A) = 0`. -/
instance isLE_neg_one [FormallyUnramified A B] : (CotangentComplex A B).IsLE (-1) := by
  refine (DerivedCategory.isLE_iff _ _).2 fun n hn ↦ ?_
  obtain hn | rfl := (Int.add_one_le_iff.2 hn).lt_or_eq
  · exact isZero_homology_of_pos A B hn
  · exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of B Ω[B⁄A])).of_iso (homologyZeroIso A B)

/-! ### Functoriality -/

section map

variable {A B} {A' B' : Type u} [CommRing A'] [CommRing B'] [Algebra A' B']
  [HasDerivedCategory.{w'} (ModuleCat.{u} B')]
  {A'' B'' : Type u} [CommRing A''] [CommRing B''] [Algebra A'' B'']
  [HasDerivedCategory.{w''} (ModuleCat.{u} B'')]
  (a : A →+* A') (b : B →+* B') (h : b.comp (algebraMap A B) = (algebraMap A' B').comp a)
  (a' : A' →+* A'') (b' : B' →+* B'')
  (h' : b'.comp (algebraMap A' B') = (algebraMap A'' B'').comp a')

/-- The morphism of cotangent complexes induced by a commutative square of rings, from `L_(B/A)`
to the restriction of scalars of `L_(B'/A')` along `b : B →+* B'`. -/
def map : CotangentComplex A B ⟶
    (ModuleCat.restrictScalars.{u} b).mapDerivedCategory.obj (CotangentComplex A' B') :=
  DerivedCategory.Q.map (modelMap a b h) ≫
    (ModuleCat.restrictScalars.{u} b).mapDerivedCategoryFactors.inv.app (model A' B')

lemma map_def : map a b h = DerivedCategory.Q.map (modelMap a b h) ≫
    (ModuleCat.restrictScalars.{u} b).mapDerivedCategoryFactors.inv.app (model A' B') := (rfl)

/-- The identity square induces the identity of the cotangent complex, up to the comparison of
restriction of scalars along the identity with the identity. -/
lemma map_id (h : (RingHom.id B).comp (algebraMap A B) =
      (algebraMap A B).comp (RingHom.id A)) :
    map (RingHom.id A) (RingHom.id B) h =
      (restrictScalarsIdMapDerivedCategoryIso B).inv.app (CotangentComplex A B) := by
  rw [← cancel_mono ((restrictScalarsIdMapDerivedCategoryIso B).hom.app (CotangentComplex A B)),
    Iso.inv_hom_id_app]
  simpa only [map_def, restrictScalarsIdMapDerivedCategoryIso_def,
    NatIso.mapDerivedCategoryToId_hom, NatTrans.comp_app, Functor.id_obj, CotangentComplex] using
    Functor.Q_map_comp_mapDerivedCategoryIdIso_hom_app (ModuleCat.restrictScalarsId B).hom _
      (modelMap_id h)

/-- A composite of commutative squares induces the composite of the morphisms of cotangent
complexes. -/
lemma map_comp (h'' : (b'.comp b).comp (algebraMap A B) =
      (algebraMap A'' B'').comp (a'.comp a)) :
    map (a'.comp a) (b'.comp b) h'' =
      map a b h ≫ (ModuleCat.restrictScalars.{u} b).mapDerivedCategory.map (map a' b' h') ≫
        (b.restrictScalarsCompMapDerivedCategoryIso b').inv.app _ := by
  rw [RingHom.restrictScalarsCompMapDerivedCategoryIso_inv, NatTrans.comp_app]
  exact Functor.Q_map_comp_mapDerivedCategoryFactors_inv_app_eq
    (ModuleCat.restrictScalarsComp.{u} b b') _ _ _ (modelMap_comp a b h a' b' h' h'')

/-- **The base change morphism of a square.** A commutative square of rings from `A → B` to
`A' → B'` induces a morphism `L_(B/A) ⊗^L_B B' ⟶ L_(B'/A')`. It is adjoint to `map`; its identity
and composition laws are `baseChangeMap_id` and `baseChangeMap_comp`. -/
def baseChangeMap :
    (derivedExtendScalars b).obj (CotangentComplex A B) ⟶ CotangentComplex A' B' :=
  ((derivedExtendScalarsAdj b).homEquiv _ _).symm (map a b h)

lemma homEquiv_baseChangeMap :
    (derivedExtendScalarsAdj b).homEquiv _ _ (baseChangeMap a b h) = map a b h :=
  Equiv.apply_symm_apply _ _

/-- **The identity law for the base change morphism.** The identity square induces the
identification `L_(B/A) ⊗^L_B B ≅ L_(B/A)`. -/
@[simp]
lemma baseChangeMap_id (h : (RingHom.id B).comp (algebraMap A B) =
      (algebraMap A B).comp (RingHom.id A)) :
    baseChangeMap (RingHom.id A) (RingHom.id B) h =
      (derivedExtendScalarsId B).hom.app (CotangentComplex A B) := by
  apply ((derivedExtendScalarsAdj (RingHom.id B)).homEquiv _ _).injective
  exact (homEquiv_baseChangeMap ..).trans
    ((map_id h).trans (homEquiv_derivedExtendScalarsId_hom_app ..).symm)

/-- **The composition law for the base change morphism.** Through the identification of
`L_(B/A) ⊗^L_B B''` with `(L_(B/A) ⊗^L_B B') ⊗^L_(B') B''`, the morphism induced by a composite
square is the base change of the morphism induced by the first square, followed by the morphism
induced by the second. -/
lemma baseChangeMap_comp (h'' : (b'.comp b).comp (algebraMap A B) =
      (algebraMap A'' B'').comp (a'.comp a)) :
    baseChangeMap (a'.comp a) (b'.comp b) h'' =
      (derivedExtendScalarsComp b b').hom.app (CotangentComplex A B) ≫
        (derivedExtendScalars b').map (baseChangeMap a b h) ≫ baseChangeMap a' b' h' := by
  apply ((derivedExtendScalarsAdj (b'.comp b)).homEquiv _ _).injective
  rw [homEquiv_derivedExtendScalarsComp_hom_app_comp]
  simp only [homEquiv_baseChangeMap, map_comp a b h a' b' h' h'']

/-- The `B'`-linear map of complexes adjoint to `modelMap`, in degree `-n` the map
`B' ⊗_B (B ⊗_(P_n) Ω_(P_n/A)) ⟶ B' ⊗_(P'_n) Ω_(P'_n/A')`. -/
def modelBaseChangeMap : (complexBaseChange b).obj (model A B) ⟶ model A' B' :=
  (((ModuleCat.extendRestrictScalarsAdj b).mapHomologicalComplex (.up ℤ)).homEquiv _ _).symm
    (modelMap a b h)

omit [HasDerivedCategory.{w} (ModuleCat.{u} B)] [HasDerivedCategory.{w'} (ModuleCat.{u} B')] in
lemma modelBaseChangeMap_def : modelBaseChangeMap a b h =
    (((ModuleCat.extendRestrictScalarsAdj b).mapHomologicalComplex (.up ℤ)).homEquiv _ _).symm
      (modelMap a b h) := (rfl)

open scoped ChangeOfRings in
omit [HasDerivedCategory.{w} (ModuleCat.{u} B)] [HasDerivedCategory.{w'} (ModuleCat.{u} B')] in
/-- In degree `-n`, `modelBaseChangeMap` sends `1 ⊗ (1 ⊗ dx)` to `1 ⊗ d(a_P x)`, where `a_P` is the
induced map of standard resolutions. -/
lemma modelBaseChangeMap_D (n : ℕ) (x : (resolution A B).left.obj (op (.mk n))) :
    ((modelBaseChangeMap a b h).f (-n)).hom ((1 : B') ⊗ₜ[B, b] D A B n x) =
      D A' B' n (ringMap (resolutionMap a b h) (op (.mk n)) x) := by
  rw [modelBaseChangeMap, Adjunction.mapHomologicalComplex_homEquiv_symm_f,
    ModuleCat.extendRestrictScalarsAdj_homEquiv_symm_apply_one_tmul]
  exact modelMap_D a b h n x

/-- The model of `B` is K-flat, so `L_(B/A) ⊗^L_B B'` is computed by extending the scalars of the
model degreewise. Under this identification `baseChangeMap` is the map of complexes adjoint to
`modelMap`. -/
lemma baseChangeMap_eq : baseChangeMap a b h =
    (derivedExtendScalarsKFlatIso b (model A B)).hom ≫
      DerivedCategory.Q.map (modelBaseChangeMap a b h) :=
  derivedExtendScalarsAdj_homEquiv_symm_Q_map_comp _ _

end map

end CotangentComplex

end Algebra
