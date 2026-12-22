/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Square
public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
public import TauCeti.RingTheory.CotangentComplex.Model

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
  nonpositive degrees, and `Algebra.CotangentComplex.d`, the elements `1 ⊗ dx` which generate it.
* `Algebra.CotangentComplex.toKaehler`: the morphism from `L_(B/A)` to `Ω_(B/A)` in degree zero.
* `Algebra.CotangentComplex.homologyZeroIso`: the isomorphism `H⁰(L_(B/A)) ≅ Ω_(B/A)`.
* `Algebra.CotangentComplex.map`: for a commutative square of rings from `A → B` to `A' → B'`, the
  morphism from `L_(B/A)` to the restriction of scalars of `L_(B'/A')`.
* `Algebra.CotangentComplex.baseChangeMap`: the adjoint morphism `L_(B/A) ⊗^L_B B' ⟶ L_(B'/A')`.

## Main results

* `Algebra.CotangentComplex.homologyπ_comp_homologyZeroIso_hom` and
  `Algebra.CotangentComplex.modelToKaehler_d`: the identification of `H⁰` sends the class of
  `1 ⊗ dx` to `d(ε x)`, for `ε : A[B] → B` the evaluation, so it preserves the universal derivation.
* `Algebra.CotangentComplex.modelMap_d`: on the model, the morphism induced by a square sends
  `1 ⊗ dx` to `1 ⊗ d(a_P x)`, where `a_P` is the induced map of standard resolutions.
* `Algebra.CotangentComplex.map_id`, `Algebra.CotangentComplex.map_comp`: identity squares induce
  identities, and composite squares induce composites.
* `Algebra.CotangentComplex.baseChangeMap_eq`: since the model is K-flat, `L_(B/A) ⊗^L_B B'` is
  computed by the ordinary extension of scalars of the model, on which `baseChangeMap` is the map
  of complexes adjoint to the semilinear map of models.

## Implementation notes

The two sides of the morphism induced by a square live over different rings. The identity and
composition laws are stated for `map`, whose target is a restriction of scalars, because restriction
of scalars is exact and its functoriality in the ring is available on derived categories. The
morphism `baseChangeMap` is determined by `map` through the derived adjunction between extension
and restriction of scalars (`Algebra.CotangentComplex.homEquiv_baseChangeMap`).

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

/-- **The differential model** of the cotangent complex: the alternating face map complex of
`[n] ↦ B ⊗_(P_n) Ω_(P_n/A)`, for `P• → B` the standard polynomial resolution, with simplicial
degree `n` in cohomological degree `-n`. -/
def model : CochainComplex (ModuleCat.{u} B) ℤ :=
  (resolution A B).differentialsComplex

/-- The element `1 ⊗ dx` of the term `B ⊗_(P_n) Ω_(P_n/A)` in degree `-n` of the model, for `P_n`
the `n`-th term of the standard polynomial resolution. -/
def d (n : ℕ) (x : (resolution A B).left.obj (op (.mk n))) : (model A B).X (-n) :=
  differentialsComplex.d (resolution A B) n x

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
    (resolution A B).augmentation (op (.mk 0)) x = MvPolynomial.aeval (_root_.id : B → B) x :=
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
lemma model_d_X (p : MvPolynomial B A) :
    ((model A B).d (-1) 0).hom (d A B 1 (MvPolynomial.X p : MvPolynomial (MvPolynomial B A) A)) =
      d A B 0 p - d A B 0 (MvPolynomial.X (MvPolynomial.aeval (_root_.id : B → B) p) :
        MvPolynomial B A) := by
  have h₀ : MvPolynomial.aeval (_root_.id : MvPolynomial B A → MvPolynomial B A)
      (MvPolynomial.X p : MvPolynomial (MvPolynomial B A) A) = p := MvPolynomial.aeval_X _ _
  have h₁ : MvPolynomial.rename (MvPolynomial.aeval (R := A) (_root_.id : B → B))
      (MvPolynomial.X p : MvPolynomial (MvPolynomial B A) A) =
        MvPolynomial.X (MvPolynomial.aeval (_root_.id : B → B) p) := MvPolynomial.rename_X _ _
  exact (differentialsComplex.d_neg_one_zero (P := resolution A B) _).trans
    (congrArg₂ (· - ·) (congrArg (d A B 0) ((δ_zero_apply A B _).trans h₀))
      (congrArg (d A B 0) ((δ_one_apply A B _).trans h₁)))

/-- The augmentation of the model: the morphism to `Ω_(B/A)` in degree zero sending `1 ⊗ dx` to
`d(ε x)`, for `ε : A[B] → B` the evaluation. -/
def modelToKaehler : model A B ⟶
    (HomologicalComplex.single _ (.up ℤ) 0).obj (ModuleCat.of B Ω[B⁄A]) :=
  (resolution A B).toKaehler

/-- In degree zero, `modelToKaehler` sends `1 ⊗ dx` to `d(ε x)`; in particular it sends
`1 ⊗ dX_b` to `db`. -/
lemma modelToKaehler_d (x : MvPolynomial B A) :
    ((modelToKaehler A B).f 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).hom).hom
      (d A B 0 x) = KaehlerDifferential.D A B (MvPolynomial.aeval (_root_.id : B → B) x) :=
  ((resolution A B).toKaehler_d x).trans
    (congrArg (KaehlerDifferential.D A B) (augmentation_zero x))

/-- The augmentation of the model induces an isomorphism on cohomology in degree zero. -/
instance quasiIsoAt_modelToKaehler : QuasiIsoAt (modelToKaehler A B) 0 := by
  have hX (b : B) : MvPolynomial.aeval (_root_.id : B → B) (MvPolynomial.X b : MvPolynomial B A) =
      b := MvPolynomial.aeval_X _ _
  refine (resolution A B).quasiIsoAt_toKaehler
    (fun b ↦ ⟨(MvPolynomial.X b : MvPolynomial B A), (augmentation_zero _).trans (hX b)⟩)
    fun (t : MvPolynomial B A) ht ↦ ?_
  -- The element `X_t - X_0` of `A[A[B]]` has faces `t - 0` and `X_(ε t) - X_(ε 0) = 0`.
  have ht' : MvPolynomial.aeval (_root_.id : B → B) t = 0 := (augmentation_zero t).symm.trans ht
  let q : MvPolynomial (MvPolynomial B A) A := MvPolynomial.X t - MvPolynomial.X 0
  have h₀ : MvPolynomial.aeval (_root_.id : MvPolynomial B A → MvPolynomial B A) q = t := by
    simp [q]
  have h₁ : MvPolynomial.rename (MvPolynomial.aeval (R := A) (_root_.id : B → B)) q = 0 := by
    simp [q, ht']
  exact ⟨q, (δ_zero_apply A B q).trans h₀, (δ_one_apply A B q).trans h₁⟩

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

lemma isOver_resolutionMap : IsOver (resolutionMap a b h) a b :=
  ⟨PolynomialResolution.squareMap_left_algebraMap (B := .of A B) (C := .of A' B') a b h,
    congrArg CommRingCat.Hom.hom (PolynomialResolution.squareMap_right
      (B := .of A B) (C := .of A' B') a b h)⟩

/-- The map of models induced by a commutative square of rings, semilinear along `b`. It sends
`t ⊗ dx` to `b(t) ⊗ d(a_P(x))`, where `a_P` is the induced map of standard resolutions. -/
def modelMap : model A B ⟶
    ((ModuleCat.restrictScalars.{u} b).mapHomologicalComplex (.up ℤ)).obj (model A' B') :=
  differentialsComplexMap (isOver_resolutionMap a b h)

lemma modelMap_d (n : ℕ) (x : (resolution A B).left.obj (op (.mk n))) :
    ((modelMap a b h).f (-n)).hom (d A B n x) =
      d A' B' n (ringMap (resolutionMap a b h) (op (.mk n)) x) :=
  differentialsComplexMap_d ..

/-- The identity square induces the identity of the model. -/
lemma modelMap_id (h : (RingHom.id B).comp (algebraMap A B) =
      (algebraMap A B).comp (RingHom.id A)) :
    modelMap (RingHom.id A) (RingHom.id B) h ≫ (NatTrans.mapHomologicalComplex
      (ModuleCat.restrictScalarsId B).hom (.up ℤ)).app (model A B) = 𝟙 _ := by
  have hid : resolutionMap (RingHom.id A) (RingHom.id B) h = 𝟙 _ :=
    PolynomialResolution.squareMap_id (B := .of A B) h
  have hover := isOver_resolutionMap (RingHom.id A) (RingHom.id B) h
  have : ∀ φ (_ : φ = 𝟙 _) (hover : IsOver φ (RingHom.id A) (RingHom.id B)),
      differentialsComplexMap (P := resolution A B) (P' := resolution A B) hover ≫
        (NatTrans.mapHomologicalComplex (ModuleCat.restrictScalarsId B).hom (.up ℤ)).app
          (model A B) = 𝟙 _ := by
    rintro _ rfl hover
    exact differentialsComplexMap_id hover
  exact this _ hid hover

/-- A composite of commutative squares induces the composite of the maps of models. -/
lemma modelMap_comp (h'' : (b'.comp b).comp (algebraMap A B) =
      (algebraMap A'' B'').comp (a'.comp a)) :
    modelMap (a'.comp a) (b'.comp b) h'' ≫ (NatTrans.mapHomologicalComplex
      (ModuleCat.restrictScalarsComp.{u} b b').hom (.up ℤ)).app (model A'' B'') =
    modelMap a b h ≫ ((ModuleCat.restrictScalars.{u} b).mapHomologicalComplex
      (.up ℤ)).map (modelMap a' b' h') := by
  have hcomp : resolutionMap (a'.comp a) (b'.comp b) h'' =
      resolutionMap a b h ≫ resolutionMap a' b' h' :=
    PolynomialResolution.squareMap_comp (B := .of A B) (C := .of A' B') (D := .of A'' B'')
      a b a' b' h h' h''
  have : ∀ φ (_ : φ = resolutionMap a b h ≫ resolutionMap a' b' h')
      (hover : IsOver φ (a'.comp a) (b'.comp b)),
      differentialsComplexMap hover ≫ (NatTrans.mapHomologicalComplex
        (ModuleCat.restrictScalarsComp.{u} b b').hom (.up ℤ)).app (model A'' B'') =
      modelMap a b h ≫ ((ModuleCat.restrictScalars.{u} b).mapHomologicalComplex
        (.up ℤ)).map (modelMap a' b' h') := by
    rintro _ rfl hover
    exact differentialsComplexMap_comp _ _ hover
  exact this _ hcomp (isOver_resolutionMap ..)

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
lemma isZero_homology {n : ℤ} (hn : 0 < n) :
    Limits.IsZero ((DerivedCategory.homologyFunctor _ n).obj (CotangentComplex A B)) :=
  (((model A B).exactAt_of_isLE 0 n hn).isZero_homology).of_iso
    ((DerivedCategory.homologyFunctorFactors _ n).app (model A B))

/-! ### Degree zero -/

/-- The morphism from the cotangent complex `L_(B/A)` to `Ω_(B/A)` in degree zero. On the
differential model it is `modelToKaehler`, sending `1 ⊗ dx` to `d(ε x)`. -/
def toKaehler : CotangentComplex A B ⟶
    (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of B Ω[B⁄A]) :=
  DerivedCategory.Q.map (modelToKaehler A B) ≫
    (DerivedCategory.singleFunctorIsoCompQ _ 0).inv.app _

lemma toKaehler_def : toKaehler A B = DerivedCategory.Q.map (modelToKaehler A B) ≫
    (DerivedCategory.singleFunctorIsoCompQ _ 0).inv.app _ := (rfl)

/-- The morphism `toKaehler` induces an isomorphism on cohomology in degree zero. -/
instance isIso_homologyFunctor_map_toKaehler :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).map (toKaehler A B)) := by
  have : IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).map
      (DerivedCategory.Q.map (modelToKaehler A B))) :=
    (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) 0)
      (modelToKaehler A B)).2 (inferInstanceAs (IsIso
        (HomologicalComplex.homologyMap (modelToKaehler A B) 0)))
  have h := (DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).map_comp
    (DerivedCategory.Q.map (modelToKaehler A B))
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} B) 0).inv.app (ModuleCat.of B Ω[B⁄A]))
  have h' : IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).map
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} B) 0).inv.app
        (ModuleCat.of B Ω[B⁄A]))) := inferInstance
  exact h ▸ IsIso.comp_isIso' this h'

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

/-- On cocycles, the map on cohomology induced by a morphism of complexes to a module `M` in degree
zero is the morphism of complexes. -/
private lemma homologyπ_comp_homologyFunctor_map {K : CochainComplex (ModuleCat.{u} B) ℤ}
    {M : ModuleCat.{u} B} (f : K ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj M) :
    K.homologyπ 0 ≫ (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) 0).inv.app K ≫
      (DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).map (DerivedCategory.Q.map f ≫
        (DerivedCategory.singleFunctorIsoCompQ _ 0).inv.app M) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} B) 0).hom.app M =
      K.iCycles 0 ≫ f.f 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom := by
  have h₁ : (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} B) 0).hom.app M =
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) 0).hom.app
        ((HomologicalComplex.single _ (.up ℤ) 0).obj M) ≫
          (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 M).hom := by
    simp [DerivedCategory.singleFunctorCompHomologyFunctorIso]
  have h₂ : DerivedCategory.Q.map f ≫
      (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} B) 0).inv.app M =
        DerivedCategory.Q.map f := by
    rw [DerivedCategory.singleFunctorIsoCompQ_inv_app]
    exact Category.comp_id _
  have h₃ := (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) 0).inv.naturality f
  dsimp only [Functor.comp_obj, Functor.comp_map, HomologicalComplex.homologyFunctor_map,
    HomologicalComplex.homologyFunctor_obj] at h₃
  have h₄ := HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom (.up ℤ) (0 : ℤ) M
  rw [HomologicalComplex.singleObjCyclesSelfIso_hom] at h₄
  rw [h₁, h₂, ← reassoc_of% h₃, Iso.inv_hom_id_app_assoc,
    HomologicalComplex.homologyπ_naturality_assoc]
  exact (congrArg (HomologicalComplex.cyclesMap f 0 ≫ ·) h₄).trans
    (HomologicalComplex.cyclesMap_i_assoc ..)

/-- **The identification of `H⁰` preserves the universal derivation.** Every element of degree zero
of the model is a cocycle, and `homologyZeroIso` is `modelToKaehler` on cocycles. By
`modelToKaehler_d` it sends the class of `1 ⊗ dx` to `d(ε x)`. -/
lemma homologyπ_comp_homologyZeroIso_hom :
    (model A B).homologyπ 0 ≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) 0).inv.app (model A B) ≫
          (homologyZeroIso A B).hom =
      (model A B).iCycles 0 ≫ (modelToKaehler A B).f 0 ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).hom :=
  homologyπ_comp_homologyFunctor_map B (modelToKaehler A B)

/-- If `A → B` is surjective, then the cohomology of the cotangent complex in degree zero
vanishes. -/
lemma isZero_homology_zero_of_surjective (h : Function.Surjective (algebraMap A B)) :
    Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).obj
      (CotangentComplex A B)) := by
  have : Subsingleton Ω[B⁄A] := KaehlerDifferential.subsingleton_of_surjective A B h
  exact (ModuleCat.isZero_of_subsingleton _).of_iso (homologyZeroIso A B)

/-! ### Functoriality -/

section map

variable {A B} {A' B' : Type u} [CommRing A'] [CommRing B'] [Algebra A' B']
  [HasDerivedCategory.{w'} (ModuleCat.{u} B')]
  {A'' B'' : Type u} [CommRing A''] [CommRing B''] [Algebra A'' B'']
  [HasDerivedCategory.{w''} (ModuleCat.{u} B'')]
  (a : A →+* A') (b : B →+* B') (h : b.comp (algebraMap A B) = (algebraMap A' B').comp a)
  (a' : A' →+* A'') (b' : B' →+* B'')
  (h' : b'.comp (algebraMap A' B') = (algebraMap A'' B'').comp a')

section derivedMap

-- The three laws below are stated for arbitrary complexes in place of the differential models.

private lemma derivedMap_id {K : CochainComplex (ModuleCat.{u} B) ℤ}
    (f : K ⟶ ((ModuleCat.restrictScalars.{u} (RingHom.id B)).mapHomologicalComplex (.up ℤ)).obj K)
    (hf : f ≫ (NatTrans.mapHomologicalComplex
      (ModuleCat.restrictScalarsId B).hom (.up ℤ)).app K = 𝟙 K) :
    (DerivedCategory.Q.map f ≫
      (ModuleCat.restrictScalars.{u} (RingHom.id B)).mapDerivedCategoryFactors.inv.app K) ≫
      (NatTrans.mapDerivedCategory (ModuleCat.restrictScalarsId B).hom).app
          (DerivedCategory.Q.obj K) ≫
        (Functor.mapDerivedCategoryIdIso _).hom.app _ = 𝟙 (DerivedCategory.Q.obj K) := by
  have hf' : f ≫ (NatTrans.mapHomologicalComplex
      (ModuleCat.restrictScalarsId B).hom (.up ℤ)).app K ≫
        (Functor.mapHomologicalComplexIdIso (ModuleCat.{u} B) (.up ℤ)).hom.app K = 𝟙 K := by
    rw [reassoc_of% hf]
    rfl
  rw [NatTrans.mapDerivedCategory_app_Q_obj, Functor.mapDerivedCategoryIdIso_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hf',
    CategoryTheory.Functor.map_id]

variable {K : CochainComplex (ModuleCat.{u} B) ℤ} {K' : CochainComplex (ModuleCat.{u} B') ℤ}
  {K'' : CochainComplex (ModuleCat.{u} B'') ℤ}

private lemma derivedMap_comp {b : B →+* B'} {b' : B' →+* B''}
    (f : K ⟶ ((ModuleCat.restrictScalars.{u} b).mapHomologicalComplex (.up ℤ)).obj K')
    (f' : K' ⟶ ((ModuleCat.restrictScalars.{u} b').mapHomologicalComplex (.up ℤ)).obj K'')
    (g : K ⟶ ((ModuleCat.restrictScalars.{u} (b'.comp b)).mapHomologicalComplex (.up ℤ)).obj K'')
    (hg : g ≫ (NatTrans.mapHomologicalComplex
        (ModuleCat.restrictScalarsComp.{u} b b').hom (.up ℤ)).app K'' =
      f ≫ ((ModuleCat.restrictScalars.{u} b).mapHomologicalComplex (.up ℤ)).map f') :
    DerivedCategory.Q.map g ≫
        (ModuleCat.restrictScalars.{u} (b'.comp b)).mapDerivedCategoryFactors.inv.app K'' =
      (DerivedCategory.Q.map f ≫
        (ModuleCat.restrictScalars.{u} b).mapDerivedCategoryFactors.inv.app K') ≫
      (ModuleCat.restrictScalars.{u} b).mapDerivedCategory.map (DerivedCategory.Q.map f' ≫
        (ModuleCat.restrictScalars.{u} b').mapDerivedCategoryFactors.inv.app K'') ≫
        (Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{u} b')
          (ModuleCat.restrictScalars.{u} b)).hom.app _ ≫
        (NatTrans.mapDerivedCategory (ModuleCat.restrictScalarsComp.{u} b b').inv).app
          (DerivedCategory.Q.obj K'') := by
  have hg' : g = f ≫ ((ModuleCat.restrictScalars.{u} b).mapHomologicalComplex (.up ℤ)).map f' ≫
      (NatTrans.mapHomologicalComplex
        (ModuleCat.restrictScalarsComp.{u} b b').inv (.up ℤ)).app K'' := by
    rw [← reassoc_of% hg]
    ext n : 1
    simp
  rw [Functor.mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj, hg']
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc _
      ((ModuleCat.restrictScalars.{u} b').mapDerivedCategoryFactors.inv.app K''),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  have h := (ModuleCat.restrictScalars.{u} b).mapDerivedCategoryFactors.inv.naturality f'
  dsimp only [Functor.comp_obj, Functor.comp_map] at h
  rw [← reassoc_of% h, Iso.inv_hom_id_app_assoc]

private lemma derivedMap_adjunct {b : B →+* B'} [K.IsKFlat]
    (f : K ⟶ ((ModuleCat.restrictScalars.{u} b).mapHomologicalComplex (.up ℤ)).obj K') :
    ((derivedExtendScalarsAdj b).homEquiv _ _).symm (DerivedCategory.Q.map f ≫
        (ModuleCat.restrictScalars.{u} b).mapDerivedCategoryFactors.inv.app K') =
      (derivedExtendScalarsKFlatIso b K).hom ≫ DerivedCategory.Q.map
        ((((ModuleCat.extendRestrictScalarsAdj b).mapHomologicalComplex (.up ℤ)).homEquiv _ _).symm
          f) := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, CategoryTheory.Functor.map_comp,
    Category.assoc, derivedExtendScalarsKFlatIso_hom]
  have h := (derivedExtendScalarsCounit b).naturality f
  dsimp only [Functor.comp_obj, Functor.comp_map] at h
  rw [map_comp_derivedExtendScalarsAdj_counit_app, reassoc_of% h, CategoryTheory.Functor.map_comp]

end derivedMap

/-- The morphism of cotangent complexes induced by a commutative square of rings, from `L_(B/A)`
to the restriction of scalars of `L_(B'/A')` along `b : B →+* B'`. -/
def map : CotangentComplex A B ⟶
    (ModuleCat.restrictScalars.{u} b).mapDerivedCategory.obj (CotangentComplex A' B') :=
  DerivedCategory.Q.map (modelMap a b h) ≫
    (ModuleCat.restrictScalars.{u} b).mapDerivedCategoryFactors.inv.app (model A' B')

lemma map_def : map a b h = DerivedCategory.Q.map (modelMap a b h) ≫
    (ModuleCat.restrictScalars.{u} b).mapDerivedCategoryFactors.inv.app (model A' B') := (rfl)

/-- The identity square induces the identity of the cotangent complex. -/
lemma map_id (h : (RingHom.id B).comp (algebraMap A B) =
      (algebraMap A B).comp (RingHom.id A)) :
    map (RingHom.id A) (RingHom.id B) h ≫
      (NatTrans.mapDerivedCategory (ModuleCat.restrictScalarsId B).hom).app _ ≫
        (Functor.mapDerivedCategoryIdIso _).hom.app _ = 𝟙 (CotangentComplex A B) :=
  derivedMap_id _ (modelMap_id h)

/-- A composite of commutative squares induces the composite of the morphisms of cotangent
complexes. -/
lemma map_comp (h'' : (b'.comp b).comp (algebraMap A B) =
      (algebraMap A'' B'').comp (a'.comp a)) :
    map (a'.comp a) (b'.comp b) h'' =
      map a b h ≫ (ModuleCat.restrictScalars.{u} b).mapDerivedCategory.map (map a' b' h') ≫
        (Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{u} b')
          (ModuleCat.restrictScalars.{u} b)).hom.app _ ≫
        (NatTrans.mapDerivedCategory (ModuleCat.restrictScalarsComp.{u} b b').inv).app _ :=
  derivedMap_comp _ _ _ (modelMap_comp a b h a' b' h' h'')

/-- **Functoriality of the cotangent complex.** A commutative square of rings from `A → B` to
`A' → B'` induces a morphism `L_(B/A) ⊗^L_B B' ⟶ L_(B'/A')`. It is adjoint to `map`. -/
def baseChangeMap :
    (derivedExtendScalars b).obj (CotangentComplex A B) ⟶ CotangentComplex A' B' :=
  ((derivedExtendScalarsAdj b).homEquiv _ _).symm (map a b h)

lemma homEquiv_baseChangeMap :
    (derivedExtendScalarsAdj b).homEquiv _ _ (baseChangeMap a b h) = map a b h :=
  Equiv.apply_symm_apply _ _

/-- The `B'`-linear map of complexes adjoint to `modelMap`, in degree `-n` the map
`B' ⊗_B (B ⊗_(P_n) Ω_(P_n/A)) ⟶ B' ⊗_(P'_n) Ω_(P'_n/A')`. -/
def modelBaseChangeMap : (complexBaseChange b).obj (model A B) ⟶ model A' B' :=
  (((ModuleCat.extendRestrictScalarsAdj b).mapHomologicalComplex (.up ℤ)).homEquiv _ _).symm
    (modelMap a b h)

/-- The model of `B` is K-flat, so `L_(B/A) ⊗^L_B B'` is computed by extending the scalars of the
model degreewise. Under this identification `baseChangeMap` is the map of complexes adjoint to
`modelMap`. -/
lemma baseChangeMap_eq : baseChangeMap a b h =
    (derivedExtendScalarsKFlatIso b (model A B)).hom ≫
      DerivedCategory.Q.map (modelBaseChangeMap a b h) :=
  derivedMap_adjunct _

end map

end CotangentComplex

end Algebra
