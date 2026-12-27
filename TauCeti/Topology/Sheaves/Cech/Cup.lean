/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Cup.Colimit
public import TauCeti.Topology.Sheaves.Cech.Functoriality
public import TauCeti.Topology.Sheaves.LocallyConstant.Algebra

/-!
# Cup products and pullback on the Čech cohomology of topological spaces

Let `f : X ⟶ Y` be a continuous map, `P` a presheaf of `R`-algebras on `Y`, `Q` a presheaf of
`R`-algebras on `X` and `α : P ⟶ f_* Q` a morphism of presheaves of algebras. For a family `U` of
opens of `Y`, the pullback map of Čech complexes `Functor.cechComplexPullbackAlong (Opens.map f)
U` sends the
Čech complex of the presheaf of modules underlying `P` for `U` to that of `Q` for the inverse-image
family `f⁻¹(U)`. This file proves that it preserves the cup product of Čech cochains
(`TauCeti.CategoryTheory.cechCup`) and the unit cochain:

`f^* (a ⌣ b) = f^* a ⌣ f^* b` and `f^* 1 = 1`.

On each tuple the pullback applies the component of `α`, a homomorphism of algebras, and then
identifies the inverse image of an intersection with the intersection of the inverse images, so
both steps are multiplicative (`TauCeti.CategoryTheory.cechComplexFunctor_map_cechCup`,
`TauCeti.CategoryTheory.cechComplexCompIso_inv_cechCup`).

These identities pass to cohomology. On the Čech cohomology of a fixed cover they hold for the
classes (`TopCat.Hom.homologyMap_cechComplexPullbackAlong_cechCupHomology`). The Čech cohomology
`TauCeti.Topology.cechCohomology` of a topological space is the colimit over point-neighborhood
covers, and its cup product is `TauCeti.CategoryTheory.cechCohomologyCup` for that system; the map
from the cohomology of any small open cover is multiplicative and unital
(`TauCeti.Topology.toCechCohomology_app_cechCupHomology`,
`TauCeti.Topology.toCechCohomology_app_cechOneHomology`). Since the pullback on Čech cohomology
`TopCat.Hom.cechCohomologyPullback` is computed on each cover by the pullback of cochains, it is a
homomorphism of graded algebras:

`f^* (x ⌣ y) = f^* x ⌣ f^* y` and `f^* 1 = 1`

(`TopCat.Hom.cechCohomologyPullback_cechCohomologyCup`,
`TopCat.Hom.cechCohomologyPullback_cechCohomologyOne`).

The main example is Čech cohomology with constant coefficients: for the sheaves of `R`-algebras of
locally constant functions `R_Y` and `R_X`, composing with `f` is a morphism
`R_Y ⟶ f_* R_X` (`TopCat.Hom.locallyConstantAlgCatComap`), so pullback along any continuous map
is a homomorphism of graded algebras `H^*(Y; R) → H^*(X; R)`. For a commutative ring `R` the cup
product on `H^*(X; R)` is moreover graded commutative, `y ⌣ x = (-1) ^ (p q) x ⌣ y`, for every
topological space `X` (`TauCeti.Topology.cechCohomologyCup_locallyConstantAlgCatPresheaf_comm`).

## Main results

* `TopCat.Hom.cechComplexPullbackAlong_cechCup`: pullback preserves cup products of Čech cochains.
* `TopCat.Hom.cechComplexPullbackAlong_cechOne`: pullback preserves the unit cochain.
* `TopCat.Hom.cechFace_cechComplexPullbackAlong_comp_cechComplexMap`: the restrictions of a
  pulled-back and refined cochain with constant coefficients are those of the cochain, composed
  with `f`.
* `TopCat.Hom.cechCohomologyPullback_cechCohomologyCup`,
  `TopCat.Hom.cechCohomologyPullback_cechCohomologyOne`: pullback on Čech cohomology preserves cup
  products and the unit class.
* `TauCeti.Topology.cechCohomologyCup_locallyConstantAlgCatPresheaf_comm`: graded commutativity of
  the cup product on Čech cohomology with constant coefficients.

## References

* The Stacks Project, Cohomology of Sheaves, Section 20.25 (tag 01FP), for the cup product on Čech
  complexes and its graded commutativity, and Section 20.15 (tag 09UY), for the maps of Čech
  complexes along continuous maps and the colimit over refinements.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace
open TauCeti.CategoryTheory
open TauCeti.Topology (PointOpenCover)

universe u u'

namespace TopCat.Hom

variable {X Y : TopCat.{u}} (f : X ⟶ Y) {ι : Type u} (U : ι → Opens Y) {R : Type u'}
  [CommRing R] {P : Y.Presheaf (AlgCat.{u} R)} {Q : X.Presheaf (AlgCat.{u} R)}
  (α : P ⟶ (Presheaf.pushforward (AlgCat.{u} R) f).obj Q)

/-- **Pullback preserves cup products.** For a continuous map `f : X ⟶ Y` and a morphism
`α : P ⟶ f_* Q` of presheaves of algebras, the pullback of Čech cochains from `U` to the
inverse-image family satisfies `f^* (a ⌣ b) = f^* a ⌣ f^* b`. -/
theorem cechComplexPullbackAlong_cechCup {p q n : ℕ} (h : p + q = n)
    (a : (cechAlgebraComplex U P).X p)
    (b : (cechAlgebraComplex U P).X q) :
    ((Functor.cechComplexPullbackAlong (Opens.map f) U (Q ⋙ forget₂ (AlgCat.{u} R)
      (ModuleCat.{u} R)) (fun _ _ ↦ inferInstance)
        (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).f n).hom
        (cechCup p q n h a b) =
      cechCup p q n h
        ((Functor.cechComplexPullbackAlong (Opens.map f) U (Q ⋙ forget₂ (AlgCat.{u} R)
          (ModuleCat.{u} R)) (fun _ _ ↦ inferInstance)
          (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).f p |>.hom a)
        ((Functor.cechComplexPullbackAlong (Opens.map f) U (Q ⋙ forget₂ (AlgCat.{u} R)
          (ModuleCat.{u} R)) (fun _ _ ↦ inferInstance)
          (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).f q |>.hom b) := by
  simp only [Functor.cechComplexPullbackAlong_def, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [cechComplexFunctor_map_cechCup, cechComplexCompIso_inv_cechCup]

/-- **Pullback preserves the unit.** For a continuous map `f : X ⟶ Y` and a morphism
`α : P ⟶ f_* Q` of presheaves of algebras, the pullback of Čech cochains sends the unit cochain
to the unit cochain. -/
@[simp]
theorem cechComplexPullbackAlong_cechOne :
    ((Functor.cechComplexPullbackAlong (Opens.map f) U (Q ⋙ forget₂ (AlgCat.{u} R)
      (ModuleCat.{u} R)) (fun _ _ ↦ inferInstance)
        (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).f 0).hom
        (cechOne U P) =
      cechOne (fun i ↦ (Opens.map f).obj (U i)) Q := by
  simp only [Functor.cechComplexPullbackAlong_def, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [cechComplexFunctor_map_cechOne]
  -- `f_* Q` is `(Opens.map f).op ⋙ Q` by definition
  exact cechComplexCompIso_inv_cechOne (U := U) (Opens.map f) _

/-- With constant coefficients, the pullback of Čech cochains along composition with `f`,
`R_Y ⟶ f_* R_X`, preserves cup products. -/
example {R : Type u} [CommRing R] {p q n : ℕ} (h : p + q = n)
    (a : (cechAlgebraComplex U (locallyConstantAlgCatPresheaf Y R)).X p)
    (b : (cechAlgebraComplex U (locallyConstantAlgCatPresheaf Y R)).X q) :
    ((Functor.cechComplexPullbackAlong (Opens.map f) U (locallyConstantAlgCatPresheaf X R ⋙
      forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) (fun _ _ ↦ inferInstance)
        (Functor.whiskerRight (f.locallyConstantAlgCatComap R)
          (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).f n).hom (cechCup p q n h a b) =
      cechCup p q n h
        ((Functor.cechComplexPullbackAlong (Opens.map f) U (locallyConstantAlgCatPresheaf X R ⋙
          forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) (fun _ _ ↦ inferInstance)
          (Functor.whiskerRight (f.locallyConstantAlgCatComap R)
            (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).f p |>.hom a)
        ((Functor.cechComplexPullbackAlong (Opens.map f) U (locallyConstantAlgCatPresheaf X R ⋙
          forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) (fun _ _ ↦ inferInstance)
          (Functor.whiskerRight (f.locallyConstantAlgCatComap R)
            (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).f q |>.hom b) :=
  cechComplexPullbackAlong_cechCup f U _ h a b

/-- **Restrictions of pulled-back cochains with constant coefficients.** Let `f : X ⟶ Y` be
continuous, `U` a family of opens of `Y`, and `φ` a refinement of the inverse-image family
`f⁻¹ U` by a family `W` of opens of `X`. Pull a Čech cochain `a` with coefficients in the locally
constant functions back along `f` and refine it along `φ`. Its restriction along `σ` at a tuple
`k` is the factor of `a` at the tuple `φ.f ∘ k ∘ σ`, composed with any continuous map `g` that
agrees with `f` on the intersection of the `W (k j)`. -/
theorem cechFace_cechComplexPullbackAlong_comp_cechComplexMap (R : Type u) [CommRing R]
    {ν : Type u} {U : ι → Opens Y} {W : ν → Opens X}
    (φ : FormalCoproduct.mk ν W ⟶ FormalCoproduct.mk ι fun i ↦ (Opens.map f).obj (U i))
    {m l : ℕ} (k : Fin (l + 1) → ν) (σ : Fin (m + 1) → Fin (l + 1))
    (a : (cechAlgebraComplex U (locallyConstantAlgCatPresheaf Y R)).X m)
    (g : C(↥(∏ᶜ fun j ↦ W (k j) : Opens X), ↥(∏ᶜ fun j ↦ U (φ.f (k (σ j))) : Opens Y)))
    (hg : ∀ z, (g z : Y) = f z) :
    cechFace k σ (((Functor.cechComplexPullbackAlong (Opens.map f) U
      (locallyConstantAlgCatPresheaf X R ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))
      (isIso_piComparison_opens_map f U) (Functor.whiskerRight (f.locallyConstantAlgCatComap R)
        (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))) ≫ cechComplexMap _ φ).f m).hom a) =
      (cechComponent (fun j ↦ φ.f (k (σ j))) a).comap g := by
  -- the factor at `k ∘ σ` of the pulled-back and refined cochain, by the factor equation
  have e := ConcreteCategory.congr_hom (cechComplexPullbackAlong_comp_cechComplexMap_f_π f U
    (P := locallyConstantAlgCatPresheaf Y R ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))
    (Q := locallyConstantAlgCatPresheaf X R ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))
    (Functor.whiskerRight (f.locallyConstantAlgCatComap R)
      (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))) φ m (k ∘ σ)) a
  rw [cechFace_apply, cechComponent_apply, cechComponent_apply]
  refine LocallyConstant.ext fun z ↦ ?_
  -- evaluate the restriction along `σ`, then the three maps of the factor equation, at `z`
  refine (LocallyConstant.congr_fun (locallyConstantAlgCatPresheaf_map_apply _ _) z).trans ?_
  refine (LocallyConstant.congr_fun e _).trans ?_
  refine (LocallyConstant.congr_fun (locallyConstantAlgCatPresheaf_map_apply (R := R)
    (Limits.Pi.map fun j ↦ φ.φ (k (σ j))).op _) _).trans ?_
  refine (LocallyConstant.coe_comap_apply _ _ _).trans ?_
  refine (LocallyConstant.congr_fun (locallyConstantAlgCatPresheaf_map_apply (R := R)
    (inv (piComparison (Opens.map f) fun j ↦ U (φ.f (k (σ j))))).op _) _).trans ?_
  refine (LocallyConstant.coe_comap_apply _ _ _).trans ?_
  refine (LocallyConstant.congr_fun
    (Hom.locallyConstantAlgCatComap_app_apply (f := f) (R := R) _ _) _).trans ?_
  refine (LocallyConstant.coe_comap_apply _ _ _).trans ?_
  refine Eq.trans ?_ (LocallyConstant.coe_comap_apply _ _ _).symm
  -- both points of the intersection of the `U (φ.f (k (σ j)))` lie over `f z`
  refine congrArg (LocallyConstant.toFun _) (Subtype.ext ?_)
  exact (hg z).symm

/-- **Pullback preserves cup products on the cohomology of a cover.** For a continuous map
`f : X ⟶ Y` and a morphism `α : P ⟶ f_* Q` of presheaves of algebras, the map on Čech cohomology
induced by the pullback of Čech cochains from `U` to the inverse-image family preserves the cup
product. -/
@[simp]
theorem homologyMap_cechComplexPullbackAlong_cechCupHomology {p q n : ℕ} (h : p + q = n)
    (a : (cechAlgebraComplex U P).homology p) (b : (cechAlgebraComplex U P).homology q) :
    (HomologicalComplex.homologyMap
        (Functor.cechComplexPullbackAlong (Opens.map f) U (Q ⋙ forget₂ (AlgCat.{u} R)
          (ModuleCat.{u} R)) (fun _ _ ↦ inferInstance)
          (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))) n).hom
        (cechCupHomology U P p q n h a b) =
      cechCupHomology (fun i ↦ (Opens.map f).obj (U i)) Q p q n h
        ((HomologicalComplex.homologyMap
          (Functor.cechComplexPullbackAlong (Opens.map f) U (Q ⋙ forget₂ (AlgCat.{u} R)
            (ModuleCat.{u} R)) (fun _ _ ↦ inferInstance)
            (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))) p).hom a)
        ((HomologicalComplex.homologyMap
          (Functor.cechComplexPullbackAlong (Opens.map f) U (Q ⋙ forget₂ (AlgCat.{u} R)
            (ModuleCat.{u} R)) (fun _ _ ↦ inferInstance)
            (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))) q).hom b) :=
  homologyMap_cechCupHomology _ (fun _ _ _ h ↦ cechComplexPullbackAlong_cechCup f U α h) h a b

/-- Pullback preserves the unit class of the cohomology of a cover. -/
@[simp]
theorem homologyMap_cechComplexPullbackAlong_cechOneHomology :
    (HomologicalComplex.homologyMap
        (Functor.cechComplexPullbackAlong (Opens.map f) U (Q ⋙ forget₂ (AlgCat.{u} R)
          (ModuleCat.{u} R)) (fun _ _ ↦ inferInstance)
          (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))) 0).hom
        (cechOneHomology U P) =
      cechOneHomology (fun i ↦ (Opens.map f).obj (U i)) Q :=
  homologyMap_cechOneHomology _ (cechComplexPullbackAlong_cechOne f U α)

end TopCat.Hom

namespace TauCeti.Topology

variable {X : TopCat.{u}} {R : Type u'} [CommRing R] {Q : X.Presheaf (AlgCat.{u} R)}
  [HasColimitsOfShape (PointOpenCover X) (ModuleCat.{u} R)]

/-- **The cup product on the cohomology of a cover.** For a small open cover `U` of `X`, the map
`TauCeti.Topology.toCechCohomology` from the Čech cohomology of `U` to the Čech cohomology of `X`
carries the cup product of `U` to the cup product on `X`. -/
theorem toCechCohomology_app_cechCupHomology {ι : Type u}
    (U : ι → Opens X) (hU : IsOpenCover U) {p q n : ℕ} (h : p + q = n)
    (a : (cechAlgebraComplex U Q).homology p) (b : (cechAlgebraComplex U Q).homology q) :
    ((toCechCohomology (ModuleCat.{u} R) n U hU).app
        (Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))).hom (cechCupHomology U Q p q n h a b) =
      cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) Q p q n h
        (((toCechCohomology (ModuleCat.{u} R) p U hU).app
          (Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))).hom a)
        (((toCechCohomology (ModuleCat.{u} R) q U hU).app
          (Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))).hom b) := by
  simp only [TauCeti.Topology.toCechCohomology_def]
  exact TauCeti.CategoryTheory.toCechCohomology_app_cechCupHomology _ (fun _ _ h ↦ h) Q h
    (FormalCoproduct.mk ι U) _ a b

/-- For a small open cover `U` of `X`, the map `TauCeti.Topology.toCechCohomology` from the Čech
cohomology of `U` to the Čech cohomology of `X` carries the unit class of `U` to the unit class
on `X`. -/
theorem toCechCohomology_app_cechOneHomology {ι : Type u}
    (U : ι → Opens X) (hU : IsOpenCover U) :
    ((toCechCohomology (ModuleCat.{u} R) 0 U hU).app
        (Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))).hom (cechOneHomology U Q) =
      cechCohomologyOne PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) Q := by
  rw [TauCeti.Topology.toCechCohomology_def]
  exact TauCeti.CategoryTheory.toCechCohomology_app_cechOneHomology _ (fun _ _ h ↦ h) Q
    (FormalCoproduct.mk ι U) _

section Zero

variable (Q) (hQ : TopCat.Presheaf.IsSheaf (X := X)
  (Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))

private theorem cechCohomologyZeroIso_hom_eq (F : X.Sheaf (ModuleCat.{u} R)) :
    (cechCohomologyZeroIso F).hom =
      (TauCeti.CategoryTheory.cechCohomologyZeroIso PointOpenCover.toFormalCoproduct
        (fun _ _ h ↦ h) isTerminalTop F.obj
        (fun U ↦ quasiIsoAt_cechAugmentation_zero_of_iSup_eq_top U.opens U.isOpenCover F)).hom := by
  let U : PointOpenCover X := default
  rw [cechCohomologyZeroIso_hom F U,
    TauCeti.CategoryTheory.cechCohomologyZeroIso_hom _ _ _ _ _ U]

/-- The unit section represents the Čech unit class in degree zero. -/
theorem cechCohomologyZeroIso_hom_one :
    (cechCohomologyZeroIso ⟨_, hQ⟩).hom.hom (1 : Q.obj (Opposite.op ⊤)) =
      cechCohomologyOne PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) Q := by
  rw [cechCohomologyZeroIso_hom_eq]
  exact TauCeti.CategoryTheory.cechCohomologyZeroIso_hom_one _ _ Q isTerminalTop _

/-- Multiplication of global sections corresponds to the degree-zero cup product. -/
theorem cechCohomologyZeroIso_hom_mul (s t : Q.obj (Opposite.op ⊤)) :
    (cechCohomologyZeroIso ⟨_, hQ⟩).hom.hom (s * t) =
      cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) Q 0 0 0 rfl
        ((cechCohomologyZeroIso ⟨_, hQ⟩).hom.hom s)
        ((cechCohomologyZeroIso ⟨_, hQ⟩).hom.hom t) := by
  rw [cechCohomologyZeroIso_hom_eq]
  exact TauCeti.CategoryTheory.cechCohomologyZeroIso_hom_mul _ _ Q isTerminalTop _ s t

end Zero

/-- **Graded commutativity with constant coefficients.** For every topological space `X` and
commutative ring `R`, the cup product on the Čech cohomology `H^*(X; R)` of the sheaf `R_X` of
locally constant functions satisfies `y ⌣ x = (-1) ^ (p q) x ⌣ y` for classes `x` of degree `p`
and `y` of degree `q`. -/
theorem cechCohomologyCup_locallyConstantAlgCatPresheaf_comm (X : TopCat.{u}) (R : Type u)
    [CommRing R] {p q n : ℕ} (h : p + q = n) (h' : q + p = n)
    (x : (cechCohomology X (ModuleCat.{u} R) p).obj
      (TopCat.locallyConstantAlgCatPresheaf X R ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))
    (y : (cechCohomology X (ModuleCat.{u} R) q).obj
      (TopCat.locallyConstantAlgCatPresheaf X R ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))) :
    cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (TopCat.locallyConstantAlgCatPresheaf X R) q p n h' y x =
      (-1 : ℤ) ^ (p * q) • cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h)
        (TopCat.locallyConstantAlgCatPresheaf X R) p q n h x y :=
  cechCohomologyCup_comm _ _ _
    (fun (U : (Opens X)ᵒᵖ) a b ↦ mul_comm (G := LocallyConstant U.unop R) a b) h h' x y

end TauCeti.Topology

namespace TopCat.Hom

variable {X Y : TopCat.{u}} (f : X ⟶ Y) {R : Type u'} [CommRing R] {P : Y.Presheaf (AlgCat.{u} R)}
  {Q : X.Presheaf (AlgCat.{u} R)} (α : P ⟶ (Presheaf.pushforward (AlgCat.{u} R) f).obj Q)
  [HasColimitsOfShape (PointOpenCover X) (ModuleCat.{u} R)]
  [HasColimitsOfShape (PointOpenCover Y) (ModuleCat.{u} R)]

/-- **Pullback on Čech cohomology preserves cup products.** For a continuous map `f : X ⟶ Y` and a
morphism `α : P ⟶ f_* Q` of presheaves of algebras, the pullback
`TopCat.Hom.cechCohomologyPullback` from the Čech cohomology of `P` on `Y` to that of `Q` on `X`
satisfies `f^* (x ⌣ y) = f^* x ⌣ f^* y`. -/
@[simp]
theorem cechCohomologyPullback_cechCohomologyCup {p q n : ℕ} (h : p + q = n)
    (x : (TauCeti.Topology.cechCohomology Y (ModuleCat.{u} R) p).obj
      (P ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))
    (y : (TauCeti.Topology.cechCohomology Y (ModuleCat.{u} R) q).obj
      (P ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))) :
    (cechCohomologyPullback (Q := Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) f n
        (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).hom
        (cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) P p q n h x y) =
      cechCohomologyCup PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) Q p q n h
        ((cechCohomologyPullback (Q := Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) f p
          (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).hom x)
        ((cechCohomologyPullback (Q := Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) f q
          (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).hom y) := by
  obtain ⟨i, a, rfl⟩ := exists_cechCohomologyι_app_eq _ _ x
  obtain ⟨j, b, rfl⟩ := exists_cechCohomologyι_app_eq _ _ y
  -- move the two classes to a common point-neighborhood cover `V`
  obtain ⟨V, hiV, hjV⟩ := exists_ge_ge i j
  rw [← cechCohomologyι_app_homologyMap _ _ _ hiV hiV.some a,
    ← cechCohomologyι_app_homologyMap _ _ _ hjV hjV.some b,
    cechCohomologyCup_ι, cechCohomologyPullback_cechCohomologyι_app_apply,
    cechCohomologyPullback_cechCohomologyι_app_apply,
    cechCohomologyPullback_cechCohomologyι_app_apply,
    homologyMap_cechComplexPullbackAlong_cechCupHomology]
  exact TauCeti.Topology.toCechCohomology_app_cechCupHomology _ _ h _ _

/-- **Pullback on Čech cohomology preserves the unit class.** -/
@[simp]
theorem cechCohomologyPullback_cechCohomologyOne :
    (cechCohomologyPullback (Q := Q ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) f 0
        (Functor.whiskerRight α (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).hom
        (cechCohomologyOne PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) P) =
      cechCohomologyOne PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) Q := by
  rw [← cechCohomologyι_app_cechOneHomology _ _ P default,
    cechCohomologyPullback_cechCohomologyι_app_apply,
    homologyMap_cechComplexPullbackAlong_cechOneHomology]
  exact TauCeti.Topology.toCechCohomology_app_cechOneHomology _ _

end TopCat.Hom
