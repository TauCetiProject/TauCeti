/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Extension.ExtendScalars
public import TauCeti.RingTheory.CotangentComplex.Basic
public import TauCeti.RingTheory.CotangentComplex.Conormal
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.RingTheory.Extension.Cotangent.Smooth

/-!
# The cotangent complex in degree `-1`

For an algebra `B` over a commutative ring `A`, the cohomology in degree `-1` of the cotangent
complex `L_(B/A)` is Mathlib's `Algebra.H1Cotangent A B`, the first homology of the naive cotangent
complex `J/J² → B ⊗_P Ω_(P/A)` of a presentation `0 → J → P → B → 0` by a polynomial algebra. If
`A → B` is surjective with kernel `I`, this is the conormal module `I/I²`. The cotangent complex
therefore retains more than the module of Kähler differentials, which vanishes in this case.

The computation is made in `TauCeti.RingTheory.CotangentComplex.Conormal` for any simplicial
`A`-algebra augmented to `B` which satisfies an elementwise exactness condition in simplicial
degrees zero and one. The standard resolution satisfies it, since its underlying augmented
simplicial set has an extra degeneracy.

## Main definitions

* `Algebra.CotangentComplex.homologyNegOneIso`: the isomorphism `H⁻¹(L_(B/A)) ≅ H1Cotangent A B`.
* `Algebra.CotangentComplex.homologyNegOneIsoConormal`: the isomorphism `H⁻¹(L_(B/A)) ≅ I/I²`, for
  `A → B` surjective with kernel `I`.
* `Algebra.CotangentComplex.homAddEquivConormal`: the bijection
  `Hom_(D(B))(L_(B/A), M[1]) ≃+ Hom_B(I/I², M)`, for `A → B` surjective with kernel `I`, taking the
  morphism induced on cohomology in degree `-1`. It is natural in `M`
  (`Algebra.CotangentComplex.homAddEquivConormal_comp`).

The values of these isomorphisms on classes of cocycles are given by
`Algebra.CotangentComplex.homologyπ_comp_homologyNegOneIso_hom` and
`Algebra.CotangentComplex.homologyπ_comp_homologyNegOneIsoConormal_hom`.

## References

* The Stacks Project, Lemmas 92.11.2 and 92.11.3 (Tags 08RA and 08RB).
-/

public section

noncomputable section

open CategoryTheory Opposite Limits Simplicial TensorProduct

universe w u

namespace Algebra

open SimplicialObject.Augmented

namespace CotangentComplex

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The presentation `A[B] → B` given by the standard resolution in degree zero. -/
abbrev resolutionExtension : Extension.{u} A B :=
  (resolution A B).extension (resolutionAugmentation_zero_surjective A B)

instance formallySmooth_resolutionExtension : FormallySmooth A (resolutionExtension A B).Ring :=
  inferInstanceAs (FormallySmooth A (MvPolynomial B A))

variable [HasDerivedCategory.{w} (ModuleCat.{u} B)]

/-- **The cohomology of the cotangent complex in degree `-1`** is the first homology of the naive
cotangent complex. -/
def homologyNegOneIso :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} B) (-1)).obj (CotangentComplex A B) ≅
      ModuleCat.of B (H1Cotangent A B) :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) (-1)).app (model A B) ≪≫
    SimplicialObject.Augmented.homologyNegOneIso (resolutionAugmentation_zero_surjective A B)
      exists_resolution_δ_zero_eq_of_augmentation_eq_zero
      exists_resolution_δ_zero_eq_of_δ_eq_zero ≪≫
    (resolutionExtension A B).equivH1CotangentOfFormallySmooth.toModuleIso

lemma homologyNegOneIso_hom : (homologyNegOneIso A B).hom =
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) (-1)).hom.app (model A B) ≫
      (SimplicialObject.Augmented.homologyNegOneIso (resolutionAugmentation_zero_surjective A B)
        exists_resolution_δ_zero_eq_of_augmentation_eq_zero
        exists_resolution_δ_zero_eq_of_δ_eq_zero).hom ≫
      (resolutionExtension A B).equivH1CotangentOfFormallySmooth.toModuleIso.hom :=
  (rfl)

/-- **The identification of `H⁻¹` on cocycles.** Let `J` be the kernel of `A[B] → B`. Computing
`H1Cotangent A B` as a submodule of `J/J²`, the isomorphism `homologyNegOneIso` sends the class of a
cocycle of the model to its image under `toConormal`, so the class of `∑ bᵢ ⊗ dqᵢ` goes to the class
of `∑ bᵢ (d₀ qᵢ - d₁ qᵢ)`. -/
lemma homologyπ_comp_homologyNegOneIso_hom :
    (model A B).homologyπ (-1) ≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) (-1)).inv.app (model A B) ≫
          (homologyNegOneIso A B).hom ≫
            ModuleCat.ofHom (Extension.h1Cotangentι ∘ₗ
              (resolutionExtension A B).equivH1CotangentOfFormallySmooth.symm.toLinearMap) =
      (model A B).iCycles (-1) ≫ toConormal (resolutionAugmentation_zero_surjective A B) := by
  have h : (resolutionExtension A B).equivH1CotangentOfFormallySmooth.toModuleIso.hom ≫
      ModuleCat.ofHom (Extension.h1Cotangentι ∘ₗ
        (resolutionExtension A B).equivH1CotangentOfFormallySmooth.symm.toLinearMap) =
        ModuleCat.ofHom Extension.h1Cotangentι :=
    ModuleCat.hom_ext (LinearMap.ext fun y ↦ congrArg Extension.h1Cotangentι
      ((resolutionExtension A B).equivH1CotangentOfFormallySmooth.symm_apply_apply y))
  rw [homologyNegOneIso_hom, Category.assoc]
  refine (congrArg (fun f ↦ (model A B).homologyπ (-1) ≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) (-1)).inv.app (model A B) ≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) (-1)).hom.app (model A B) ≫ f)
        ((Category.assoc ..).trans (congrArg (_ ≫ ·) h))).trans ?_
  refine (congrArg ((model A B).homologyπ (-1) ≫ ·) (Iso.inv_hom_id_app_assoc ..)).trans ?_
  exact SimplicialObject.Augmented.homologyπ_comp_homologyNegOneIso_hom ..

variable {A B} in
/-- **The conormal module.** If `A → B` is surjective with kernel `I`, then the cohomology of the
cotangent complex in degree `-1` is `I/I²`. In degree zero it vanishes
(`Algebra.CotangentComplex.isZero_homology_zero_of_surjective`). -/
def homologyNegOneIsoConormal (h : Function.Surjective (Algebra.ofId A B)) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} B) (-1)).obj (CotangentComplex A B) ≅
      ModuleCat.of B (Extension.ofSurjective _ h).Cotangent :=
  haveI : FormallySmooth A (Extension.ofSurjective _ h).Ring :=
    inferInstanceAs (FormallySmooth A A)
  homologyNegOneIso A B ≪≫
    ((Extension.ofSurjective _ h).equivH1CotangentOfFormallySmooth.symm ≪≫ₗ
      (Extension.ofSurjective _ h).h1CotangentEquivOfSurjective Function.surjective_id).toModuleIso

section Conormal

variable {A B}

variable (h : Function.Surjective (Algebra.ofId A B))

lemma homologyNegOneIsoConormal_hom : (homologyNegOneIsoConormal h).hom =
    haveI : FormallySmooth A (Extension.ofSurjective _ h).Ring :=
      inferInstanceAs (FormallySmooth A A)
    (homologyNegOneIso A B).hom ≫ ModuleCat.ofHom (Extension.h1Cotangentι ∘ₗ
      (Extension.ofSurjective _ h).equivH1CotangentOfFormallySmooth.symm.toLinearMap) := by
  rw [homologyNegOneIsoConormal, Iso.trans_hom, LinearEquiv.toModuleIso_hom, LinearEquiv.coe_trans]
  exact congrArg (fun f ↦ (homologyNegOneIso A B).hom ≫ ModuleCat.ofHom (f ∘ₗ _))
    (Extension.h1CotangentEquivOfSurjective_toLinearMap (Extension.ofSurjective _ h) _)

/-- **The conormal module on cocycles.** Let `A → B` be surjective with kernel `I`, and let
`J` be the kernel of `A[B] → B`. For any homomorphism `f : A[B] → A` over `B`, the isomorphism
`homologyNegOneIsoConormal` sends the class of a cocycle of the model to its image under
`toConormal` in `J/J²`, followed by the map `J/J² → I/I²` induced by `f`. So the class of
`∑ bᵢ ⊗ dqᵢ` goes to the class of `∑ bᵢ f(d₀ qᵢ - d₁ qᵢ)`. -/
lemma homologyπ_comp_homologyNegOneIsoConormal_hom
    (f : (resolutionExtension A B).Hom (Extension.ofSurjective _ h)) :
    (model A B).homologyπ (-1) ≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) (-1)).inv.app (model A B) ≫
          (homologyNegOneIsoConormal h).hom =
      (model A B).iCycles (-1) ≫ toConormal (resolutionAugmentation_zero_surjective A B) ≫
        ModuleCat.ofHom (R := B) (X := (resolutionExtension A B).Cotangent)
          (Extension.Cotangent.map f) := by
  have : FormallySmooth A (Extension.ofSurjective _ h).Ring :=
    inferInstanceAs (FormallySmooth A A)
  refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
  refine (ConcreteCategory.congr_hom (homologyNegOneIsoConormal_hom h) _).trans ?_
  exact (congrArg Extension.h1Cotangentι
    (Extension.H1Cotangent.map_equivH1CotangentOfFormallySmooth_symm f _).symm).trans <|
      (LinearMap.congr_fun (Extension.Cotangent.map_comp_h1Cotangentι f) _).symm.trans <|
        congrArg (Extension.Cotangent.map f)
          (ConcreteCategory.congr_hom (homologyπ_comp_homologyNegOneIso_hom A B) z)

open DerivedCategory

variable (M : Type u) [AddCommGroup M] [Module B M]

/-- **Morphisms from the cotangent complex of a quotient to `M[1]`.** If `A → B` is surjective
with kernel `I`, morphisms in the derived category of `B`-modules from `L_(B/A)` to `M` placed in
degree `-1` are the `B`-linear maps `I/I² → M`. A morphism goes to the map it induces on
cohomology in degree `-1`, through `H⁻¹(L_(B/A)) ≅ I/I²`
(`Algebra.CotangentComplex.homAddEquivConormal_apply`). -/
def homAddEquivConormal :
    (CotangentComplex A B ⟶ (singleFunctor (ModuleCat.{u} B) (-1)).obj (ModuleCat.of B M)) ≃+
      ((Extension.ofSurjective (Algebra.ofId A B) h).Cotangent →ₗ[B] M) :=
  haveI : FormallyUnramified A B := .of_surjective (Algebra.ofId A B) h
  haveI := isLE_neg_one A B
  ((homAddEquivOfIsLE (ModuleCat.of B M)).trans
    (Linear.homCongr ℤ (homologyNegOneIsoConormal h) (Iso.refl _)).toAddEquiv).trans
      ModuleCat.homAddEquiv

variable {M}

/-- The linear map `I/I² → M` corresponding to a morphism `L_(B/A) ⟶ M[1]` is the morphism induced
on cohomology in degree `-1`, precomposed with `I/I² ≅ H⁻¹(L_(B/A))`. -/
lemma homAddEquivConormal_apply
    (f : CotangentComplex A B ⟶ (singleFunctor (ModuleCat.{u} B) (-1)).obj (ModuleCat.of B M)) :
    homAddEquivConormal h M f = ((homologyNegOneIsoConormal h).inv ≫
      (homologyFunctor _ (-1)).map f ≫
        (singleFunctorCompHomologyFunctorIso _ (-1)).hom.app _).hom := by
  have : FormallyUnramified A B := .of_surjective (Algebra.ofId A B) h
  have := isLE_neg_one A B
  rw [homAddEquivConormal, AddEquiv.trans_apply, AddEquiv.trans_apply, homAddEquivOfIsLE_apply,
    ModuleCat.homAddEquiv_apply, LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply,
    Linear.homCongr_apply, Iso.refl_hom, Category.comp_id]

/-- **Naturality in the module.** Composing a morphism `L_(B/A) ⟶ M[1]` with the morphism induced
by a `B`-linear map `g : M → N` composes the corresponding map `I/I² → M` with `g`. -/
lemma homAddEquivConormal_comp {N : Type u} [AddCommGroup N] [Module B N]
    (f : CotangentComplex A B ⟶ (singleFunctor (ModuleCat.{u} B) (-1)).obj (ModuleCat.of B M))
    (g : M →ₗ[B] N) :
    homAddEquivConormal h N (f ≫ (singleFunctor _ (-1)).map (ModuleCat.ofHom g)) =
      g ∘ₗ homAddEquivConormal h M f := by
  have : FormallyUnramified A B := .of_surjective (Algebra.ofId A B) h
  have := isLE_neg_one A B
  rw [homAddEquivConormal_apply, homAddEquivConormal_apply, ← homAddEquivOfIsLE_apply,
    ← homAddEquivOfIsLE_apply, homAddEquivOfIsLE_comp, ← Category.assoc, ModuleCat.hom_comp,
    ModuleCat.hom_ofHom]

end Conormal

end CotangentComplex

end Algebra
