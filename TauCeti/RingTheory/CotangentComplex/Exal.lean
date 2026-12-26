/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.RingTheory.CotangentComplex.HomologyNegOne
public import TauCeti.RingTheory.Extension.SquareZero.Conormal

/-!
# Square-zero extensions of a quotient and the cotangent complex in degree `-1`

Let `A → B` be a surjective map of commutative rings with kernel `I`, and let `M` be a `B`-module.
The cotangent complex `L_(B/A)` then has no cohomology in degree zero
(`Algebra.CotangentComplex.isLE_neg_one`), and its cohomology in degree `-1` is the conormal
module `I/I²` (`Algebra.CotangentComplex.homologyNegOneIsoConormal`). Hence
morphisms in the derived category of `B`-modules from `L_(B/A)` to `M` placed in degree `-1`, that
is to `M[1]`, are the `B`-linear maps `I/I² → M`:
`Hom_(D(B))(L_(B/A), M[1]) ≃ Hom_B(I/I², M)`. These in turn classify the square-zero extensions of
`B` by `M` over `A` (`TauCeti.Exal.conormalEquiv`), which gives the degree-one universal property
of the cotangent complex for a quotient map:
`Hom_(D(B))(L_(B/A), M[1]) ≃ Exal_A(B, M)`, an isomorphism of groups natural in `M` and sending
exactly the split extensions to zero.

## Main definitions

* `Algebra.CotangentComplex.homAddEquivConormal`: the bijection
  `Hom_(D(B))(L_(B/A), M[1]) ≃+ Hom_B(I/I², M)`, taking the morphism induced on cohomology in
  degree `-1`.
* `Algebra.CotangentComplex.homAddEquivExal`: the bijection
  `Hom_(D(B))(L_(B/A), M[1]) ≃+ Exal_A(B, M)`.

## Main results

* `Algebra.CotangentComplex.homAddEquivConormal_comp`,
  `Algebra.CotangentComplex.homAddEquivExal_comp`: both bijections are natural in `M`.
* `Algebra.CotangentComplex.homAddEquivExal_symm_extensionClass_eq_zero_iff`: the morphism
  corresponding to an extension vanishes if and only if the extension splits.

## References

* The Stacks Project, The Cotangent Complex, Lemma 92.11.3
  ([Tag 08RB](https://stacks.math.columbia.edu/tag/08RB)).
* L. Illusie, *Complexe cotangent et déformations I*, Lecture Notes in Math. 239, Springer, 1971,
  Chapitre III, Théorème 1.2.3.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory

universe w u

namespace Algebra.CotangentComplex

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [HasDerivedCategory.{w} (ModuleCat.{u} B)] (h : Function.Surjective (Algebra.ofId A B))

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

variable (M) in
/-- **Square-zero extensions of a quotient as morphisms from the cotangent complex.** If `A → B` is
surjective, morphisms in the derived category of `B`-modules from `L_(B/A)` to `M[1]` are the
isomorphism classes of square-zero extensions of `B` by `M` over `A`, with the Baer sum as
addition. A morphism and an extension correspond when they give the same map `I/I² → M`
(`Algebra.CotangentComplex.conormalEquiv_homAddEquivExal`). -/
def homAddEquivExal :
    (CotangentComplex A B ⟶ (singleFunctor (ModuleCat.{u} B) (-1)).obj (ModuleCat.of B M)) ≃+
      TauCeti.Exal A B M :=
  (homAddEquivConormal h M).trans (TauCeti.Exal.conormalEquiv h).symm

/-- The conormal map of the extension class corresponding to a morphism `L_(B/A) ⟶ M[1]` is the
map induced by the morphism on cohomology in degree `-1`. -/
@[simp]
lemma conormalEquiv_homAddEquivExal
    (f : CotangentComplex A B ⟶ (singleFunctor (ModuleCat.{u} B) (-1)).obj (ModuleCat.of B M)) :
    TauCeti.Exal.conormalEquiv h (homAddEquivExal h M f) = homAddEquivConormal h M f :=
  (TauCeti.Exal.conormalEquiv h).apply_symm_apply _

/-- The morphism `L_(B/A) ⟶ M[1]` corresponding to the class of an extension `E` is the one
corresponding to the conormal map of `E`. -/
@[simp]
lemma homAddEquivExal_symm_extensionClass (E : TauCeti.SquareZeroExtension.{u} A B M) :
    (homAddEquivExal h M).symm E.extensionClass =
      (homAddEquivConormal h M).symm (E.conormalMap h) := by
  rw [homAddEquivExal, AddEquiv.symm_trans_apply, AddEquiv.symm_symm,
    TauCeti.Exal.conormalEquiv_extensionClass]

/-- The morphism `L_(B/A) ⟶ M[1]` corresponding to an extension vanishes if and only if the
extension splits. -/
theorem homAddEquivExal_symm_extensionClass_eq_zero_iff
    (E : TauCeti.SquareZeroExtension.{u} A B M) :
    (homAddEquivExal h M).symm E.extensionClass = 0 ↔ Nonempty E.Splitting := by
  rw [homAddEquivExal_symm_extensionClass, AddEquiv.map_eq_zero_iff, E.conormalMap_eq_zero_iff]

/-- **Naturality in the module.** Composing a morphism `L_(B/A) ⟶ M[1]` with the morphism induced
by a `B`-linear map `g : M → N` pushes the corresponding extension out along `g`. -/
lemma homAddEquivExal_comp {N : Type u} [AddCommGroup N] [Module B N]
    (f : CotangentComplex A B ⟶ (singleFunctor (ModuleCat.{u} B) (-1)).obj (ModuleCat.of B M))
    (g : M →ₗ[B] N) :
    homAddEquivExal h N (f ≫ (singleFunctor _ (-1)).map (ModuleCat.ofHom g)) =
      TauCeti.Exal.map g (homAddEquivExal h M f) := by
  apply (TauCeti.Exal.conormalEquiv h).injective
  rw [conormalEquiv_homAddEquivExal, TauCeti.Exal.conormalEquiv_map, conormalEquiv_homAddEquivExal,
    homAddEquivConormal_comp]

end Algebra.CotangentComplex
