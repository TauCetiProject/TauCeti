/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import TauCeti.Algebra.Category.CommAlgCat.Quotient
public import TauCeti.RingTheory.Filtration.Demazure.BaseChange

/-!
# The functor of Demazure filtrations

Let `A` be a commutative ring with an ideal `I`, let `M` be an `A`-module and let `μ : ι → ℕ` be a
type. For an `A`-algebra `A'` with `A' ⊗[A] I → A' ⊗[A] A` injective, that is,
`Tor₁^A(A', A ⧸ I) = 0`, Demazure filtrations of type `μ` base change along algebra maps out of
`A'`. So `A' ↦ {Demazure filtrations of type μ on A' ⊗[A] M for I A'}` is a functor `Dem_μ(M)` on
the full subcategory of these `A`-algebras (`Ideal.DemazureFiltration.functor`).

The first step `N 1` of a Demazure filtration `N` gives a quotient `(A' ⊗[A] M) ⧸ N 1` of the
reduction `(A' ⧸ I A') ⊗[A] M`, finite locally free over `A' ⧸ I A'` of rank the first column
length `c = #{j | 0 < μ j}` of `μ`. This is a natural transformation from `Dem_μ(M)` to the functor
`A' ↦ G(c, (A' ⧸ I A') ⊗[A] M; A' ⧸ I A')`, the Grassmannian of `M` evaluated on reductions
(`Ideal.DemazureFiltration.functorToGrassmannian`).

A point `x` of the Grassmannian of `M ⧸ I • M` over `A ⧸ I` extends to a point over every
`A' ⧸ I A'`. The filtrations whose first step is that extension form a subfunctor
(`Ideal.DemazureFiltration.fiberSubfunctor`), the fibre of the first step over `x`, and it is
isomorphic to the functor `Dem_{μ - 1}(x.comapMkQ)` of Demazure filtrations of the shifted type on
the kernel of `M → (M ⧸ I • M) ⧸ x` (`Ideal.DemazureFiltration.fiberIso`). This is the recursion by
which the Demazure resolution of the Witt vector affine Grassmannian is an iterated bundle of
(perfected) Grassmannians.

## Main definitions

* `Ideal.injectiveLTensorSubtype I`: the `A`-algebras `A'` with `A' ⊗[A] I → A' ⊗[A] A` injective.
* `Ideal.DemazureFiltration.functor I μ M`: the functor of Demazure filtrations.
* `Ideal.DemazureFiltration.functorToGrassmannian I μ M`: the first step, as a natural
  transformation to the Grassmannian of `M` on reductions modulo `I`.
* `Ideal.DemazureFiltration.fiberSubfunctor x`: the filtrations whose first step is `x`.
* `Ideal.DemazureFiltration.fiberIso x`: the fibre over `x` is the functor of Demazure filtrations
  of type `μ - 1` on `x.comapMkQ`.

## Main results

* `Ideal.injectiveLTensorSubtype_of_flat`: every flat `A`-algebra belongs to the domain.
* `Ideal.DemazureFiltration.mem_fiberSubfunctor_iff_N_one`: `N` lies in the fibre over `x` exactly
  when `N 1` is the base change of `x.comapMkQ`.
* `Ideal.DemazureFiltration.map_fiberIso_hom_app_N`,
  `Ideal.DemazureFiltration.coe_fiberIso_inv_app_N_succ`: the fibre isomorphism shifts the steps by
  one.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §7, especially 7.10–7.13.
-/

public section

open CategoryTheory Finset Function Module TensorProduct
open scoped Module.Grassmannian

universe w v u

namespace Ideal

variable {A : Type u} [CommRing A]

/-- The commutative `A`-algebras `A'` for which `A' ⊗[A] I → A' ⊗[A] A` is injective, that is,
`Tor₁^A(A', A ⧸ I) = 0`. -/
def injectiveLTensorSubtype (I : Ideal A) : ObjectProperty (CommAlgCat.{w} A) :=
  fun A' ↦ Injective (I.subtype.lTensor A')

variable {I : Ideal A}

/-- Unfolds `Ideal.injectiveLTensorSubtype`. -/
theorem injectiveLTensorSubtype_iff {A' : CommAlgCat.{w} A} :
    I.injectiveLTensorSubtype A' ↔ Injective (I.subtype.lTensor A') :=
  Iff.rfl

/-- Every flat `A`-algebra `A'` has `A' ⊗[A] I → A' ⊗[A] A` injective. -/
theorem injectiveLTensorSubtype_of_flat (A' : CommAlgCat.{w} A) [Module.Flat A A'] :
    I.injectiveLTensorSubtype A' :=
  Module.Flat.lTensor_preserves_injective_linearMap _ I.injective_subtype

namespace DemazureFiltration

variable {ι : Type*} [Fintype ι]

section Functor

variable (I) (μ : ι → ℕ) (M : Type v) [AddCommGroup M] [Module A M]

-- The body is exposed so that the values of the functor are seen to be types of filtrations.
/-- **The functor of Demazure filtrations** `Dem_μ(M)`: an `A`-algebra `A'` with
`A' ⊗[A] I → A' ⊗[A] A` injective goes to the Demazure filtrations of type `μ` on `A' ⊗[A] M` for
the ideal `I A'`, and an algebra map to base change of filtrations along it. -/
@[expose]
noncomputable def functor :
    (injectiveLTensorSubtype.{w} I).FullSubcategory ⥤ Type (max v w) where
  obj A' := (I.map (algebraMap A A'.obj)).DemazureFiltration μ (A'.obj ⊗[A] M)
  map {_ B} φ := ↾(map φ.hom.hom (injectiveLTensorSubtype_iff.1 B.property))
  map_id A' := ConcreteCategory.hom_ext _ _ fun F ↦
    F.map_id (injectiveLTensorSubtype_iff.1 A'.property)
  map_comp {_ B C} φ ψ := ConcreteCategory.hom_ext _ _ fun F ↦
    F.map_comp φ.hom.hom (injectiveLTensorSubtype_iff.1 B.property) ψ.hom.hom
      (injectiveLTensorSubtype_iff.1 C.property)

variable {I μ M}

/-- The functor of Demazure filtrations acts on morphisms by base change of filtrations. -/
theorem functor_map_apply {A' B : (injectiveLTensorSubtype.{w} I).FullSubcategory} (φ : A' ⟶ B)
    (F : (functor I μ M).obj A') : (functor I μ M).map φ F =
      F.map φ.hom.hom (injectiveLTensorSubtype_iff.1 B.property) :=
  (rfl)

variable (I μ M)

/-- **The first step of a Demazure filtration, naturally in the algebra.** The filtration `N` of
`A' ⊗[A] M` goes to its quotient by `N 1`, a point over `A' ⧸ I A'` of the Grassmannian of `M`. -/
noncomputable def functorToGrassmannian :
    functor.{w} I μ M ⟶ (injectiveLTensorSubtype.{w} I).ι ⋙ CommAlgCat.reduction I ⋙
      Grassmannian.functor (R := A) (M := M) #{j | 0 < μ j} where
  app _ := ↾fun F ↦ Grassmannian.reductionEquiv _ F.toGrassmannian
  naturality _ B φ := ConcreteCategory.hom_ext _ _ fun F ↦
    (map_reductionEquiv_toGrassmannian φ.hom.hom _ (injectiveLTensorSubtype_iff.1 B.property)
      F).symm

variable {I μ M}

/-- The natural first step at `A'` is `Ideal.DemazureFiltration.toGrassmannian`, read as a point of
the Grassmannian of `M` over `A' ⧸ I A'`. -/
theorem functorToGrassmannian_app_apply (A' : (injectiveLTensorSubtype.{w} I).FullSubcategory)
    (F : (functor I μ M).obj A') :
    (functorToGrassmannian I μ M).app A' F = Grassmannian.reductionEquiv _ F.toGrassmannian :=
  (rfl)

end Functor

section Fiber

variable {μ : ι → ℕ} {M : Type v} [AddCommGroup M] [Module A M]
  (x : G(#{j | 0 < μ j}, M ⧸ I • (⊤ : Submodule A M); A ⧸ I))

/-- **The fibre of the first step.** For a point `x` of the Grassmannian of `M ⧸ I • M` over
`A ⧸ I`, the subfunctor of the Demazure filtrations of `A' ⊗[A] M` whose first step is the extension
of `x` to `A' ⧸ I A'`. -/
def fiberSubfunctor : Subfunctor (functor.{w} I μ M) where
  obj A' := {F | (functorToGrassmannian I μ M).app A' F = x.reductionBaseChange A'.obj}
  map {_ B} φ _ hF :=
    reductionEquiv_toGrassmannian_map φ.hom.hom (injectiveLTensorSubtype_iff.1 B.property) hF

variable {x}

/-- A Demazure filtration lies in the fibre over `x` exactly when its first step is the extension of
`x`. -/
@[simp]
theorem mem_fiberSubfunctor {A' : (injectiveLTensorSubtype.{w} I).FullSubcategory}
    {F : (functor I μ M).obj A'} :
    F ∈ (fiberSubfunctor x).obj A' ↔
      (functorToGrassmannian I μ M).app A' F = x.reductionBaseChange A'.obj :=
  Iff.rfl

/-- A Demazure filtration `N` lies in the fibre over `x` exactly when `N 1` is the base change of
the kernel of `x`. -/
theorem mem_fiberSubfunctor_iff_N_one
    {A' : (injectiveLTensorSubtype.{w} I).FullSubcategory} {F : (functor I μ M).obj A'} :
    F ∈ (fiberSubfunctor x).obj A' ↔ F.N 1 = x.comapMkQ.baseChange A'.obj :=
  reductionEquiv_toGrassmannian_eq_iff

variable (x)

/-- **The fibres are functors of Demazure filtrations of the shifted type.** The fibre over `x` of
the first step `Dem_μ(M) → G(#{j | 0 < μ j}, M)` is `Dem_{μ - 1}(x.comapMkQ)`: a filtration `N` with
first step `x` goes to the filtration `N 1 ⊇ N 2 ⊇ ⋯` of `A' ⊗[A] x.comapMkQ`. -/
noncomputable def fiberIso :
    (fiberSubfunctor.{w} x).toFunctor ≅ functor I (μ - 1) x.comapMkQ :=
  NatIso.ofComponents
    (fun A' ↦ (fiberBaseChangeEquiv x (injectiveLTensorSubtype_iff.1 A'.property)).toIso)
    fun {A' B} φ ↦ ConcreteCategory.hom_ext _ _ fun F ↦
      fiberBaseChangeEquiv_map x (injectiveLTensorSubtype_iff.1 A'.property) φ.hom.hom
        (injectiveLTensorSubtype_iff.1 B.property) F

/-- The steps of the filtration attached to `N` map onto the steps `N (i + 1)`. -/
theorem map_fiberIso_hom_app_N (A' : (injectiveLTensorSubtype.{w} I).FullSubcategory)
    (F : (fiberSubfunctor x).toFunctor.obj A') (i : ℕ) :
    (((fiberIso x).hom.app A' F).N i).map (x.comapMkQ.subtype.baseChange A'.obj) =
      F.val.N (i + 1) :=
  map_fiberBaseChangeEquiv_N x (injectiveLTensorSubtype_iff.1 A'.property) F i

/-- The steps, beyond the zeroth, of the filtration in the fibre attached to `G` are the images of
the steps of `G`. -/
theorem coe_fiberIso_inv_app_N_succ (A' : (injectiveLTensorSubtype.{w} I).FullSubcategory)
    (G : (functor I (μ - 1) x.comapMkQ).obj A') (i : ℕ) :
    ((fiberIso x).inv.app A' G).val.N (i + 1) =
      (G.N i).map (x.comapMkQ.subtype.baseChange A'.obj) :=
  coe_fiberBaseChangeEquiv_symm_N_succ x (injectiveLTensorSubtype_iff.1 A'.property) G i

end Fiber

end DemazureFiltration

end Ideal
