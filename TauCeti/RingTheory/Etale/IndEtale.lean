/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Ind
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Unramified.LocalStructure
import TauCeti.Algebra.Category.AlgCat.FilteredColimits
import TauCeti.Algebra.Category.CommAlgCat.BaseChange
import TauCeti.Algebra.Category.CommAlgCat.FilteredColimits
import TauCeti.Algebra.Category.CommAlgCat.Localization
import TauCeti.RingTheory.Flat.Colimit
import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.QuasiFinite.Basic
import TauCeti.CategoryTheory.Limits.ConcreteCategory.Basic
import TauCeti.RingTheory.RingHom.Etale

/-!
# Ind-étale algebras

An algebra `S` over a commutative ring `R` is *ind-étale* if it is a small filtered colimit of
étale `R`-algebras, the colimit being taken in the category of commutative `R`-algebras. The
henselization of a pair, built as the filtered colimit of its étale neighbourhoods, is the
motivating example, and ind-étale algebras are the local building blocks of the pro-étale
topology of Bhatt and Scholze. Their first property is flatness, which comes from the general
fact that filtered colimits of flat modules are flat.

## Main definitions and results

* `TauCeti.Algebra.IndEtale R S`: the `R`-algebra `S` is a small filtered colimit of étale
  `R`-algebras.
* `TauCeti.Algebra.IndEtale.of_isColimit`: the point of a colimit cocone of a small filtered
  diagram of étale algebras is ind-étale.
* `TauCeti.Algebra.IndEtale.of_etale`: an étale algebra is ind-étale.
* `TauCeti.Algebra.IndEtale.of_equiv`: being ind-étale is invariant under isomorphism.
* `TauCeti.Algebra.IndEtale.exists_etale_forall_aeval_eq_zero`: finitely many polynomial
  equations satisfied by finitely many elements of an ind-étale algebra are already satisfied at
  an étale stage; `TauCeti.Algebra.IndEtale.exists_etale_aeval_eq_zero` is the case of one
  equation, and `TauCeti.Algebra.IndEtale.exists_etale_algHom_apply_eq` lifts a single element.
* `TauCeti.Algebra.IndEtale.flat`: an ind-étale algebra is flat (Stacks, Lemma 10.39.3 (05UU)).
* `TauCeti.Algebra.IndEtale.isAlgebraic`: an ind-étale algebra over a domain is algebraic, as
  étale algebras are quasi-finite.
* `TauCeti.Algebra.IndEtale.baseChange`: ind-étale algebras remain ind-étale after arbitrary
  extension of scalars; `TauCeti.Algebra.IndEtale.tensorProduct_right` has the factors in the other
  order.
* `TauCeti.Algebra.IndEtale.of_isLocalization`: every localization is ind-étale, as the filtered
  colimit of the étale principal localizations at finite products of denominators.
* `TauCeti.Algebra.IndEtale.iff_ind_etale`: `S` is ind-étale over `R` if and only if its
  structure map is a filtered colimit of étale ring maps, in the sense of Mathlib's
  `CategoryTheory.MorphismProperty.ind` on commutative rings.
* `TauCeti.Algebra.IndEtale.comp`: ind-étale algebras are stable under composition
  (Stacks, Tag 0BSI).

## Implementation notes

The base ring, the algebra and the indexing category live in a single universe `u`, so that the
colimit is a small colimit in `CommAlgCat.{u} R`, whose forgetful functors to algebras, modules
and types preserve small filtered colimits.

## References

* [Stacks Project, Tag 05UU](https://stacks.math.columbia.edu/tag/05UU)
* [Stacks Project, Tag 0BSI](https://stacks.math.columbia.edu/tag/0BSI)
* B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015),
  Definition 2.2.1
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u

namespace TauCeti.Algebra

/-- An `R`-algebra `S` is *ind-étale* if it is the colimit, in the category of commutative
`R`-algebras, of a small filtered diagram of étale `R`-algebras. -/
class IndEtale (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] : Prop where
  /-- `S` is a small filtered colimit of étale algebras in `CommAlgCat R`. -/
  ind_etale : ObjectProperty.ind.{u} (fun A : CommAlgCat.{u} R => Algebra.Etale R A)
    (CommAlgCat.of R S)

namespace IndEtale

variable {R S S' : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing S'] [Algebra R S']

/-- The point of a colimit cocone of a small filtered diagram of étale `R`-algebras is ind-étale,
and so is every `R`-algebra isomorphic to it. -/
theorem of_isColimit {J : Type u} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommAlgCat.{u} R}
    (hD : ∀ j, Algebra.Etale R (D.obj j)) {c : Cocone D} (hc : IsColimit c) (e : c.pt ≃ₐ[R] S) :
    IndEtale R S :=
  ⟨ObjectProperty.prop_of_iso _ (CommAlgCat.isoMk e)
    ⟨J, inferInstance, inferInstance, ⟨D, _, hc⟩, hD⟩⟩

/-- An étale algebra is ind-étale, as the colimit of the diagram consisting of itself. -/
instance of_etale [Algebra.Etale R S] : IndEtale R S :=
  ⟨ObjectProperty.le_ind _ _ ‹_›⟩

/-- Being ind-étale is invariant under isomorphism of algebras. -/
theorem of_equiv [IndEtale R S] (e : S ≃ₐ[R] S') : IndEtale R S' :=
  ⟨ObjectProperty.prop_of_iso _ (CommAlgCat.isoMk e) (IndEtale.ind_etale (R := R) (S := S))⟩

/-- **Systems of equations in an ind-étale algebra are solved at an étale stage.** If finitely
many elements `x` of an ind-étale `R`-algebra `S` satisfy finitely many polynomial equations
`P k (x) = 0` with coefficients in `R`, then there are an étale `R`-algebra `D`, an `R`-algebra map
`g : D → S` and elements `y` of `D` with `g ∘ y = x` and `P k (y) = 0` for every `k`. -/
theorem exists_etale_forall_aeval_eq_zero [IndEtale R S] {ι κ : Type*} [Finite ι] [Finite κ]
    (x : ι → S) (P : κ → MvPolynomial ι R) (hP : ∀ k, MvPolynomial.aeval x (P k) = 0) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra R D) (_ : Algebra.Etale R D) (g : D →ₐ[R] S)
      (y : ι → D), g ∘ y = x ∧ ∀ k, MvPolynomial.aeval y (P k) = 0 := by
  obtain ⟨J, _, _, pres, hD⟩ := IndEtale.ind_etale (R := R) (S := S)
  -- Lift `x` to a stage `k` of the presentation.
  obtain ⟨k, y, hy⟩ := Limits.Concrete.isColimit_exists_rep_fin pres.diag pres.isColimit x
  have hy' : (pres.ι.app k).hom ∘ y = x := funext hy
  -- Each `P c (y)` maps to `P c (x) = 0` in the colimit, so they all vanish at a later stage `l`.
  obtain ⟨l, f, hf⟩ := Limits.Concrete.isColimit_exists_of_rep_eq_fin pres.diag pres.isColimit
    (x := fun c ↦ MvPolynomial.aeval y (P c)) (y := 0) fun c ↦ by
      rw [Pi.zero_apply, MvPolynomial.comp_aeval_apply, map_zero, ← hP c]
      exact congrArg (MvPolynomial.aeval · (P c)) hy'
  refine ⟨pres.diag.obj l, inferInstance, inferInstance, hD l, (pres.ι.app l).hom,
    (pres.diag.map f).hom ∘ y, ?_, fun c ↦ ?_⟩
  · ext i
    simp [← hy']
  · have h := hf c
    rwa [Pi.zero_apply, map_zero, MvPolynomial.comp_aeval_apply] at h

/-- **Equations in an ind-étale algebra are solved at an étale stage.** If finitely many elements
`x` of an ind-étale `R`-algebra `S` satisfy a polynomial equation `P(x) = 0` with coefficients in
`R`, then there are an étale `R`-algebra `D`, an `R`-algebra map `g : D → S` and elements `y` of
`D` with `g ∘ y = x` and `P(y) = 0`. -/
theorem exists_etale_aeval_eq_zero [IndEtale R S] {ι : Type*} [Finite ι] (x : ι → S)
    (P : MvPolynomial ι R) (hP : MvPolynomial.aeval x P = 0) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra R D) (_ : Algebra.Etale R D) (g : D →ₐ[R] S)
      (y : ι → D), g ∘ y = x ∧ MvPolynomial.aeval y P = 0 := by
  obtain ⟨D, _, _, _, g, y, hy, hP⟩ :=
    exists_etale_forall_aeval_eq_zero x (fun _ : Unit ↦ P) fun _ ↦ hP
  exact ⟨D, inferInstance, inferInstance, inferInstance, g, y, hy, hP ()⟩

/-- Every element of an ind-étale `R`-algebra `S` is the image of an element of an étale
`R`-algebra. -/
theorem exists_etale_algHom_apply_eq [IndEtale R S] (x : S) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra R D) (_ : Algebra.Etale R D) (g : D →ₐ[R] S)
      (y : D), g y = x := by
  obtain ⟨D, _, _, _, g, y, hy, -⟩ := exists_etale_aeval_eq_zero (R := R) ![x] 0 (map_zero _)
  exact ⟨D, inferInstance, inferInstance, inferInstance, g, y 0, by simpa using congrFun hy 0⟩

/-- An ind-étale algebra is flat: it is a filtered colimit of étale, hence flat, modules. -/
instance flat [IndEtale R S] : Module.Flat R S := by
  obtain ⟨J, _, _, pres, hD⟩ := IndEtale.ind_etale (R := R) (S := S)
  -- The forgetful functors to algebras and to modules do not change the underlying type or the
  -- `R`-module structure, so the stages and the colimit below are the original algebras with
  -- their `R`-module structures.
  let G := forget₂ (CommAlgCat.{u} R) (AlgCat.{u} R) ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)
  have (j : J) : Module.Flat R ((pres.diag ⋙ G).obj j) :=
    have := hD j
    inferInstanceAs (Module.Flat R (pres.diag.obj j))
  exact Module.Flat.of_isColimit (isColimitOfPreserves G pres.isColimit)

variable (R S) in
/-- **Ind-étale algebras over a domain are algebraic.** Every element of an ind-étale algebra over
a domain `R` comes from an étale `R`-algebra, which is quasi-finite and hence algebraic over `R`
(`Algebra.QuasiFinite.isAlgebraic`). -/
instance isAlgebraic [IsDomain R] [IndEtale R S] : _root_.Algebra.IsAlgebraic R S where
  isAlgebraic x := by
    obtain ⟨D, _, _, _, g, y, rfl⟩ := exists_etale_algHom_apply_eq (R := R) x
    exact (_root_.Algebra.IsAlgebraic.isAlgebraic y).algHom g

/-- Ind-étale algebras are stable under arbitrary base change: tensoring a filtered étale
presentation with the new base preserves both the colimit and étaleness of its stages. -/
instance baseChange (T : Type u) [CommRing T] [Algebra R T] [IndEtale R S] :
    IndEtale T (T ⊗[R] S) := by
  obtain ⟨J, _, _, pres, hD⟩ := IndEtale.ind_etale (R := R) (S := S)
  let F := CommAlgCat.extendScalars R T
  -- By `extendScalars_obj`, `F.obj A` is definitionally `T ⊗[R] A` as a `T`-algebra.
  -- Mapping the cocone sends its point `S` to `T ⊗[R] S` by `rfl`, so the comparison
  -- with the target algebra below is `AlgEquiv.refl`.
  have h (j : J) : Algebra.Etale T (F.obj (pres.diag.obj j)) := by
    have := hD j
    exact inferInstanceAs (Algebra.Etale T (T ⊗[R] pres.diag.obj j))
  exact of_isColimit h (isColimitOfPreserves F pres.isColimit) AlgEquiv.refl

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Base change of ind-étale algebras with the factors in the other order: if `S` is ind-étale over
`R`, then `S ⊗[R] T` is ind-étale over its right factor `T`. -/
theorem tensorProduct_right (T : Type u) [CommRing T] [Algebra R T] [IndEtale R S] :
    IndEtale T (S ⊗[R] T) :=
  .of_equiv (Algebra.TensorProduct.commRight R T S)

/-- Every localization is ind-étale: invert finite sets of denominators first and take their
filtered colimit. The submonoid may contain zero, and the base ring need not be Noetherian. -/
theorem of_isLocalization (M : Submonoid R) [IsLocalization M S] : IndEtale R S := by
  apply of_isColimit (D := M.localizationAwayDiagram)
    (c := M.localizationAwayCocone S) (fun s ↦ ?_)
    (M.localizationAwayCoconeIsColimit S)
    (CommAlgCat.algEquivOfIso (eqToIso (M.localizationAwayCocone_pt S)))
  rw [Submonoid.localizationAwayDiagram_obj]
  exact Algebra.Etale.of_isLocalizationAway (R := R)
    (A := Localization.Away (∏ x ∈ s, (x : R))) (∏ x ∈ s, (x : R))

/-- The canonical localization algebra is ind-étale over its base ring. -/
instance localization (M : Submonoid R) : IndEtale R (Localization M) :=
  of_isLocalization M

/-- An `R`-algebra is ind-étale if and only if its structure map is a filtered colimit of étale
ring maps, in the sense of `MorphismProperty.ind` on commutative rings. The two notions are
related by the equivalence between commutative `R`-algebras and commutative rings under `R`. -/
theorem iff_ind_etale : IndEtale R S ↔ MorphismProperty.ind.{u}
    (RingHom.toMorphismProperty RingHom.Etale) (CommRingCat.ofHom (algebraMap R S)) := by
  have : (RingHom.toMorphismProperty RingHom.Etale).RespectsIso :=
    RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.Etale.respectsIso
  have h := ObjectProperty.ind_inverseImage_eq_of_isEquivalence.{u}
    (RingHom.toMorphismProperty RingHom.Etale).underObj
    (commAlgCatEquivUnder (CommRingCat.of R)).functor
  have he : (RingHom.toMorphismProperty RingHom.Etale).underObj.inverseImage
      (commAlgCatEquivUnder (CommRingCat.of R)).functor =
        fun A : CommAlgCat.{u} R ↦ Algebra.Etale R A := by
    ext A
    exact RingHom.etale_algebraMap (R := R) (S := A)
  have key := Iff.of_eq (congrFun h (CommAlgCat.of R S))
  rw [he] at key
  rw [MorphismProperty.ind_iff_ind_underMk]
  -- The equivalence sends `S` to `Under.mk (CommRingCat.ofHom (algebraMap R S))` by definition.
  exact ⟨fun h' ↦ key.mp h'.ind_etale, fun h' ↦ ⟨key.mpr h'⟩⟩

/-- Ind-étale algebras are stable under composition: an ind-étale algebra over an ind-étale
`R`-algebra is ind-étale over `R` (Stacks, Tag 0BSI). -/
theorem comp (T : Type u) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [IndEtale R S] [IndEtale S T] : IndEtale R T := by
  rw [iff_ind_etale, IsScalarTower.algebraMap_eq R S T, CommRingCat.ofHom_comp]
  exact MorphismProperty.comp_mem _ _ _ (iff_ind_etale.mp ‹_›) (iff_ind_etale.mp ‹_›)

end IndEtale

-- Localization at a prime is ind-étale, without any finite-presentation hypothesis.
example (p : Ideal ℤ) [p.IsPrime] : IndEtale ℤ (Localization.AtPrime p) :=
  inferInstance

-- The fraction field is an ind-étale algebra as well.
example : IndEtale ℤ ℚ := IndEtale.of_isLocalization (nonZeroDivisors ℤ)

-- Inverting all elements, including zero, is allowed.
example (R : Type u) [CommRing R] : IndEtale R (Localization (⊤ : Submonoid R)) :=
  inferInstance

-- `ℤ ⧸ 2` is not ind-étale over `ℤ`: it is not flat, since multiplication by `2` kills `1`.
example : ¬ IndEtale ℤ (ZMod 2) := by
  intro _
  exact not_flat_int_zmod one_lt_two inferInstance

end TauCeti.Algebra
