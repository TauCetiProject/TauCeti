/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.RingTheory.Etale.BaseChange
public import TauCeti.RingTheory.Patching.Algebra

import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Smooth.Fiber

/-!
# Patching of finite étale algebras over an exact square

Let `R → R₁, R₂ → L` be an exact square of commutative rings (`TauCeti.ExactSquare`). Assume that
the first comparison map of each finite projective patching datum is surjective
(`TauCeti.UniversalPatching`), and that each maximal ideal of `R` comes from a prime of `R₁` or of
`R₂` (`TauCeti.ExactSquare.CoversMaximal`). Then a finite étale `R`-algebra is the same as a finite
étale `R₁`-algebra and a finite étale `R₂`-algebra with an isomorphism of their extensions to `L`.

The quasi-inverse is the algebra of sections `TauCeti.PatchingData.sectionsSubalgebra` of
`TauCeti.RingTheory.Patching.Algebra`, where the statements that do not need étaleness are proved.

## Main definitions

* `TauCeti.FiniteEtalePatchingData`: the category of finite étale patching data, a categorical
  pullback.
* `TauCeti.finiteEtalePatchingFunctor`: base change from finite étale `R`-algebras to finite étale
  patching data.
* `TauCeti.ExactSquare.finiteEtalePatchingFunctorFullyFaithful`: this functor is fully faithful for
  each exact square, without the other two assumptions.
* `TauCeti.ExactSquare.finiteEtalePatchingEquiv`: under all three assumptions it is an equivalence,
  with quasi-inverse the algebra of sections.

## Main results

* `TauCeti.ExactSquare.CoversMaximal.etale`: when the primes of `R₁` and `R₂` cover the maximal
  ideals of `R`, a finite projective `R`-algebra is étale if its extensions to `R₁` and `R₂` are.
* `TauCeti.ExactSquare.etale_sectionsSubalgebra`: under all three assumptions the algebra of
  sections of two finite étale algebras is étale.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Corollary 1.3.10. There étaleness is checked with the trace pairing; here the module of Kähler
  differentials is zero because its extensions to `R₁` and `R₂` are zero.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

namespace TauCeti

universe u

/-! ### Étaleness is detected on the two corners -/

section Detection

variable {R R₁ R₂ : Type*} [CommRing R] [CommRing R₁] [CommRing R₂] [Algebra R R₁] [Algebra R R₂]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Suppose that every maximal ideal of `R` comes from a prime of `R₁` or of `R₂`. A finite
`R`-algebra is formally unramified if its extensions to `R₁` and to `R₂` are. -/
theorem ExactSquare.CoversMaximal.formallyUnramified (hcover : ExactSquare.CoversMaximal R R₁ R₂)
    (A : Type*) [CommRing A] [Algebra R A] [Module.Finite R A]
    [Algebra.FormallyUnramified R₁ (R₁ ⊗[R] A)] [Algebra.FormallyUnramified R₂ (R₂ ⊗[R] A)] :
    Algebra.FormallyUnramified R A := by
  have : Module.Finite R Ω[A⁄R] := .trans A _
  have := (KaehlerDifferential.tensorKaehlerEquivBase R R₁ A (R₁ ⊗[R] A)).subsingleton
  have := (KaehlerDifferential.tensorKaehlerEquivBase R R₂ A (R₂ ⊗[R] A)).subsingleton
  exact ⟨hcover.subsingleton_of_tensorProduct Ω[A⁄R]⟩

/-- Suppose that every maximal ideal of `R` comes from a prime of `R₁` or of `R₂`. A finite
projective `R`-algebra is étale if its extensions to `R₁` and to `R₂` are. -/
theorem ExactSquare.CoversMaximal.etale (hcover : ExactSquare.CoversMaximal R R₁ R₂)
    (A : Type*) [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Projective R A]
    [Algebra.Etale R₁ (R₁ ⊗[R] A)] [Algebra.Etale R₂ (R₂ ⊗[R] A)] : Algebra.Etale R A := by
  have := hcover.formallyUnramified A
  have := Module.finitePresentation_of_projective R A
  exact .of_formallyUnramified_of_flat

end Detection

variable {R R₁ R₂ L : Type u} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing L]
  [Algebra R R₁] [Algebra R R₂] [Algebra R₁ L] [Algebra R₂ L]

/-! ### The algebra of sections of two finite étale algebras -/

namespace ExactSquare

open PatchingData

variable [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L] (h : ExactSquare R R₁ R₂ L)
include h

/-- **Kedlaya–Liu, Corollary 1.3.10**, on objects: over an exact square with surjective first
comparison maps and maximal-ideal covering, the algebra of sections of two finite étale algebras
identified over the overlap is étale. -/
theorem etale_sectionsSubalgebra (hs : UniversalPatching R R₁ R₂ L)
    (hcover : CoversMaximal R R₁ R₂) {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂]
    [Algebra R₁ A₁] [Algebra R₂ A₂] [Algebra R A₁] [Algebra R A₂]
    [IsScalarTower R R₁ A₁] [IsScalarTower R R₂ A₂] [Module.Finite R₁ A₁] [Module.Finite R₂ A₂]
    [Algebra.Etale R₁ A₁] [Algebra.Etale R₂ A₂] (α : L ⊗[R₁] A₁ ≃ₐ[L] L ⊗[R₂] A₂) :
    Algebra.Etale R (sectionsSubalgebra R α) := by
  have := Algebra.Etale.projective_of_finite R₁ A₁
  have := Algebra.Etale.projective_of_finite R₂ A₂
  have := h.finite_sectionsSubalgebra hs α
  have := h.projective_sectionsSubalgebra hs α hcover
  have := Algebra.Etale.of_equiv (h.compareLeftAlgEquiv hs α).symm
  have := Algebra.Etale.of_equiv (h.compareRightAlgEquiv hs α).symm
  exact hcover.etale _

end ExactSquare

/-! ### The equivalence of categories -/

section Category

open CommAlgCat CommAlgCat.FiniteEtale PatchingData

variable (R₁ R₂ L) in
/-- The category of finite étale patching data over `R₁ → L ← R₂`: the categorical pullback of the
base change functors from finite étale algebras over `R₁` and over `R₂` to those over `L`. An object
is a triple `(A₁, A₂, α)` with `α : L ⊗[R₁] A₁ ≅ L ⊗[R₂] A₂` an isomorphism of `L`-algebras; a
morphism is a pair of algebra maps compatible with the isomorphisms. -/
-- An abbreviation, so that the category structure of the pullback is found.
abbrev FiniteEtalePatchingData : Type (u + 1) :=
  CategoricalPullback (baseChange.{u} R₁ L) (baseChange.{u} R₂ L)

namespace FiniteEtalePatchingData

/-- The identification of the two pieces of a finite étale patching datum over the overlap, as an
isomorphism of algebras. -/
def transition (X : FiniteEtalePatchingData R₁ R₂ L) :
    L ⊗[R₁] X.fst.obj ≃ₐ[L] L ⊗[R₂] X.snd.obj :=
  algEquivOfIso (A := ((baseChange.{u} R₁ L).obj X.fst).obj)
    (B := ((baseChange.{u} R₂ L).obj X.snd).obj) ((finiteEtale L).ι.mapIso X.iso)

/-- The identification over the overlap applies the isomorphism of the categorical pullback. -/
theorem transition_apply (X : FiniteEtalePatchingData R₁ R₂ L) (x : L ⊗[R₁] X.fst.obj) :
    X.transition x = X.iso.hom.hom.hom x :=
  (rfl)

/-- The two components of a morphism of finite étale patching data are compatible with the
identifications over the overlap. -/
theorem transition_map {X Y : FiniteEtalePatchingData R₁ R₂ L} (f : X ⟶ Y)
    (x : L ⊗[R₁] X.fst.obj) :
    Y.transition (Algebra.TensorProduct.map (.id L L) f.fst.hom.hom x) =
      Algebra.TensorProduct.map (.id L L) f.snd.hom.hom (X.transition x) := by
  have w := congr($(f.w).hom.hom x)
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    CommAlgCat.hom_comp, CommAlgCat.hom_comp] at w
  rw [transition_apply, transition_apply]
  -- By definition `baseChange` sends a map `g` to `Algebra.TensorProduct.map (.id _ _) g`. No `rw`
  -- does this step, because the source and target of the map unfold with it.
  exact w

variable (R) in
/-- The first piece of a finite étale patching datum, as an algebra over the base. -/
-- An abbreviation, as for `Algebra.compHom`: it is used as a local instance.
abbrev algebraFst (X : FiniteEtalePatchingData R₁ R₂ L) : Algebra R X.fst.obj :=
  .compHom _ (algebraMap R R₁)

variable (R) in
/-- The second piece of a finite étale patching datum, as an algebra over the base. -/
-- An abbreviation, as for `Algebra.compHom`: it is used as a local instance.
abbrev algebraSnd (X : FiniteEtalePatchingData R₁ R₂ L) : Algebra R X.snd.obj :=
  .compHom _ (algebraMap R R₂)

attribute [local instance] algebraFst algebraSnd

/-- The `R`-algebra structure of the first piece factors through `R₁`. -/
instance (X : FiniteEtalePatchingData R₁ R₂ L) : IsScalarTower R R₁ X.fst.obj :=
  .of_algebraMap_eq fun _ ↦ rfl

/-- The `R`-algebra structure of the second piece factors through `R₂`. -/
instance (X : FiniteEtalePatchingData R₁ R₂ L) : IsScalarTower R R₂ X.snd.obj :=
  .of_algebraMap_eq fun _ ↦ rfl

variable [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]

variable (R) in
/-- The `R`-algebra of sections of a finite étale patching datum `(A₁, A₂, α)`: the pairs
`(x₁, x₂)` in `A₁ × A₂` with `α (1 ⊗ x₁) = 1 ⊗ x₂`. -/
-- An abbreviation, so that the lemmas about `sectionsSubalgebra` apply.
abbrev sections (X : FiniteEtalePatchingData R₁ R₂ L) : Subalgebra R (X.fst.obj × X.snd.obj) :=
  sectionsSubalgebra R X.transition

end FiniteEtalePatchingData

open FiniteEtalePatchingData

attribute [local instance] algebraFst algebraSnd

variable [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]

variable (R R₁ R₂ L) in
/-- The functor from finite étale `R`-algebras to finite étale patching data that sends `A` to
`(R₁ ⊗[R] A, R₂ ⊗[R] A)`, with the identification of both extensions with `L ⊗[R] A`. -/
-- Exposed so that the pieces of the image are definitionally the base changes of `A`.
@[expose, simps! obj_fst obj_snd map_fst map_snd]
noncomputable def finiteEtalePatchingFunctor :
    FiniteEtale.{u} R ⥤ FiniteEtalePatchingData R₁ R₂ L :=
  (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
    { fst := baseChange.{u} R R₁
      snd := baseChange.{u} R R₂
      iso := baseChangeCompIso R R₁ L ≪≫ (baseChangeCompIso R R₂ L).symm }

/-- The identification over the overlap in the patching datum of a finite étale algebra is the
canonical identification. -/
theorem transition_finiteEtalePatchingFunctor_obj (A : FiniteEtale.{u} R)
    (x : L ⊗[R₁] (R₁ ⊗[R] A.obj)) :
    ((finiteEtalePatchingFunctor R R₁ R₂ L).obj A).transition x =
      canAlgEquiv R R₁ R₂ L A.obj x := by
  -- `change`: the components of the functor into the pullback have no lemma for `transition`. In
  -- the last step the composite of the two isomorphisms given by `cancelBaseChange` unfolds.
  change ((baseChangeCompIso R R₁ L).hom.app A ≫ (baseChangeCompIso R R₂ L).inv.app A).hom.hom x = _
  rw [baseChangeCompIso_hom_app, baseChangeCompIso_inv_app]
  exact (AlgEquiv.symm_apply_eq _).mpr (cancelBaseChange_canAlgEquiv A.obj x).symm

/-- The identification over the overlap in the patching datum of a finite étale algebra `A` sends
`1 ⊗ (1 ⊗ a)` to `1 ⊗ (1 ⊗ a)`. -/
@[simp]
theorem transition_finiteEtalePatchingFunctor_obj_one_tmul (A : FiniteEtale.{u} R) (a : A.obj) :
    ((finiteEtalePatchingFunctor R R₁ R₂ L).obj A).transition
        ((1 : L) ⊗ₜ[R₁] ((1 : R₁) ⊗ₜ[R] a)) = (1 : L) ⊗ₜ[R₂] ((1 : R₂) ⊗ₜ[R] a) :=
  (transition_finiteEtalePatchingFunctor_obj A ((1 : L) ⊗ₜ[R₁] ((1 : R₁) ⊗ₜ[R] a))).trans
    ((canAlgEquiv_tmul A.obj 1 1 a).trans (by rw [one_smul]))

/-- A morphism between the patching data of two finite étale algebras `A` and `B` is a pair of
algebra maps that agree over the overlap on the elements `1 ⊗ a`. -/
private theorem canAlgEquiv_one_tmul_hom {A B : FiniteEtale.{u} R}
    (f : (finiteEtalePatchingFunctor R R₁ R₂ L).obj A ⟶
      (finiteEtalePatchingFunctor R R₁ R₂ L).obj B) (a : A.obj) :
    canAlgEquiv R R₁ R₂ L B.obj (1 ⊗ₜ f.fst.hom.hom ((1 : R₁) ⊗ₜ[R] a)) =
      1 ⊗ₜ f.snd.hom.hom ((1 : R₂) ⊗ₜ[R] a) := by
  -- The pieces of the two data are the base changes of `A` and `B` only after the functor unfolds.
  -- So `Algebra.TensorProduct.map_tmul` is not applied by `rw`, but holds by definition.
  have key := transition_map f ((1 : L) ⊗ₜ[R₁] ((1 : R₁) ⊗ₜ[R] a))
  rw [transition_finiteEtalePatchingFunctor_obj_one_tmul] at key
  exact (transition_finiteEtalePatchingFunctor_obj B _).symm.trans key

variable (R₁ R₂ L) in
/-- The map `a ↦ (1 ⊗ a, 1 ⊗ a)` from a finite étale algebra to the algebra of sections of its
patching datum. -/
-- Not `canUnitAlgHom`: the pieces of a patching datum are `R`-algebras through `R₁` and `R₂`. On
-- `R₁ ⊗[R] A` this structure equals that of the tensor product, but not by definition.
noncomputable def finiteEtaleUnit (A : FiniteEtale.{u} R) :
    A.obj →ₐ[R] ((finiteEtalePatchingFunctor R R₁ R₂ L).obj A).sections R :=
  sectionsSubalgebraLift ((finiteEtalePatchingFunctor R R₁ R₂ L).obj A).transition
    (AlgHom.id R₁ (R₁ ⊗[R] A.obj)) (AlgHom.id R₂ (R₂ ⊗[R] A.obj))
    (transition_finiteEtalePatchingFunctor_obj_one_tmul A)

/-- The unit sends `a` to the section `(1 ⊗ a, 1 ⊗ a)`. -/
@[simp]
theorem coe_finiteEtaleUnit_apply (A : FiniteEtale.{u} R) (a : A.obj) :
    (finiteEtaleUnit R₁ R₂ L A a).val =
      (((1 : R₁) ⊗ₜ[R] a, (1 : R₂) ⊗ₜ[R] a) : (R₁ ⊗[R] A.obj) × (R₂ ⊗[R] A.obj)) :=
  coe_sectionsSubalgebraLift_apply
    ((finiteEtalePatchingFunctor R R₁ R₂ L).obj A).transition
    (AlgHom.id R₁ (R₁ ⊗[R] A.obj)) (AlgHom.id R₂ (R₂ ⊗[R] A.obj))
    (transition_finiteEtalePatchingFunctor_obj_one_tmul A) a

/-- The unit is natural in the finite étale algebra. -/
private theorem sectionsSubalgebraMap_finiteEtaleUnit {A B : FiniteEtale.{u} R} (f : A ⟶ B)
    (a : A.obj) :
    sectionsSubalgebraMap R ((finiteEtalePatchingFunctor R R₁ R₂ L).map f).fst.hom.hom
        ((finiteEtalePatchingFunctor R R₁ R₂ L).map f).snd.hom.hom
        (transition_map ((finiteEtalePatchingFunctor R R₁ R₂ L).map f))
        (finiteEtaleUnit R₁ R₂ L A a) = finiteEtaleUnit R₁ R₂ L B (f.hom.hom a) := by
  refine Subtype.ext ?_
  rw [coe_sectionsSubalgebraMap_apply, coe_finiteEtaleUnit_apply, coe_finiteEtaleUnit_apply,
    finiteEtalePatchingFunctor_map_fst, finiteEtalePatchingFunctor_map_snd]
  -- By definition `baseChange` sends the map `f` to `Algebra.TensorProduct.map (.id _ _) f`.
  exact Prod.ext (Algebra.TensorProduct.map_tmul (.id R₁ R₁) f.hom.hom 1 a)
    (Algebra.TensorProduct.map_tmul (.id R₂ R₂) f.hom.hom 1 a)

/-- For a finite étale algebra `A`, the first comparison map of its patching datum after the
extension to `R₁` of the unit `a ↦ (1 ⊗ a, 1 ⊗ a)` is the identity of `R₁ ⊗[R] A`. -/
theorem compareLeftAlgHom_map_finiteEtaleUnit (A : FiniteEtale.{u} R) (t : R₁ ⊗[R] A.obj) :
    compareLeftAlgHom ((finiteEtalePatchingFunctor R R₁ R₂ L).obj A).transition
      (Algebra.TensorProduct.map (.id R₁ R₁) (finiteEtaleUnit R₁ R₂ L A) t) = t :=
  compareLeftAlgHom_map_sectionsSubalgebraLift
    ((finiteEtalePatchingFunctor R R₁ R₂ L).obj A).transition
    (AlgHom.id R₁ (R₁ ⊗[R] A.obj)) (AlgHom.id R₂ (R₂ ⊗[R] A.obj))
    (transition_finiteEtalePatchingFunctor_obj_one_tmul A) t

/-- For a finite étale algebra `A`, the second comparison map of its patching datum after the
extension to `R₂` of the unit `a ↦ (1 ⊗ a, 1 ⊗ a)` is the identity of `R₂ ⊗[R] A`. -/
theorem compareRightAlgHom_map_finiteEtaleUnit (A : FiniteEtale.{u} R) (t : R₂ ⊗[R] A.obj) :
    compareRightAlgHom ((finiteEtalePatchingFunctor R R₁ R₂ L).obj A).transition
      (Algebra.TensorProduct.map (.id R₂ R₂) (finiteEtaleUnit R₁ R₂ L A) t) = t :=
  compareRightAlgHom_map_sectionsSubalgebraLift
    ((finiteEtalePatchingFunctor R R₁ R₂ L).obj A).transition
    (AlgHom.id R₁ (R₁ ⊗[R] A.obj)) (AlgHom.id R₂ (R₂ ⊗[R] A.obj))
    (transition_finiteEtalePatchingFunctor_obj_one_tmul A) t

namespace ExactSquare

variable (h : ExactSquare R R₁ R₂ L)
include h

/-- Over an exact square, a finite étale algebra is recovered as the algebra of sections of its
patching datum. -/
theorem bijective_finiteEtaleUnit (A : FiniteEtale.{u} R) :
    Function.Bijective (finiteEtaleUnit R₁ R₂ L A) := by
  have hb := h.bijective_canUnitAlgHom A.obj (h.injective_patchingDiagonal (M := A.obj))
  refine ⟨fun a b hab ↦ hb.1 (Subtype.ext ?_), fun x ↦ ?_⟩
  · have hab' := congrArg Subtype.val hab
    rw [coe_finiteEtaleUnit_apply, coe_finiteEtaleUnit_apply] at hab'
    rw [coe_canUnitAlgHom_apply, coe_canUnitAlgHom_apply]
    exact hab'
  · have hx : x.val ∈ sectionsSubalgebra R (canAlgEquiv R R₁ R₂ L A.obj) :=
      (mem_sectionsSubalgebra_iff _).mpr <|
        (transition_finiteEtalePatchingFunctor_obj A _).symm.trans <|
          (mem_sectionsSubalgebra_iff _).mp x.property
    obtain ⟨a, ha⟩ := hb.2 ⟨x.val, hx⟩
    exact ⟨a, Subtype.ext <| (coe_finiteEtaleUnit_apply A a).trans <|
      (coe_canUnitAlgHom_apply A.obj a).symm.trans (congrArg Subtype.val ha)⟩

/-- Over an exact square, a compatible pair of algebra maps `R₁ ⊗[R] A → R₁ ⊗[R] B` and
`R₂ ⊗[R] A → R₂ ⊗[R] B` between the extensions of two finite étale algebras comes from a unique
algebra map `A → B`: the functor to patching data is fully faithful. -/
noncomputable def finiteEtalePatchingFunctorFullyFaithful :
    (finiteEtalePatchingFunctor R R₁ R₂ L).FullyFaithful where
  preimage {A B} f := ObjectProperty.homMk <| CommAlgCat.ofHom (X := A.obj) (Y := B.obj) <|
    h.descendAlgHom (h.injective_patchingDiagonal (M := B.obj)) f.fst.hom.hom f.snd.hom.hom
      (canAlgEquiv_one_tmul_hom f)
  -- In both proofs the functor unfolds: by definition the components of the image of an algebra map
  -- `g` are `Algebra.TensorProduct.map (.id _ _) g` (`finiteEtalePatchingFunctor_map_fst`,
  -- `finiteEtalePatchingFunctor_map_snd`, `baseChange_map`).
  map_preimage {A B} f := by
    refine CategoricalPullback.hom_ext (ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext ?_)
      (ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext ?_)
    · exact h.map_descendAlgHom_left (h.injective_patchingDiagonal (M := B.obj)) _ _
        (canAlgEquiv_one_tmul_hom f)
    · exact h.map_descendAlgHom_right (h.injective_patchingDiagonal (M := B.obj)) _ _
        (canAlgEquiv_one_tmul_hom f)
  preimage_map {A B} f := ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <|
    h.descendAlgHom_map (h.injective_patchingDiagonal (M := B.obj)) f.hom.hom
      (canAlgEquiv_one_tmul_hom ((finiteEtalePatchingFunctor R R₁ R₂ L).map f))

variable (hs : UniversalPatching R R₁ R₂ L) (hcover : CoversMaximal R R₁ R₂)

/-- The functor from finite étale patching data to finite étale `R`-algebras that sends a patching
datum to its algebra of sections. -/
-- Exposed so that its objects unfold to the algebras of sections.
@[expose, simps! obj_obj map_hom]
noncomputable def finiteEtaleSectionsFunctor :
    FiniteEtalePatchingData R₁ R₂ L ⥤ FiniteEtale.{u} R where
  obj X :=
    { obj := .of R (X.sections R)
      property := ⟨h.finite_sectionsSubalgebra hs X.transition,
        h.etale_sectionsSubalgebra hs hcover X.transition⟩ }
  map f := ObjectProperty.homMk (CommAlgCat.ofHom
    (sectionsSubalgebraMap R f.fst.hom.hom f.snd.hom.hom (transition_map f)))
  -- By definition the identity and the composition of `FiniteEtalePatchingData` are those of the
  -- algebra maps on the two pieces.
  map_id X := ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <|
    sectionsSubalgebraMap_id X.transition (transition_map (𝟙 X))
  map_comp f g := ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <|
    sectionsSubalgebraMap_comp f.fst.hom.hom f.snd.hom.hom (transition_map f) g.fst.hom.hom
      g.snd.hom.hom (transition_map g) (transition_map (f ≫ g))

/-- A finite étale algebra is naturally isomorphic to the sections of its patching datum. -/
noncomputable def finiteEtalePatchingUnitIso :
    𝟭 (FiniteEtale.{u} R) ≅
      finiteEtalePatchingFunctor R R₁ R₂ L ⋙ h.finiteEtaleSectionsFunctor hs hcover :=
  -- In the naturality square the functors unfold: by definition the map on sections is
  -- `sectionsSubalgebraMap` of the two pieces of `(finiteEtalePatchingFunctor R R₁ R₂ L).map f`.
  -- No `rw` can see the pieces before the functors unfold.
  NatIso.ofComponents
    (fun A ↦ FiniteEtale.isoMk (S := A)
      (T := (h.finiteEtaleSectionsFunctor hs hcover).obj
        ((finiteEtalePatchingFunctor R R₁ R₂ L).obj A))
      (AlgEquiv.ofBijective (finiteEtaleUnit R₁ R₂ L A) (h.bijective_finiteEtaleUnit A)))
    fun f ↦ ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <| AlgHom.ext fun a ↦
      (sectionsSubalgebraMap_finiteEtaleUnit f a).symm

/-- The unit isomorphism is `a ↦ (1 ⊗ a, 1 ⊗ a)`. -/
@[simp]
theorem finiteEtalePatchingUnitIso_hom_app_hom_hom (A : FiniteEtale.{u} R) :
    ((h.finiteEtalePatchingUnitIso hs hcover).hom.app A).hom.hom = finiteEtaleUnit R₁ R₂ L A :=
  (rfl)

/-- The two comparison isomorphisms are compatible with the identifications over the overlap of the
patching datum of the sections and of the given patching datum. -/
private theorem transition_map_compareLeftAlgEquiv (X : FiniteEtalePatchingData R₁ R₂ L)
    (t : L ⊗[R₁] (R₁ ⊗[R] X.sections R)) :
    X.transition (Algebra.TensorProduct.map (.id L L)
        (h.compareLeftAlgEquiv hs X.transition).toAlgHom t) =
      Algebra.TensorProduct.map (.id L L) (h.compareRightAlgEquiv hs X.transition).toAlgHom
        (((finiteEtalePatchingFunctor R R₁ R₂ L).obj
          ((h.finiteEtaleSectionsFunctor hs hcover).obj X)).transition t) := by
  rw [toAlgHom_compareLeftAlgEquiv, toAlgHom_compareRightAlgEquiv]
  exact (transition_map_compareLeftAlgHom X.transition t).trans <| congrArg _
    (transition_finiteEtalePatchingFunctor_obj
      ((h.finiteEtaleSectionsFunctor hs hcover).obj X) t).symm

/-- The first comparison isomorphism is natural in the patching datum. -/
private theorem compareLeftAlgEquiv_map {X Y : FiniteEtalePatchingData R₁ R₂ L} (f : X ⟶ Y)
    (t : R₁ ⊗[R] X.sections R) :
    h.compareLeftAlgEquiv hs Y.transition (Algebra.TensorProduct.map (.id R₁ R₁)
        (sectionsSubalgebraMap R f.fst.hom.hom f.snd.hom.hom (transition_map f)) t) =
      f.fst.hom.hom (h.compareLeftAlgEquiv hs X.transition t) := by
  rw [compareLeftAlgEquiv_apply, compareLeftAlgEquiv_apply, compareLeftAlgHom_map]

/-- The second comparison isomorphism is natural in the patching datum. -/
private theorem compareRightAlgEquiv_map {X Y : FiniteEtalePatchingData R₁ R₂ L} (f : X ⟶ Y)
    (t : R₂ ⊗[R] X.sections R) :
    h.compareRightAlgEquiv hs Y.transition (Algebra.TensorProduct.map (.id R₂ R₂)
        (sectionsSubalgebraMap R f.fst.hom.hom f.snd.hom.hom (transition_map f)) t) =
      f.snd.hom.hom (h.compareRightAlgEquiv hs X.transition t) := by
  rw [compareRightAlgEquiv_apply, compareRightAlgEquiv_apply, compareRightAlgHom_map]

/-- The patching datum of the algebra of sections is naturally isomorphic to the given patching
datum. -/
noncomputable def finiteEtalePatchingCounitIso :
    h.finiteEtaleSectionsFunctor hs hcover ⋙ finiteEtalePatchingFunctor R R₁ R₂ L ≅
      𝟭 (FiniteEtalePatchingData R₁ R₂ L) :=
  -- In the overlap square and in the naturality square the functors and the isomorphisms unfold: by
  -- definition the maps are the comparison isomorphisms, the maps on sections and their images
  -- `Algebra.TensorProduct.map (.id _ _) g` under `baseChange`. Their sources and targets agree
  -- only after this step, so `rw` does not apply. The three private lemmas above state the squares
  -- in the unfolded form.
  NatIso.ofComponents
    (fun X ↦ CategoricalPullback.mkIso
      (FiniteEtale.isoMk
        (S := (baseChange.{u} R R₁).obj ((h.finiteEtaleSectionsFunctor hs hcover).obj X))
        (T := X.fst) (h.compareLeftAlgEquiv hs X.transition))
      (FiniteEtale.isoMk
        (S := (baseChange.{u} R R₂).obj ((h.finiteEtaleSectionsFunctor hs hcover).obj X))
        (T := X.snd) (h.compareRightAlgEquiv hs X.transition))
      (ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <| AlgHom.ext fun t ↦
        h.transition_map_compareLeftAlgEquiv hs hcover X t))
    fun f ↦ CategoricalPullback.hom_ext
      (ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <| AlgHom.ext fun t ↦
        h.compareLeftAlgEquiv_map hs f t)
      (ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <| AlgHom.ext fun t ↦
        h.compareRightAlgEquiv_map hs f t)

/-- The first component of the counit isomorphism is the first comparison map. -/
@[simp]
theorem finiteEtalePatchingCounitIso_hom_app_fst_hom_hom (X : FiniteEtalePatchingData R₁ R₂ L) :
    ((h.finiteEtalePatchingCounitIso hs hcover).hom.app X).fst.hom.hom =
      compareLeftAlgHom X.transition :=
  h.toAlgHom_compareLeftAlgEquiv hs X.transition

/-- The second component of the counit isomorphism is the second comparison map. -/
@[simp]
theorem finiteEtalePatchingCounitIso_hom_app_snd_hom_hom (X : FiniteEtalePatchingData R₁ R₂ L) :
    ((h.finiteEtalePatchingCounitIso hs hcover).hom.app X).snd.hom.hom =
      compareRightAlgHom X.transition :=
  h.toAlgHom_compareRightAlgEquiv hs X.transition

/-- The triangle identity of the unit and counit isomorphisms at a finite étale algebra. -/
theorem map_finiteEtalePatchingUnitIso_comp_counitIso (A : FiniteEtale.{u} R) :
    (finiteEtalePatchingFunctor R R₁ R₂ L).map
        ((h.finiteEtalePatchingUnitIso hs hcover).hom.app A) ≫
      (h.finiteEtalePatchingCounitIso hs hcover).hom.app
        ((finiteEtalePatchingFunctor R R₁ R₂ L).obj A) = 𝟙 _ := by
  refine CategoricalPullback.hom_ext
    (ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <| AlgHom.ext fun t ↦ ?_)
    (ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <| AlgHom.ext fun t ↦ ?_)
  -- After the composite is split, its factors are the base change of the unit and the comparison
  -- isomorphism by definition. Their sources and targets agree only after the functors unfold, so
  -- `finiteEtalePatchingUnitIso_hom_app_hom_hom` and
  -- `finiteEtalePatchingCounitIso_hom_app_fst_hom_hom`, `_snd_hom_hom` are not applied by `rw`.
  · rw [CategoricalPullback.comp_fst, ObjectProperty.FullSubcategory.comp_hom, CommAlgCat.hom_comp]
    exact (h.compareLeftAlgEquiv_apply hs ((finiteEtalePatchingFunctor R R₁ R₂ L).obj A).transition
      (Algebra.TensorProduct.map (.id R₁ R₁) (finiteEtaleUnit R₁ R₂ L A) t)).trans
        (compareLeftAlgHom_map_finiteEtaleUnit A t)
  · rw [CategoricalPullback.comp_snd, ObjectProperty.FullSubcategory.comp_hom, CommAlgCat.hom_comp]
    exact (h.compareRightAlgEquiv_apply hs ((finiteEtalePatchingFunctor R R₁ R₂ L).obj A).transition
      (Algebra.TensorProduct.map (.id R₂ R₂) (finiteEtaleUnit R₁ R₂ L A) t)).trans
        (compareRightAlgHom_map_finiteEtaleUnit A t)

/-- **Kedlaya–Liu, Corollary 1.3.10**: over an exact square with surjective first comparison maps
and maximal-ideal covering, base change is an equivalence from finite étale `R`-algebras to finite
étale patching data, with quasi-inverse the algebra of sections. -/
-- Exposed: the statements about the unit and counit type-check only if the functors unfold.
@[expose]
noncomputable def finiteEtalePatchingEquiv :
    FiniteEtale.{u} R ≌ FiniteEtalePatchingData R₁ R₂ L where
  functor := finiteEtalePatchingFunctor R R₁ R₂ L
  inverse := h.finiteEtaleSectionsFunctor hs hcover
  unitIso := h.finiteEtalePatchingUnitIso hs hcover
  counitIso := h.finiteEtalePatchingCounitIso hs hcover
  functor_unitIso_comp := h.map_finiteEtalePatchingUnitIso_comp_counitIso hs hcover

/-- The equivalence sends a finite étale algebra to its patching datum. -/
@[simp]
theorem finiteEtalePatchingEquiv_functor :
    (h.finiteEtalePatchingEquiv hs hcover).functor = finiteEtalePatchingFunctor R R₁ R₂ L :=
  (rfl)

/-- The quasi-inverse sends a patching datum to its algebra of sections. -/
@[simp]
theorem finiteEtalePatchingEquiv_inverse :
    (h.finiteEtalePatchingEquiv hs hcover).inverse = h.finiteEtaleSectionsFunctor hs hcover :=
  (rfl)

/-- The unit of the equivalence is `a ↦ (1 ⊗ a, 1 ⊗ a)`. -/
@[simp]
theorem finiteEtalePatchingEquiv_unitIso :
    (h.finiteEtalePatchingEquiv hs hcover).unitIso = h.finiteEtalePatchingUnitIso hs hcover :=
  (rfl)

/-- The components of the counit of the equivalence are the comparison maps. -/
@[simp]
theorem finiteEtalePatchingEquiv_counitIso :
    (h.finiteEtalePatchingEquiv hs hcover).counitIso =
      h.finiteEtalePatchingCounitIso hs hcover :=
  (rfl)

end ExactSquare

end Category

end TauCeti
