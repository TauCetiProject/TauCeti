/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.RingTheory.Etale.BaseChange
public import TauCeti.RingTheory.Patching.FiniteProjective.Basic

import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Smooth.Fiber

/-!
# Patching of finite étale algebras over an exact square

Let `R → R₁, R₂ → L` be an exact square of commutative rings (`TauCeti.ExactSquare`). Assume that
the first comparison map of each finite projective patching datum is surjective
(`TauCeti.UniversalPatching`), and that each maximal ideal of `R` comes from a prime of `R₁` or of
`R₂` (`TauCeti.ExactSquare.CoversMaximal`). Then a finite étale `R`-algebra is the same as a finite
étale `R₁`-algebra and a finite étale `R₂`-algebra with an isomorphism of their extensions to `L`.

## Main definitions

* `TauCeti.PatchingData.sectionsSubalgebra`: the algebra of sections of two algebras `A₁` and `A₂`
  with an isomorphism `α` over `L`: the pairs `(x₁, x₂)` with `α (1 ⊗ x₁) = 1 ⊗ x₂`.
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

/-! ### The algebra of sections -/

namespace PatchingData

section OfAlgEquiv

variable {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂] [Algebra R₁ A₁] [Algebra R₂ A₂]
  [Algebra R A₁] [Algebra R A₂] [IsScalarTower R R₁ A₁] [IsScalarTower R R₂ A₂]
  (α : L ⊗[R₁] A₁ ≃ₐ[L] L ⊗[R₂] A₂)

variable (R) in
/-- The patching datum of modules underlying two algebras `A₁` and `A₂` over the corners and an
algebra isomorphism of their extensions to the overlap. -/
-- An abbreviation, so that the instances of `A₁` and `A₂` are found on the two pieces.
abbrev ofAlgEquiv : PatchingData R R₁ R₂ L where
  left := A₁
  right := A₂
  transition := α.toLinearEquiv

variable [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]

variable (R) in
/-- The algebra of sections of two algebras identified over the overlap: the pairs `(x₁, x₂)` in
`A₁ × A₂` with `α (1 ⊗ x₁) = 1 ⊗ x₂`. Its underlying module is `TauCeti.PatchingData.sections`. -/
def sectionsSubalgebra : Subalgebra R (A₁ × A₂) :=
  (ofAlgEquiv R α).sections.toSubalgebra
    ((mem_sections_iff _ _).mpr (map_one α)) fun x y hx hy ↦ by
      rw [mem_sections_iff, AlgEquiv.toLinearEquiv_apply] at hx hy ⊢
      simpa [hx, hy] using map_mul α (1 ⊗ₜ x.1) (1 ⊗ₜ y.1)

/-- A pair lies in the algebra of sections when its two images over the overlap agree. -/
@[simp]
theorem mem_sectionsSubalgebra_iff {x : A₁ × A₂} :
    x ∈ sectionsSubalgebra R α ↔ α (1 ⊗ₜ x.1) = 1 ⊗ₜ x.2 :=
  mem_sections_iff _ _

/-- The module underlying the algebra of sections is the module of sections. -/
@[simp]
theorem toSubmodule_sectionsSubalgebra :
    Subalgebra.toSubmodule (sectionsSubalgebra R α) = (ofAlgEquiv R α).sections :=
  Submodule.toSubalgebra_toSubmodule _ _ _

/-- The comparison map `R₁ ⊗[R] sections → A₁`, as a map of algebras. -/
def compareLeftAlgHom : R₁ ⊗[R] sectionsSubalgebra R α →ₐ[R₁] A₁ :=
  Algebra.TensorProduct.lift (Algebra.ofId R₁ A₁)
    ((AlgHom.fst R A₁ A₂).comp (sectionsSubalgebra R α).val) fun _ _ ↦ .all _ _

/-- The first comparison map sends `a ⊗ (x₁, x₂)` to `a • x₁`. -/
@[simp]
theorem compareLeftAlgHom_tmul (a : R₁) (x : sectionsSubalgebra R α) :
    compareLeftAlgHom α (a ⊗ₜ x) = a • (x : A₁ × A₂).1 := by
  simp [compareLeftAlgHom, Algebra.ofId_apply, Algebra.smul_def]

/-- The comparison map `R₂ ⊗[R] sections → A₂`, as a map of algebras. -/
def compareRightAlgHom : R₂ ⊗[R] sectionsSubalgebra R α →ₐ[R₂] A₂ :=
  Algebra.TensorProduct.lift (Algebra.ofId R₂ A₂)
    ((AlgHom.snd R A₁ A₂).comp (sectionsSubalgebra R α).val) fun _ _ ↦ .all _ _

/-- The second comparison map sends `a ⊗ (x₁, x₂)` to `a • x₂`. -/
@[simp]
theorem compareRightAlgHom_tmul (a : R₂) (x : sectionsSubalgebra R α) :
    compareRightAlgHom α (a ⊗ₜ x) = a • (x : A₁ × A₂).2 := by
  simp [compareRightAlgHom, Algebra.ofId_apply, Algebra.smul_def]

/-- The comparison maps are compatible with the identification `α` over the overlap: they are the
components of a morphism from the canonical datum of the algebra of sections. -/
theorem map_compareLeftAlgHom (t : L ⊗[R₁] (R₁ ⊗[R] sectionsSubalgebra R α)) :
    α (Algebra.TensorProduct.map (.id L L) (compareLeftAlgHom α) t) =
      Algebra.TensorProduct.map (.id L L) (compareRightAlgHom α)
        ((can R R₁ R₂ L (sectionsSubalgebra R α)).transition t) := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul l y =>
    induction y with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul a x =>
      have hx := transition_tmul_of_mem_sections (ofAlgEquiv R α)
        ((mem_sections_iff _ _).mpr ((mem_sectionsSubalgebra_iff α).mp x.property)) (a • l)
      rw [AlgEquiv.toLinearEquiv_apply] at hx
      rw [can_transition_tmul]
      simpa only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
        compareLeftAlgHom_tmul, compareRightAlgHom_tmul, one_smul, ← TensorProduct.smul_tmul]
        using hx

/-- The identity from the algebra of sections to the module of sections. -/
private def sectionsLinearEquiv : sectionsSubalgebra R α ≃ₗ[R] (ofAlgEquiv R α).sections :=
  LinearEquiv.ofEq _ _ (toSubmodule_sectionsSubalgebra α)

/-- The first comparison map is that of the underlying patching datum of modules. -/
private theorem coe_compareLeftAlgHom : ⇑(compareLeftAlgHom (R := R) α) =
    (ofAlgEquiv R α).compareLeft ∘ (sectionsLinearEquiv α).baseChange R R₁ := by
  funext t
  induction t with
  | tmul a x =>
    exact (compareLeftAlgHom_tmul α a x).trans
      (compareLeft_tmul (ofAlgEquiv R α) a (sectionsLinearEquiv α x)).symm
  | add x y hx hy =>
    simp only [Function.comp_apply, map_add] at hx hy ⊢
    rw [hx, hy]

/-- The second comparison map is that of the underlying patching datum of modules. -/
private theorem coe_compareRightAlgHom : ⇑(compareRightAlgHom (R := R) α) =
    (ofAlgEquiv R α).compareRight ∘ (sectionsLinearEquiv α).baseChange R R₂ := by
  funext t
  induction t with
  | tmul a x =>
    exact (compareRightAlgHom_tmul α a x).trans
      (compareRight_tmul (ofAlgEquiv R α) a (sectionsLinearEquiv α x)).symm
  | add x y hx hy =>
    simp only [Function.comp_apply, map_add] at hx hy ⊢
    rw [hx, hy]

variable {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂] [Algebra R₁ B₁] [Algebra R₂ B₂]
  [Algebra R B₁] [Algebra R B₂] [IsScalarTower R R₁ B₁] [IsScalarTower R R₂ B₂]
  {α} {β : L ⊗[R₁] B₁ ≃ₐ[L] L ⊗[R₂] B₂}

variable (R) in
/-- Two algebra maps that are compatible with the identifications over the overlap induce a map of
the algebras of sections. -/
def sectionsSubalgebraMap (f₁ : A₁ →ₐ[R₁] B₁) (f₂ : A₂ →ₐ[R₂] B₂)
    (hf : ∀ x, β (Algebra.TensorProduct.map (.id L L) f₁ x) =
      Algebra.TensorProduct.map (.id L L) f₂ (α x)) :
    sectionsSubalgebra R α →ₐ[R] sectionsSubalgebra R β :=
  (((f₁.restrictScalars R).prodMap (f₂.restrictScalars R)).comp
    (sectionsSubalgebra R α).val).codRestrict _ fun x ↦ by
      have hx := (mem_sectionsSubalgebra_iff α).mp x.property
      have hy : β (1 ⊗ₜ f₁ (x : A₁ × A₂).1) = 1 ⊗ₜ f₂ (x : A₁ × A₂).2 := by
        simpa [hx] using hf (1 ⊗ₜ (x : A₁ × A₂).1)
      exact (mem_sectionsSubalgebra_iff β).mpr hy

/-- The induced map of algebras of sections acts on each coordinate. -/
@[simp]
theorem coe_sectionsSubalgebraMap_apply (f₁ : A₁ →ₐ[R₁] B₁) (f₂ : A₂ →ₐ[R₂] B₂)
    (hf : ∀ x, β (Algebra.TensorProduct.map (.id L L) f₁ x) =
      Algebra.TensorProduct.map (.id L L) f₂ (α x)) (x : sectionsSubalgebra R α) :
    (sectionsSubalgebraMap R f₁ f₂ hf x : B₁ × B₂) = (f₁ (x : A₁ × A₂).1, f₂ (x : A₁ × A₂).2) :=
  (rfl)

variable (α) in
/-- The identity maps induce the identity of the algebra of sections. -/
@[simp]
theorem sectionsSubalgebraMap_id
    (hf : ∀ x, α (Algebra.TensorProduct.map (.id L L) (.id R₁ A₁) x) =
      Algebra.TensorProduct.map (.id L L) (.id R₂ A₂) (α x)) :
    sectionsSubalgebraMap R (.id R₁ A₁) (.id R₂ A₂) hf = .id R _ :=
  AlgHom.ext fun _ ↦ Subtype.ext <| Prod.ext rfl rfl

/-- The maps of algebras of sections respect composition. -/
theorem sectionsSubalgebraMap_comp {C₁ C₂ : Type u} [CommRing C₁] [CommRing C₂] [Algebra R₁ C₁]
    [Algebra R₂ C₂] [Algebra R C₁] [Algebra R C₂] [IsScalarTower R R₁ C₁] [IsScalarTower R R₂ C₂]
    {γ : L ⊗[R₁] C₁ ≃ₐ[L] L ⊗[R₂] C₂} (f₁ : A₁ →ₐ[R₁] B₁) (f₂ : A₂ →ₐ[R₂] B₂)
    (hf : ∀ x, β (Algebra.TensorProduct.map (.id L L) f₁ x) =
      Algebra.TensorProduct.map (.id L L) f₂ (α x)) (g₁ : B₁ →ₐ[R₁] C₁) (g₂ : B₂ →ₐ[R₂] C₂)
    (hg : ∀ x, γ (Algebra.TensorProduct.map (.id L L) g₁ x) =
      Algebra.TensorProduct.map (.id L L) g₂ (β x))
    (hgf : ∀ x, γ (Algebra.TensorProduct.map (.id L L) (g₁.comp f₁) x) =
      Algebra.TensorProduct.map (.id L L) (g₂.comp f₂) (α x)) :
    sectionsSubalgebraMap R (g₁.comp f₁) (g₂.comp f₂) hgf =
      (sectionsSubalgebraMap R g₁ g₂ hg).comp (sectionsSubalgebraMap R f₁ f₂ hf) :=
  AlgHom.ext fun _ ↦ Subtype.ext <| Prod.ext rfl rfl

/-- The first comparison map is natural in the pair of algebras. -/
theorem compareLeftAlgHom_map (f₁ : A₁ →ₐ[R₁] B₁) (f₂ : A₂ →ₐ[R₂] B₂)
    (hf : ∀ x, β (Algebra.TensorProduct.map (.id L L) f₁ x) =
      Algebra.TensorProduct.map (.id L L) f₂ (α x)) (t : R₁ ⊗[R] sectionsSubalgebra R α) :
    compareLeftAlgHom β
        (Algebra.TensorProduct.map (.id R₁ R₁) (sectionsSubalgebraMap R f₁ f₂ hf) t) =
      f₁ (compareLeftAlgHom α t) := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x => simp

/-- The second comparison map is natural in the pair of algebras. -/
theorem compareRightAlgHom_map (f₁ : A₁ →ₐ[R₁] B₁) (f₂ : A₂ →ₐ[R₂] B₂)
    (hf : ∀ x, β (Algebra.TensorProduct.map (.id L L) f₁ x) =
      Algebra.TensorProduct.map (.id L L) f₂ (α x)) (t : R₂ ⊗[R] sectionsSubalgebra R α) :
    compareRightAlgHom β
        (Algebra.TensorProduct.map (.id R₂ R₂) (sectionsSubalgebraMap R f₁ f₂ hf) t) =
      f₂ (compareRightAlgHom α t) := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x => simp

end OfAlgEquiv

end PatchingData

namespace ExactSquare

open PatchingData

variable [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L] (h : ExactSquare R R₁ R₂ L)
include h

section Sections

variable (hs : UniversalPatching R R₁ R₂ L) {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂]
  [Algebra R₁ A₁] [Algebra R₂ A₂] [Algebra R A₁] [Algebra R A₂]
  [IsScalarTower R R₁ A₁] [IsScalarTower R R₂ A₂]
  [Module.Finite R₁ A₁] [Module.Finite R₂ A₂]
  (α : L ⊗[R₁] A₁ ≃ₐ[L] L ⊗[R₂] A₂)
include hs

section Projective

variable [Module.Projective R₁ A₁] [Module.Projective R₂ A₂]

/-- Over an exact square with surjective first comparison maps, the algebra of sections of two
finite projective algebras identified over the overlap is finite. -/
theorem finite_sectionsSubalgebra : Module.Finite R (sectionsSubalgebra R α) :=
  have := h.finite_sections (D := ofAlgEquiv R α) hs
  .equiv (sectionsLinearEquiv α).symm

/-- Over an exact square with surjective first comparison maps and maximal-ideal covering, the
algebra of sections of two finite projective algebras identified over the overlap is projective. -/
theorem projective_sectionsSubalgebra (hcover : CoversMaximal R R₁ R₂) :
    Module.Projective R (sectionsSubalgebra R α) :=
  have := h.projective_sections hs hcover (ofAlgEquiv R α)
  .of_equiv (sectionsLinearEquiv α).symm

/-- Over an exact square with surjective first comparison maps, the algebra of sections of two
finite projective algebras `A₁` and `A₂` identified over the overlap extends to `A₁`. -/
noncomputable def compareLeftAlgEquiv : R₁ ⊗[R] sectionsSubalgebra R α ≃ₐ[R₁] A₁ :=
  .ofBijective (compareLeftAlgHom α) <| by
    rw [coe_compareLeftAlgHom]
    exact (h.bijective_compareLeft hs).comp (LinearEquiv.bijective _)

/-- The first comparison isomorphism is the first comparison map. -/
@[simp]
theorem compareLeftAlgEquiv_apply (x : R₁ ⊗[R] sectionsSubalgebra R α) :
    h.compareLeftAlgEquiv hs α x = compareLeftAlgHom α x :=
  (rfl)

/-- Over an exact square with surjective first comparison maps, the algebra of sections of two
finite projective algebras `A₁` and `A₂` identified over the overlap extends to `A₂`. -/
noncomputable def compareRightAlgEquiv : R₂ ⊗[R] sectionsSubalgebra R α ≃ₐ[R₂] A₂ :=
  .ofBijective (compareRightAlgHom α) <| by
    rw [coe_compareRightAlgHom]
    exact (h.bijective_compareRight hs).comp (LinearEquiv.bijective _)

/-- The second comparison isomorphism is the second comparison map. -/
@[simp]
theorem compareRightAlgEquiv_apply (x : R₂ ⊗[R] sectionsSubalgebra R α) :
    h.compareRightAlgEquiv hs α x = compareRightAlgHom α x :=
  (rfl)

end Projective

/-- **Kedlaya–Liu, Corollary 1.3.10**, on objects: over an exact square with surjective first
comparison maps and maximal-ideal covering, the algebra of sections of two finite étale algebras
identified over the overlap is étale. -/
theorem etale_sectionsSubalgebra (hcover : CoversMaximal R R₁ R₂)
    [Algebra.Etale R₁ A₁] [Algebra.Etale R₂ A₂] : Algebra.Etale R (sectionsSubalgebra R α) := by
  have := Module.FinitePresentation.of_finite_of_finitePresentation R₁ A₁
  have := Module.FinitePresentation.of_finite_of_finitePresentation R₂ A₂
  have := Module.Flat.projective_of_finitePresentation (R := R₁) (M := A₁)
  have := Module.Flat.projective_of_finitePresentation (R := R₂) (M := A₂)
  have := h.finite_sectionsSubalgebra hs α
  have := h.projective_sectionsSubalgebra hs α hcover
  have := Algebra.Etale.of_equiv (h.compareLeftAlgEquiv hs α).symm
  have := Algebra.Etale.of_equiv (h.compareRightAlgEquiv hs α).symm
  exact hcover.etale _

end Sections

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

/-- A finite étale algebra is a projective module. -/
instance _root_.CommAlgCat.FiniteEtale.projective {S : Type u} [CommRing S]
    (A : CommAlgCat.FiniteEtale.{u} S) : Module.Projective S A.obj :=
  have := Module.FinitePresentation.of_finite_of_finitePresentation S A.obj
  Module.Flat.projective_of_finitePresentation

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
      Algebra.TensorProduct.map (.id L L) f.snd.hom.hom (X.transition x) :=
  congr($(f.w).hom.hom x)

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

/-- The identification over the overlap in the patching datum of a finite étale algebra is that of
its canonical datum of modules. -/
theorem transition_finiteEtalePatchingFunctor_obj (A : FiniteEtale.{u} R)
    (x : L ⊗[R₁] (R₁ ⊗[R] A.obj)) :
    ((finiteEtalePatchingFunctor R R₁ R₂ L).obj A).transition x =
      (can R R₁ R₂ L A.obj).transition x := by
  -- `change`: the components of the functor into the pullback have no lemma for `transition`. The
  -- last `rfl` compares the algebra and the linear version of `cancelBaseChange`.
  change ((baseChangeCompIso R R₁ L).hom.app A ≫ (baseChangeCompIso R R₂ L).inv.app A).hom.hom x = _
  rw [baseChangeCompIso_hom_app, baseChangeCompIso_inv_app]
  rfl

/-- The transition of the canonical datum sends `1 ⊗ (1 ⊗ n)` to `1 ⊗ (1 ⊗ n)`. -/
private theorem can_transition_one_tmul (N : Type u) [AddCommGroup N] [Module R N] (n : N) :
    (can R R₁ R₂ L N).transition ((1 : L) ⊗ₜ[R₁] ((1 : R₁) ⊗ₜ[R] n)) =
      (1 : L) ⊗ₜ[R₂] ((1 : R₂) ⊗ₜ[R] n) := by
  rw [can_transition_tmul, one_smul]

/-- The identification over the overlap in the patching datum of a finite étale algebra `A` sends
`1 ⊗ (1 ⊗ a)` to `1 ⊗ (1 ⊗ a)`. -/
@[simp]
theorem transition_finiteEtalePatchingFunctor_obj_one_tmul (A : FiniteEtale.{u} R) (a : A.obj) :
    ((finiteEtalePatchingFunctor R R₁ R₂ L).obj A).transition
        ((1 : L) ⊗ₜ[R₁] ((1 : R₁) ⊗ₜ[R] a)) = (1 : L) ⊗ₜ[R₂] ((1 : R₂) ⊗ₜ[R] a) :=
  (transition_finiteEtalePatchingFunctor_obj A ((1 : L) ⊗ₜ[R₁] ((1 : R₁) ⊗ₜ[R] a))).trans
    (can_transition_one_tmul A.obj a)

/-- The image of a scalar `r : R` in `S ⊗[R] A` through `A` is its image through `S`. -/
private theorem includeRight_algebraMap (S A : Type u) [CommRing S] [Algebra R S] [CommRing A]
    [Algebra R A] (r : R) :
    (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A) (algebraMap R A r) =
      algebraMap S (S ⊗[R] A) (algebraMap R S r) := by
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R S]

variable (R₁ R₂ L) in
/-- The map `a ↦ (1 ⊗ a, 1 ⊗ a)` from a finite étale algebra to the product of the two pieces of its
patching datum. -/
private noncomputable def finiteEtaleDiagonal (A : FiniteEtale.{u} R) :
    A.obj →ₐ[R] ((finiteEtalePatchingFunctor R R₁ R₂ L).obj A).fst.obj ×
      ((finiteEtalePatchingFunctor R R₁ R₂ L).obj A).snd.obj where
  toRingHom := (Algebra.TensorProduct.includeRight : A.obj →ₐ[R] R₁ ⊗[R] A.obj).toRingHom.prod
    (Algebra.TensorProduct.includeRight : A.obj →ₐ[R] R₂ ⊗[R] A.obj).toRingHom
  commutes' r :=
    Prod.ext (includeRight_algebraMap R₁ A.obj r) (includeRight_algebraMap R₂ A.obj r)

variable (R₁ R₂ L) in
/-- The map `a ↦ (1 ⊗ a, 1 ⊗ a)` from a finite étale algebra to the algebra of sections of its
patching datum. -/
noncomputable def finiteEtaleUnit (A : FiniteEtale.{u} R) :
    A.obj →ₐ[R] ((finiteEtalePatchingFunctor R R₁ R₂ L).obj A).sections R :=
  (finiteEtaleDiagonal R₁ R₂ L A).codRestrict _ fun a ↦
    (mem_sectionsSubalgebra_iff _).mpr (transition_finiteEtalePatchingFunctor_obj_one_tmul A a)

/-- The unit sends `a` to the section `(1 ⊗ a, 1 ⊗ a)`. -/
@[simp]
theorem coe_finiteEtaleUnit_apply (A : FiniteEtale.{u} R) (a : A.obj) :
    (finiteEtaleUnit R₁ R₂ L A a).val =
      (((1 : R₁) ⊗ₜ[R] a, (1 : R₂) ⊗ₜ[R] a) : (R₁ ⊗[R] A.obj) × (R₂ ⊗[R] A.obj)) :=
  (rfl)

/-- The unit is natural in the finite étale algebra. -/
private theorem sectionsSubalgebraMap_finiteEtaleUnit {A B : FiniteEtale.{u} R} (f : A ⟶ B)
    (a : A.obj) :
    sectionsSubalgebraMap R ((finiteEtalePatchingFunctor R R₁ R₂ L).map f).fst.hom.hom
        ((finiteEtalePatchingFunctor R R₁ R₂ L).map f).snd.hom.hom
        (transition_map ((finiteEtalePatchingFunctor R R₁ R₂ L).map f))
        (finiteEtaleUnit R₁ R₂ L A a) = finiteEtaleUnit R₁ R₂ L B (f.hom.hom a) :=
  Subtype.ext <| Prod.ext rfl rfl

/-- The unit is a section of the first comparison map. -/
theorem compareLeftAlgHom_map_finiteEtaleUnit (A : FiniteEtale.{u} R) (t : R₁ ⊗[R] A.obj) :
    compareLeftAlgHom ((finiteEtalePatchingFunctor R R₁ R₂ L).obj A).transition
      (Algebra.TensorProduct.map (.id R₁ R₁) (finiteEtaleUnit R₁ R₂ L A) t) = t := by
  -- The pieces of the patching datum of `A` are `R₁ ⊗[R] A` and `R₂ ⊗[R] A` only after the functor
  -- unfolds, so the steps are given as terms.
  induction t with
  | tmul a x =>
    exact (compareLeftAlgHom_tmul _ a (finiteEtaleUnit R₁ R₂ L A x)).trans <|
      (TensorProduct.smul_tmul' a (1 : R₁) x).trans (congrArg (· ⊗ₜ[R] x) (mul_one a))
  | add x y hx hy =>
    exact (congrArg _ (map_add _ x y)).trans <|
      (map_add _ _ _).trans (congrArg₂ (· + ·) hx hy)

/-- The unit is a section of the second comparison map. -/
theorem compareRightAlgHom_map_finiteEtaleUnit (A : FiniteEtale.{u} R) (t : R₂ ⊗[R] A.obj) :
    compareRightAlgHom ((finiteEtalePatchingFunctor R R₁ R₂ L).obj A).transition
      (Algebra.TensorProduct.map (.id R₂ R₂) (finiteEtaleUnit R₁ R₂ L A) t) = t := by
  -- The pieces of the patching datum of `A` are `R₁ ⊗[R] A` and `R₂ ⊗[R] A` only after the functor
  -- unfolds, so the steps are given as terms.
  induction t with
  | tmul a x =>
    exact (compareRightAlgHom_tmul _ a (finiteEtaleUnit R₁ R₂ L A x)).trans <|
      (TensorProduct.smul_tmul' a (1 : R₂) x).trans (congrArg (· ⊗ₜ[R] x) (mul_one a))
  | add x y hx hy =>
    exact (congrArg _ (map_add _ x y)).trans <|
      (map_add _ _ _).trans (congrArg₂ (· + ·) hx hy)

namespace ExactSquare

variable (h : ExactSquare R R₁ R₂ L)
include h

/-- Over an exact square, a finite étale algebra is recovered as the algebra of sections of its
patching datum. -/
theorem bijective_finiteEtaleUnit (A : FiniteEtale.{u} R) :
    Function.Bijective (finiteEtaleUnit R₁ R₂ L A) := by
  have hb := h.bijective_canUnit A.obj (h.injective_patchingDiagonal (M := A.obj))
  refine ⟨fun a b hab ↦ hb.1 (Subtype.ext ?_), fun x ↦ ?_⟩
  · rw [coe_canUnit_apply, coe_canUnit_apply]
    exact congrArg Subtype.val hab
  · obtain ⟨a, ha⟩ := hb.2 ⟨x.val, (mem_sections_iff _ _).mpr <|
      (transition_finiteEtalePatchingFunctor_obj A _).symm.trans
        ((mem_sectionsSubalgebra_iff _).mp x.property)⟩
    exact ⟨a, Subtype.ext ((coe_canUnit_apply _ a).symm.trans (congrArg Subtype.val ha))⟩

/-- Over an exact square, a compatible pair of algebra maps `R₁ ⊗[R] A → R₁ ⊗[R] B` and
`R₂ ⊗[R] A → R₂ ⊗[R] B` between the extensions of two finite étale algebras comes from a unique
algebra map `A → B`: the functor to patching data is fully faithful. -/
noncomputable def finiteEtalePatchingFunctorFullyFaithful :
    (finiteEtalePatchingFunctor R R₁ R₂ L).FullyFaithful where
  preimage {A B} f := ObjectProperty.homMk <| CommAlgCat.ofHom (X := A.obj) (Y := B.obj) <|
    ((AlgEquiv.ofBijective _ (h.bijective_finiteEtaleUnit B)).symm.toAlgHom.comp
      (sectionsSubalgebraMap R f.fst.hom.hom f.snd.hom.hom (transition_map f))).comp
        (finiteEtaleUnit R₁ R₂ L A)
  map_preimage {A B} f := by
    have key (x : A.obj) :=
      (AlgEquiv.ofBijective _ (h.bijective_finiteEtaleUnit B)).apply_symm_apply
      (sectionsSubalgebraMap R f.fst.hom.hom f.snd.hom.hom (transition_map f)
        (finiteEtaleUnit R₁ R₂ L A x))
    exact CategoricalPullback.hom_ext
      (ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <| Algebra.TensorProduct.ext (by ext) <|
        AlgHom.ext fun x ↦ congr($(key x).val.1))
      (ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <| Algebra.TensorProduct.ext (by ext) <|
        AlgHom.ext fun x ↦ congr($(key x).val.2))
  preimage_map {A B} f := ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <| AlgHom.ext fun a ↦
    (congrArg (AlgEquiv.ofBijective _ (h.bijective_finiteEtaleUnit B)).symm
      (sectionsSubalgebraMap_finiteEtaleUnit f a)).trans
        ((AlgEquiv.ofBijective _ (h.bijective_finiteEtaleUnit B)).symm_apply_apply (f.hom.hom a))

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
        h.etale_sectionsSubalgebra hs X.transition hcover⟩ }
  map f := ObjectProperty.homMk (CommAlgCat.ofHom
    (sectionsSubalgebraMap R f.fst.hom.hom f.snd.hom.hom (transition_map f)))
  map_id X := ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <|
    sectionsSubalgebraMap_id X.transition (transition_map (𝟙 X))
  map_comp f g := ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <|
    sectionsSubalgebraMap_comp f.fst.hom.hom f.snd.hom.hom (transition_map f) g.fst.hom.hom
      g.snd.hom.hom (transition_map g) (transition_map (f ≫ g))

/-- A finite étale algebra is naturally isomorphic to the sections of its patching datum. -/
noncomputable def finiteEtalePatchingUnitIso :
    𝟭 (FiniteEtale.{u} R) ≅
      finiteEtalePatchingFunctor R R₁ R₂ L ⋙ h.finiteEtaleSectionsFunctor hs hcover :=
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

/-- The two comparison maps are compatible with the identifications over the overlap of the
patching datum of the sections and of the given patching datum. -/
private theorem transition_map_compareLeftAlgHom (X : FiniteEtalePatchingData R₁ R₂ L)
    (t : L ⊗[R₁] (R₁ ⊗[R] X.sections R)) :
    X.transition (Algebra.TensorProduct.map (.id L L) (compareLeftAlgHom X.transition) t) =
      Algebra.TensorProduct.map (.id L L) (compareRightAlgHom X.transition)
        (((finiteEtalePatchingFunctor R R₁ R₂ L).obj
          ((h.finiteEtaleSectionsFunctor hs hcover).obj X)).transition t) :=
  (map_compareLeftAlgHom X.transition t).trans <| congrArg _
    (transition_finiteEtalePatchingFunctor_obj
      ((h.finiteEtaleSectionsFunctor hs hcover).obj X) t).symm

/-- The patching datum of the algebra of sections is naturally isomorphic to the given patching
datum. -/
noncomputable def finiteEtalePatchingCounitIso :
    h.finiteEtaleSectionsFunctor hs hcover ⋙ finiteEtalePatchingFunctor R R₁ R₂ L ≅
      𝟭 (FiniteEtalePatchingData R₁ R₂ L) :=
  NatIso.ofComponents
    (fun X ↦ CategoricalPullback.mkIso
      (FiniteEtale.isoMk
        (S := (baseChange.{u} R R₁).obj ((h.finiteEtaleSectionsFunctor hs hcover).obj X))
        (T := X.fst) (h.compareLeftAlgEquiv hs X.transition))
      (FiniteEtale.isoMk
        (S := (baseChange.{u} R R₂).obj ((h.finiteEtaleSectionsFunctor hs hcover).obj X))
        (T := X.snd) (h.compareRightAlgEquiv hs X.transition))
      (ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <| AlgHom.ext fun t ↦
        h.transition_map_compareLeftAlgHom hs hcover X t))
    fun f ↦ CategoricalPullback.hom_ext
      (ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <| AlgHom.ext fun t ↦
        compareLeftAlgHom_map _ _ (transition_map f) t)
      (ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <| AlgHom.ext fun t ↦
        compareRightAlgHom_map _ _ (transition_map f) t)

/-- The first component of the counit isomorphism is the first comparison map. -/
@[simp]
theorem finiteEtalePatchingCounitIso_hom_app_fst_hom_hom (X : FiniteEtalePatchingData R₁ R₂ L) :
    ((h.finiteEtalePatchingCounitIso hs hcover).hom.app X).fst.hom.hom =
      compareLeftAlgHom X.transition :=
  (rfl)

/-- The second component of the counit isomorphism is the second comparison map. -/
@[simp]
theorem finiteEtalePatchingCounitIso_hom_app_snd_hom_hom (X : FiniteEtalePatchingData R₁ R₂ L) :
    ((h.finiteEtalePatchingCounitIso hs hcover).hom.app X).snd.hom.hom =
      compareRightAlgHom X.transition :=
  (rfl)

/-- The triangle identity of the unit and counit isomorphisms at a finite étale algebra. -/
theorem map_finiteEtalePatchingUnitIso_comp_counitIso (A : FiniteEtale.{u} R) :
    (finiteEtalePatchingFunctor R R₁ R₂ L).map
        ((h.finiteEtalePatchingUnitIso hs hcover).hom.app A) ≫
      (h.finiteEtalePatchingCounitIso hs hcover).hom.app
        ((finiteEtalePatchingFunctor R R₁ R₂ L).obj A) = 𝟙 _ :=
  CategoricalPullback.hom_ext
    (ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <| AlgHom.ext fun t ↦
      compareLeftAlgHom_map_finiteEtaleUnit A t)
    (ObjectProperty.hom_ext _ <| CommAlgCat.hom_ext <| AlgHom.ext fun t ↦
      compareRightAlgHom_map_finiteEtaleUnit A t)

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
