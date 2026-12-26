/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.FiniteProjective.Basic

/-!
# Patching of commutative algebras over an exact square

Let `R → R₁, R₂ → L` be a commutative square of commutative rings. Two commutative algebras `A₁`
over `R₁` and `A₂` over `R₂` with an isomorphism `α` of their extensions to `L` have an `R`-algebra
of sections. This file relates it to the module of sections of `TauCeti.PatchingData`, and shows
when an `R`-algebra, or a map of `R`-algebras, is recovered from its two extensions.

## Main definitions

* `TauCeti.PatchingData.canAlgEquiv`: the canonical identification over `L` of the extensions of
  `R₁ ⊗[R] A` and `R₂ ⊗[R] A`, for an `R`-algebra `A`.
* `TauCeti.PatchingData.sectionsSubalgebra`: the algebra of sections of two algebras `A₁` and `A₂`
  with an isomorphism `α` over `L`: the pairs `(x₁, x₂)` with `α (1 ⊗ x₁) = 1 ⊗ x₂`.
* `TauCeti.PatchingData.compareLeftAlgHom`, `TauCeti.PatchingData.compareRightAlgHom`: the
  comparison maps from the extensions of the algebra of sections to `A₁` and to `A₂`.
* `TauCeti.PatchingData.canUnitAlgHom`: the map `a ↦ (1 ⊗ a, 1 ⊗ a)` from an `R`-algebra `A` to the
  algebra of sections of `R₁ ⊗[R] A` and `R₂ ⊗[R] A`.
* `TauCeti.ExactSquare.descendAlgHom`: over an exact square, the algebra map `A → B` given by two
  compatible algebra maps `R₁ ⊗[R] A → R₁ ⊗[R] B` and `R₂ ⊗[R] A → R₂ ⊗[R] B`, when the patching
  diagonal of `B` is injective.
* `TauCeti.ExactSquare.compareLeftAlgEquiv`, `TauCeti.ExactSquare.compareRightAlgEquiv`: for finite
  projective `A₁` and `A₂` over an exact square with `TauCeti.UniversalPatching`, the comparison
  maps as isomorphisms.

## Main results

* `TauCeti.ExactSquare.bijective_canUnitAlgHom`: over an exact square, an `R`-algebra with injective
  patching diagonal is recovered as the algebra of sections of its two extensions.
* `TauCeti.ExactSquare.finite_sectionsSubalgebra`: over an exact square with
  `TauCeti.UniversalPatching`, the algebra of sections of two finite projective algebras is finite.
* `TauCeti.ExactSquare.projective_sectionsSubalgebra`: if in addition each maximal ideal of `R`
  comes from a prime of `R₁` or of `R₂` (`TauCeti.ExactSquare.CoversMaximal`), it is projective.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Section 1.3.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u

variable {R R₁ R₂ L : Type u} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing L]
  [Algebra R R₁] [Algebra R R₂] [Algebra R₁ L] [Algebra R₂ L]

/-! ### The algebra of sections -/

namespace PatchingData

section CanAlgEquiv

variable [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]
  (A : Type u) [CommRing A] [Algebra R A]

variable (R R₁ R₂ L) in
/-- The canonical identification of the extensions of `R₁ ⊗[R] A` and `R₂ ⊗[R] A` to the overlap,
for an `R`-algebra `A`: both are `L ⊗[R] A`. -/
noncomputable def canAlgEquiv : L ⊗[R₁] (R₁ ⊗[R] A) ≃ₐ[L] L ⊗[R₂] (R₂ ⊗[R] A) :=
  (Algebra.TensorProduct.cancelBaseChange R R₁ L L A).trans
    (Algebra.TensorProduct.cancelBaseChange R R₂ L L A).symm

/-- The canonical identification sends `l ⊗ (a ⊗ x)` to `(a • l) ⊗ (1 ⊗ x)`. -/
@[simp]
theorem canAlgEquiv_tmul (l : L) (a : R₁) (x : A) :
    canAlgEquiv R R₁ R₂ L A (l ⊗ₜ (a ⊗ₜ[R] x)) = (a • l) ⊗ₜ ((1 : R₂) ⊗ₜ[R] x) := by
  simp [canAlgEquiv]

/-- The inverse of the canonical identification sends `l ⊗ (b ⊗ x)` to `(b • l) ⊗ (1 ⊗ x)`. -/
@[simp]
theorem canAlgEquiv_symm_tmul (l : L) (b : R₂) (x : A) :
    (canAlgEquiv R R₁ R₂ L A).symm (l ⊗ₜ (b ⊗ₜ[R] x)) = (b • l) ⊗ₜ ((1 : R₁) ⊗ₜ[R] x) := by
  simp [canAlgEquiv]

/-- The canonical identification is compatible with the two identifications with `L ⊗[R] A`. -/
@[simp]
theorem cancelBaseChange_canAlgEquiv (t : L ⊗[R₁] (R₁ ⊗[R] A)) :
    Algebra.TensorProduct.cancelBaseChange R R₂ L L A (canAlgEquiv R R₁ R₂ L A t) =
      Algebra.TensorProduct.cancelBaseChange R R₁ L L A t := by
  simp [canAlgEquiv]

/-- The canonical identification for an algebra is the transition of the canonical patching datum of
its underlying module. -/
theorem canAlgEquiv_apply (t : L ⊗[R₁] (R₁ ⊗[R] A)) :
    canAlgEquiv R R₁ R₂ L A t = (can R R₁ R₂ L A).transition t := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul l y =>
    induction y with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul a x => rw [canAlgEquiv_tmul, can_transition_tmul]

end CanAlgEquiv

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
  AlgHom.liftEquiv R R₁ _ A₁ ((AlgHom.fst R A₁ A₂).comp (sectionsSubalgebra R α).val)

/-- The first comparison map sends `a ⊗ (x₁, x₂)` to `a • x₁`. -/
@[simp]
theorem compareLeftAlgHom_tmul (a : R₁) (x : sectionsSubalgebra R α) :
    compareLeftAlgHom α (a ⊗ₜ x) = a • (x : A₁ × A₂).1 := by
  simp [compareLeftAlgHom, AlgHom.liftEquiv_tmul]

/-- The comparison map `R₂ ⊗[R] sections → A₂`, as a map of algebras. -/
def compareRightAlgHom : R₂ ⊗[R] sectionsSubalgebra R α →ₐ[R₂] A₂ :=
  AlgHom.liftEquiv R R₂ _ A₂ ((AlgHom.snd R A₁ A₂).comp (sectionsSubalgebra R α).val)

/-- The second comparison map sends `a ⊗ (x₁, x₂)` to `a • x₂`. -/
@[simp]
theorem compareRightAlgHom_tmul (a : R₂) (x : sectionsSubalgebra R α) :
    compareRightAlgHom α (a ⊗ₜ x) = a • (x : A₁ × A₂).2 := by
  simp [compareRightAlgHom, AlgHom.liftEquiv_tmul]

/-- The comparison maps are compatible with the identification `α` over the overlap: they are the
components of a morphism from the canonical datum of the algebra of sections. -/
theorem transition_map_compareLeftAlgHom (t : L ⊗[R₁] (R₁ ⊗[R] sectionsSubalgebra R α)) :
    α (Algebra.TensorProduct.map (.id L L) (compareLeftAlgHom α) t) =
      Algebra.TensorProduct.map (.id L L) (compareRightAlgHom α)
        (canAlgEquiv R R₁ R₂ L (sectionsSubalgebra R α) t) := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul l y =>
    induction y with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul a x =>
      have hx := transition_tmul_of_mem_sections (ofAlgEquiv R α)
        ((mem_sections_iff _ _).mpr ((mem_sectionsSubalgebra_iff α).mp x.property)) (a • l)
      rw [AlgEquiv.toLinearEquiv_apply] at hx
      rw [canAlgEquiv_tmul]
      simpa only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
        compareLeftAlgHom_tmul, compareRightAlgHom_tmul, one_smul, ← TensorProduct.smul_tmul]
        using hx

section Lift

variable {A : Type*} [Semiring A] [Algebra R A] (f₁ : R₁ ⊗[R] A →ₐ[R₁] A₁)
  (f₂ : R₂ ⊗[R] A →ₐ[R₂] A₂) (hf : ∀ a : A, α (1 ⊗ₜ f₁ (1 ⊗ₜ a)) = 1 ⊗ₜ f₂ (1 ⊗ₜ a))

/-- Two algebra maps `f₁ : R₁ ⊗[R] A → A₁` and `f₂ : R₂ ⊗[R] A → A₂` that agree over the overlap on
the elements `1 ⊗ a` give the algebra map `a ↦ (f₁ (1 ⊗ a), f₂ (1 ⊗ a))` from `A` to the algebra of
sections. -/
noncomputable def sectionsSubalgebraLift : A →ₐ[R] sectionsSubalgebra R α :=
  (((f₁.restrictScalars R).comp Algebra.TensorProduct.includeRight).prod
    ((f₂.restrictScalars R).comp Algebra.TensorProduct.includeRight)).codRestrict _ fun a ↦
      (mem_sectionsSubalgebra_iff α).mpr (hf a)

/-- The induced map to the algebra of sections sends `a` to `(f₁ (1 ⊗ a), f₂ (1 ⊗ a))`. -/
@[simp]
theorem coe_sectionsSubalgebraLift_apply (a : A) :
    (sectionsSubalgebraLift α f₁ f₂ hf a : A₁ × A₂) = (f₁ (1 ⊗ₜ a), f₂ (1 ⊗ₜ a)) :=
  (rfl)

/-- The first comparison map after the extension to `R₁` of the map given by `f₁` and `f₂` is
`f₁`. -/
@[simp]
theorem compareLeftAlgHom_map_sectionsSubalgebraLift (t : R₁ ⊗[R] A) :
    compareLeftAlgHom α
      (Algebra.TensorProduct.map (.id R₁ R₁) (sectionsSubalgebraLift α f₁ f₂ hf) t) = f₁ t := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, compareLeftAlgHom_tmul,
      coe_sectionsSubalgebraLift_apply, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The second comparison map after the extension to `R₂` of the map given by `f₁` and `f₂` is
`f₂`. -/
@[simp]
theorem compareRightAlgHom_map_sectionsSubalgebraLift (t : R₂ ⊗[R] A) :
    compareRightAlgHom α
      (Algebra.TensorProduct.map (.id R₂ R₂) (sectionsSubalgebraLift α f₁ f₂ hf) t) = f₂ t := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, compareRightAlgHom_tmul,
      coe_sectionsSubalgebraLift_apply, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end Lift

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

/-! ### Recovering an algebra and its maps from the two extensions -/

section CanUnit

variable [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]
  (A : Type u) [CommRing A] [Algebra R A]

variable (R R₁ R₂ L) in
/-- The map `a ↦ (1 ⊗ a, 1 ⊗ a)` from an `R`-algebra `A` to the algebra of sections of
`R₁ ⊗[R] A` and `R₂ ⊗[R] A`, with their canonical identification over the overlap. -/
noncomputable def canUnitAlgHom : A →ₐ[R] sectionsSubalgebra R (canAlgEquiv R R₁ R₂ L A) :=
  sectionsSubalgebraLift _ (.id R₁ _) (.id R₂ _) fun a ↦ by simp

/-- The unit of an algebra sends `a` to the section `(1 ⊗ a, 1 ⊗ a)`. -/
@[simp]
theorem coe_canUnitAlgHom_apply (a : A) :
    (canUnitAlgHom R R₁ R₂ L A a : (R₁ ⊗[R] A) × (R₂ ⊗[R] A)) = (1 ⊗ₜ a, 1 ⊗ₜ a) :=
  (rfl)

/-- The first comparison map after the extension to `R₁` of the unit `a ↦ (1 ⊗ a, 1 ⊗ a)` is the
identity of `R₁ ⊗[R] A`. -/
@[simp]
theorem compareLeftAlgHom_map_canUnitAlgHom (t : R₁ ⊗[R] A) :
    compareLeftAlgHom (canAlgEquiv R R₁ R₂ L A)
      (Algebra.TensorProduct.map (.id R₁ R₁) (canUnitAlgHom R R₁ R₂ L A) t) = t :=
  compareLeftAlgHom_map_sectionsSubalgebraLift _ (AlgHom.id R₁ (R₁ ⊗[R] A))
    (AlgHom.id R₂ (R₂ ⊗[R] A)) _ t

/-- The second comparison map after the extension to `R₂` of the unit `a ↦ (1 ⊗ a, 1 ⊗ a)` is the
identity of `R₂ ⊗[R] A`. -/
@[simp]
theorem compareRightAlgHom_map_canUnitAlgHom (t : R₂ ⊗[R] A) :
    compareRightAlgHom (canAlgEquiv R R₁ R₂ L A)
      (Algebra.TensorProduct.map (.id R₂ R₂) (canUnitAlgHom R R₁ R₂ L A) t) = t :=
  compareRightAlgHom_map_sectionsSubalgebraLift _ (AlgHom.id R₁ (R₁ ⊗[R] A))
    (AlgHom.id R₂ (R₂ ⊗[R] A)) _ t

variable {A} {B : Type u} [CommRing B] [Algebra R B]

/-- The unit `a ↦ (1 ⊗ a, 1 ⊗ a)` is natural in the algebra. -/
theorem sectionsSubalgebraMap_canUnitAlgHom (g : A →ₐ[R] B)
    (hg : ∀ x, canAlgEquiv R R₁ R₂ L B (Algebra.TensorProduct.map (.id L L)
        (Algebra.TensorProduct.map (.id R₁ R₁) g) x) =
      Algebra.TensorProduct.map (.id L L) (Algebra.TensorProduct.map (.id R₂ R₂) g)
        (canAlgEquiv R R₁ R₂ L A x)) (a : A) :
    sectionsSubalgebraMap R (Algebra.TensorProduct.map (.id R₁ R₁) g)
        (Algebra.TensorProduct.map (.id R₂ R₂) g) hg (canUnitAlgHom R R₁ R₂ L A a) =
      canUnitAlgHom R R₁ R₂ L B (g a) :=
  Subtype.ext (by simp)

end CanUnit

end PatchingData

namespace ExactSquare

open PatchingData

variable [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L] (h : ExactSquare R R₁ R₂ L)
include h

section Descent

/-- Over an exact square, an algebra whose patching diagonal is injective is recovered as the
algebra of sections of its extensions to `R₁` and `R₂`. -/
theorem bijective_canUnitAlgHom (A : Type u) [CommRing A] [Algebra R A]
    (hA : Function.Injective (patchingDiagonal R R₁ R₂ A)) :
    Function.Bijective (canUnitAlgHom R R₁ R₂ L A) := by
  have hb := h.bijective_canUnit A hA
  refine ⟨fun a b hab ↦ hb.1 (Subtype.ext ?_), fun x ↦ ?_⟩
  · have hab' := congrArg Subtype.val hab
    rw [coe_canUnitAlgHom_apply, coe_canUnitAlgHom_apply] at hab'
    rw [coe_canUnit_apply, coe_canUnit_apply, hab']
  · have hx : x.val ∈ (can R R₁ R₂ L A).sections :=
      (mem_sections_iff _ _).mpr <| (canAlgEquiv_apply A _).symm.trans <|
        (mem_sectionsSubalgebra_iff _).mp x.property
    obtain ⟨a, ha⟩ := hb.2 ⟨x.val, hx⟩
    exact ⟨a, Subtype.ext <| (coe_canUnitAlgHom_apply A a).trans <|
      (coe_canUnit_apply A a).symm.trans (congrArg Subtype.val ha)⟩

variable {A : Type*} [Semiring A] [Algebra R A] {B : Type u} [CommRing B] [Algebra R B]
  (hB : Function.Injective (patchingDiagonal R R₁ R₂ B))
  (f₁ : R₁ ⊗[R] A →ₐ[R₁] R₁ ⊗[R] B) (f₂ : R₂ ⊗[R] A →ₐ[R₂] R₂ ⊗[R] B)
  (hf : ∀ a : A, canAlgEquiv R R₁ R₂ L B (1 ⊗ₜ f₁ (1 ⊗ₜ a)) = 1 ⊗ₜ f₂ (1 ⊗ₜ a))

/-- Over an exact square, two algebra maps `f₁ : R₁ ⊗[R] A → R₁ ⊗[R] B` and
`f₂ : R₂ ⊗[R] A → R₂ ⊗[R] B` that agree over the overlap on the elements `1 ⊗ a` come from an
algebra map `A → B`, if the patching diagonal of `B` is injective. -/
noncomputable def descendAlgHom : A →ₐ[R] B :=
  (AlgEquiv.ofBijective _ (h.bijective_canUnitAlgHom B hB)).symm.toAlgHom.comp
    (sectionsSubalgebraLift (canAlgEquiv R R₁ R₂ L B) f₁ f₂ hf)

/-- The unit of `B` sends the value of the descended map at `a` to `(f₁ (1 ⊗ a), f₂ (1 ⊗ a))`. -/
private theorem canUnitAlgHom_descendAlgHom (a : A) :
    canUnitAlgHom R R₁ R₂ L B (h.descendAlgHom hB f₁ f₂ hf a) =
      sectionsSubalgebraLift (canAlgEquiv R R₁ R₂ L B) f₁ f₂ hf a :=
  (AlgEquiv.ofBijective _ (h.bijective_canUnitAlgHom B hB)).apply_symm_apply _

/-- The extension of the descended map to `R₁` is `f₁`. -/
@[simp]
theorem map_descendAlgHom_left :
    Algebra.TensorProduct.map (.id R₁ R₁) (h.descendAlgHom hB f₁ f₂ hf) = f₁ := by
  refine Algebra.TensorProduct.ext (by ext) (AlgHom.ext fun a ↦ ?_)
  simpa using congrArg (fun x ↦ x.val.1) (h.canUnitAlgHom_descendAlgHom hB f₁ f₂ hf a)

/-- The extension of the descended map to `R₂` is `f₂`. -/
@[simp]
theorem map_descendAlgHom_right :
    Algebra.TensorProduct.map (.id R₂ R₂) (h.descendAlgHom hB f₁ f₂ hf) = f₂ := by
  refine Algebra.TensorProduct.ext (by ext) (AlgHom.ext fun a ↦ ?_)
  simpa using congrArg (fun x ↦ x.val.2) (h.canUnitAlgHom_descendAlgHom hB f₁ f₂ hf a)

/-- The two extensions of an algebra map `g : A → B` descend to `g`. -/
@[simp]
theorem descendAlgHom_map (g : A →ₐ[R] B)
    (hg : ∀ a : A, canAlgEquiv R R₁ R₂ L B
      (1 ⊗ₜ Algebra.TensorProduct.map (.id R₁ R₁) g (1 ⊗ₜ a)) =
        1 ⊗ₜ Algebra.TensorProduct.map (.id R₂ R₂) g (1 ⊗ₜ a)) :
    h.descendAlgHom hB (Algebra.TensorProduct.map (.id R₁ R₁) g)
      (Algebra.TensorProduct.map (.id R₂ R₂) g) hg = g :=
  AlgHom.ext fun a ↦ (h.bijective_canUnitAlgHom B hB).1 <|
    (h.canUnitAlgHom_descendAlgHom hB _ _ hg a).trans (Subtype.ext (by simp))

end Descent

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

/-- The first comparison isomorphism, as a map of algebras, is the first comparison map. -/
@[simp]
theorem toAlgHom_compareLeftAlgEquiv :
    (h.compareLeftAlgEquiv hs α).toAlgHom = compareLeftAlgHom α :=
  (rfl)

/-- The first comparison isomorphism acts as the first comparison map. -/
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

/-- The second comparison isomorphism, as a map of algebras, is the second comparison map. -/
@[simp]
theorem toAlgHom_compareRightAlgEquiv :
    (h.compareRightAlgEquiv hs α).toAlgHom = compareRightAlgHom α :=
  (rfl)

/-- The second comparison isomorphism acts as the second comparison map. -/
@[simp]
theorem compareRightAlgEquiv_apply (x : R₂ ⊗[R] sectionsSubalgebra R α) :
    h.compareRightAlgEquiv hs α x = compareRightAlgHom α x :=
  (rfl)

end Projective

end Sections

end ExactSquare

end TauCeti
