/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.Algebra.GradedFunLike
public import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Graded coefficient inclusion and images of the irrelevant ideal

A graded ring homomorphism `f : 𝒜 →+*ᵍ ℬ` maps the irrelevant ideal `𝒜₊` into `ℬ₊`.
For a graded ring homomorphism `f : 𝒜 →+*ᵍ ℬ` whose image contains every homogeneous element
of positive degree, in particular for a surjective one, the irrelevant ideal `ℬ₊` is contained
in the image `𝒜₊.map f` of the irrelevant ideal `𝒜₊`. This containment is the hypothesis under
which `f` induces `AlgebraicGeometry.Proj.map f : Proj ℬ ⟶ Proj 𝒜`. Nothing is required in
degree zero. Since an injective graded additive map reflects homogeneity
(`Graded.map_mem_iff_of_injective`), the inverse of a bijective graded ring homomorphism is again
graded and the two induce mutually inverse morphisms of `Proj`.

Rescaling the images of homogeneous elements of positive degree by units does not change the
image of the irrelevant ideal. In particular it preserves the condition that a coordinate map
sends the irrelevant ideal to the unit ideal, allowing the rescaled coordinates to define
a morphism to `Proj` as well.

Coefficient inclusion also satisfies this containment, although it need not be surjective.
`TauCeti.GradedAlgebra.baseChangeMap` uses the same ring inclusion as Mathlib's
`GradedAlgHom.includeRight`, with the target grading over the extended coefficient ring.
This is the form needed for homogeneous localizations and projective coefficient projections.

More generally, a graded ring homomorphism `f : 𝒜 →+*ᵍ ℬ` over a coefficient extension `R → S`
induces the graded comparison `TauCeti.GradedAlgebra.baseChangeLift f : S ⊗[R] A → B`. When `f`
exhibits `B` as the base change of `A` (`IsBaseChange S f`), the comparison is bijective and its
inverse `TauCeti.GradedAlgebra.baseChangeLiftInv` is graded as well, and `f` exhibits each graded
piece `ℬᵢ` as the base change `S ⊗[R] 𝒜ᵢ`.

## Main results

* `HomogeneousIdeal.mem_comap`: membership in the preimage of a homogeneous ideal.
* `HomogeneousIdeal.toIdeal_irrelevant_le_comap`: `𝒜₊` lies in the preimage of `ℬ₊`.
* `HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range`: `ℬ₊ ≤ 𝒜₊.map f` when the image of
  `f` contains every homogeneous element of positive degree.
* `HomogeneousIdeal.irrelevant_le_map_of_surjective`: `ℬ₊ ≤ 𝒜₊.map f` for a surjective `f`.
* `HomogeneousIdeal.map_irrelevant_eq_of_unit_rescaling`: rescaling the images of homogeneous
  elements of positive degree by units does not change the image of the irrelevant ideal.
* `HomogeneousIdeal.map_irrelevant_eq_top_of_isUnit`: a ring homomorphism sending some homogeneous
  element of positive degree to a unit sends the irrelevant ideal to the unit ideal.
* `HomogeneousIdeal.irrelevant_le_map_baseChangeMap`: the same containment for extension
  of the coefficient ring.
* `HomogeneousIdeal.irrelevant_le_map_of_isBaseChange`: the same containment for a graded ring
  homomorphism exhibiting its target as a base change.
* `TauCeti.GradedAlgebra.bijective_baseChangeLift`: the graded comparison `S ⊗[R] A → B` of a
  graded ring homomorphism exhibiting `B` as the base change of `A` is bijective.
* `TauCeti.GradedAlgebra.isBaseChange_component`: such a graded ring homomorphism exhibits each
  graded piece `ℬᵢ` as the base change of `𝒜ᵢ`.
-/

public section

namespace HomogeneousIdeal

/-- An element lies in the preimage of a homogeneous ideal under a graded ring homomorphism exactly
when its image lies in the ideal. -/
@[simp]
theorem mem_comap {ι A B σ τ : Type*} [Semiring A] [Semiring B] [SetLike σ A] [SetLike τ B]
    [AddSubmonoidClass σ A] [AddSubmonoidClass τ B] [DecidableEq ι] [AddMonoid ι] {𝒜 : ι → σ}
    {ℬ : ι → τ} [GradedRing 𝒜] [GradedRing ℬ] {f : 𝒜 →+*ᵍ ℬ} {I : HomogeneousIdeal ℬ} {x : A} :
    x ∈ I.comap f ↔ f x ∈ I := by
  rw [← SetLike.mem_coe, coe_comap, Set.mem_preimage, SetLike.mem_coe]

section GradedRingHom

variable {ι A B σ τ : Type*} [Semiring A] [Semiring B] [SetLike σ A] [SetLike τ B]
  [AddSubmonoidClass σ A] [AddSubmonoidClass τ B] [DecidableEq ι] [AddCommMonoid ι]
  [PartialOrder ι] [CanonicallyOrderedAdd ι] {𝒜 : ι → σ} {ℬ : ι → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- A ring homomorphism that preserves degrees maps the irrelevant ideal `𝒜₊` into `ℬ₊`. -/
theorem toIdeal_irrelevant_le_comap {F : Type*} [FunLike F A B] [RingHomClass F A B] (f : F)
    (hf : ∀ {i a}, a ∈ 𝒜 i → f a ∈ ℬ i) :
    (irrelevant 𝒜).toIdeal ≤ (irrelevant ℬ).toIdeal.comap f :=
  (toIdeal_irrelevant_le _).2 fun _ hi _ ha ↦ mem_irrelevant_of_mem ℬ hi (hf ha)

/-- If the image of a graded ring homomorphism `f : 𝒜 →+*ᵍ ℬ` contains every homogeneous element
of positive degree, then the irrelevant ideal `ℬ₊` is contained in the image `𝒜₊.map f` of the
irrelevant ideal `𝒜₊`. -/
theorem irrelevant_le_map_of_grade_subset_range (f : 𝒜 →+*ᵍ ℬ)
    (hf : ∀ i, 0 < i → (ℬ i : Set B) ⊆ Set.range f) :
    irrelevant ℬ ≤ (irrelevant 𝒜).map f := by
  refine (irrelevant_le _).mpr fun i hi b hb ↦ ?_
  obtain ⟨a, rfl⟩ := hf i hi hb
  -- `f a` is homogeneous of degree `i`, so it is the image of the degree-`i` component of `a`
  rw [← DirectSum.decompose_of_mem_same ℬ (hb : f a ∈ ℬ i), ← f.map_directSumDecompose]
  exact Ideal.mem_map_of_mem _ (mem_irrelevant_of_mem _ hi (SetLike.coe_mem _))

/-- For a surjective graded ring homomorphism `f : 𝒜 →+*ᵍ ℬ`, the irrelevant ideal `ℬ₊` is
contained in the image `𝒜₊.map f` of the irrelevant ideal `𝒜₊`. -/
theorem irrelevant_le_map_of_surjective (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) :
    irrelevant ℬ ≤ (irrelevant 𝒜).map f :=
  irrelevant_le_map_of_grade_subset_range f fun _ _ ↦ hf.range_eq ▸ Set.subset_univ _

end GradedRingHom

section Units

variable {ι A B σ : Type*} [Semiring A] [Semiring B] [SetLike σ A] [AddSubmonoidClass σ A]
  [DecidableEq ι] [AddCommMonoid ι] [PartialOrder ι] [CanonicallyOrderedAdd ι]
  (𝒜 : ι → σ) [GradedRing 𝒜]

/-- Rescaling the images of the homogeneous elements of positive degree by units does not change
the image of the irrelevant ideal: if every homogeneous `a` of positive degree has
`g a = u * f a` for some unit `u`, then `𝒜₊` generates the same ideal under `f` and `g`. In
particular one of them sends `𝒜₊` to the unit ideal exactly when the other does. -/
theorem map_irrelevant_eq_of_unit_rescaling (f g : A →+* B)
    (h : ∀ i, 0 < i → ∀ a ∈ 𝒜 i, ∃ u : Bˣ, g a = u * f a) :
    (irrelevant 𝒜).toIdeal.map g = (irrelevant 𝒜).toIdeal.map f := by
  have hle (f g : A →+* B) (h : ∀ i, 0 < i → ∀ a ∈ 𝒜 i, ∃ u : Bˣ, g a = u * f a) :
      (irrelevant 𝒜).toIdeal.map f ≤ (irrelevant 𝒜).toIdeal.map g := by
    rw [Ideal.map_le_iff_le_comap, toIdeal_irrelevant_le]
    intro i hi a ha
    obtain ⟨u, hu⟩ := h i hi a ha
    exact (Ideal.unit_mul_mem_iff_mem _ u.isUnit).mp
      (hu ▸ Ideal.mem_map_of_mem g (mem_irrelevant_of_mem 𝒜 hi ha))
  refine le_antisymm (hle g f fun i hi a ha ↦ ?_) (hle f g h)
  obtain ⟨u, hu⟩ := h i hi a ha
  exact ⟨u⁻¹, by rw [hu, Units.inv_mul_cancel_left]⟩

/-- A ring homomorphism that sends some homogeneous element of positive degree to a unit sends the
irrelevant ideal to the unit ideal, so it defines global projective coordinates. -/
theorem map_irrelevant_eq_top_of_isUnit {i : ι} (hi : 0 < i) {t : A} (ht : t ∈ 𝒜 i) {f : A →+* B}
    (hft : IsUnit (f t)) : (irrelevant 𝒜).toIdeal.map f = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (mem_irrelevant_of_mem 𝒜 hi ht)) hft

end Units

end HomogeneousIdeal

namespace TauCeti.GradedAlgebra

open scoped TensorProduct

variable {ι R A : Type*}
  [CommSemiring R] [Semiring A] [Algebra R A]
  (S : Type*) [CommSemiring S] [Algebra R S]
  (𝒜 : ι → Submodule R A)

/-- The coefficient inclusion as a graded ring map, using the grading over the extended
coefficient ring rather than its restriction of scalars. -/
-- The inclusion must compute in dependent types such as `Away ℬ (baseChangeMap S 𝒜 f)`.
@[expose]
def baseChangeMap : 𝒜 →+*ᵍ (fun n ↦ (𝒜 n).baseChange S) where
  __ := (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom
  map_mem hx := Submodule.tmul_mem_baseChange_of_mem 1 hx

/-- The graded coefficient inclusion has the usual tensor-product inclusion as its ring map. -/
@[simp]
theorem baseChangeMap_toRingHom :
    (baseChangeMap S 𝒜).toRingHom =
      (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom := (rfl)

/-- Coefficient extension sends a homogeneous element to its pure tensor with one. -/
@[simp]
theorem baseChangeMap_apply (a : A) : baseChangeMap S 𝒜 a = 1 ⊗ₜ[R] a := (rfl)

section IsBaseChange

variable {S} {B : Type*} [Semiring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
  [DecidableEq ι] [AddMonoid ι] [GradedAlgebra 𝒜] {ℬ : ι → Submodule S B} [GradedAlgebra ℬ]
  (f : 𝒜 →+*ᵍ ℬ) (hfR : ∀ r : R, f (algebraMap R A r) = algebraMap R B r)

/-- The graded comparison map `S ⊗[R] A → B`, `s ⊗ a ↦ s • f a`, of a graded ring homomorphism
`f` over the coefficient extension `R → S`. It is the graded ring homomorphism underlying
`GradedAlgHom.liftEquiv`, applied to `f` as a graded `R`-algebra homomorphism. -/
noncomputable def baseChangeLift : (fun n ↦ (𝒜 n).baseChange S) →+*ᵍ ℬ :=
  (GradedAlgHom.liftEquiv 𝒜 ℬ
    ⟨{ toRingHom := f.toRingHom, commutes' := hfR }, f.map_mem⟩).toGradedRingHom

/-- The graded comparison map sends a pure tensor `s ⊗ a` to `s • f a`
(`GradedAlgHom.liftEquiv_tmul`). -/
@[simp]
theorem baseChangeLift_tmul (s : S) (a : A) :
    baseChangeLift 𝒜 f hfR (s ⊗ₜ[R] a) = s • f a :=
  GradedAlgHom.liftEquiv_tmul _ s a

/-- The graded comparison map restricts to `f` along the coefficient inclusion. -/
@[simp]
theorem baseChangeLift_comp_baseChangeMap :
    (baseChangeLift 𝒜 f hfR).comp (baseChangeMap S 𝒜) = f :=
  GradedRingHom.ext fun a ↦ by simp

variable {𝒜 f hfR} in
/-- If `f` exhibits `B` as the base change of `A`, the graded comparison map `S ⊗[R] A → B` is
bijective. -/
theorem bijective_baseChangeLift
    (hf : IsBaseChange S ({ toRingHom := f.toRingHom, commutes' := hfR } : A →ₐ[R] B).toLinearMap) :
    Function.Bijective (baseChangeLift 𝒜 f hfR) := by
  have h : ⇑(baseChangeLift 𝒜 f hfR) = hf.equiv := by
    funext x
    induction x using TensorProduct.inductionOn with
    | tmul s a => simp [IsBaseChange.equiv_tmul]
    | add x y hx hy => simp [hx, hy]
  rw [h]
  exact hf.equiv.bijective

variable
  (hf : IsBaseChange S ({ toRingHom := f.toRingHom, commutes' := hfR } : A →ₐ[R] B).toLinearMap)

/-- The inverse of the graded comparison map `S ⊗[R] A → B` of a graded ring homomorphism
exhibiting `B` as the base change of `A`, which is graded as well. -/
noncomputable def baseChangeLiftInv : ℬ →+*ᵍ (fun n ↦ (𝒜 n).baseChange S) where
  __ := (RingEquiv.ofBijective _ (bijective_baseChangeLift hf)).symm.toRingHom
  map_mem {n b} hb := (Graded.map_mem_iff_of_injective (baseChangeLift 𝒜 f hfR)
    (bijective_baseChangeLift hf).injective).1 (by
      simpa [← RingEquiv.ofBijective_apply _ (bijective_baseChangeLift hf)] using hb)

/-- `baseChangeLiftInv` is a right inverse of the graded comparison map. -/
theorem baseChangeLift_baseChangeLiftInv :
    Function.RightInverse (baseChangeLiftInv 𝒜 f hfR hf) (baseChangeLift 𝒜 f hfR) :=
  (RingEquiv.ofBijective _ (bijective_baseChangeLift hf)).apply_symm_apply

/-- `baseChangeLiftInv` is a left inverse of the graded comparison map. -/
theorem baseChangeLiftInv_baseChangeLift :
    Function.LeftInverse (baseChangeLiftInv 𝒜 f hfR hf) (baseChangeLift 𝒜 f hfR) :=
  (RingEquiv.ofBijective _ (bijective_baseChangeLift hf)).symm_apply_apply

include hf in
variable {𝒜 f hfR} in
/-- **A graded base change is a base change in every degree.** If a graded ring homomorphism `f`
exhibits `B` as the base change `S ⊗[R] A`, then its restriction `φ : 𝒜ᵢ → ℬᵢ` to the degree-`i`
pieces exhibits `ℬᵢ` as the base change `S ⊗[R] 𝒜ᵢ`. -/
theorem isBaseChange_component {i : ι} (φ : 𝒜 i →ₗ[R] ℬ i) (hφ : ∀ x, (φ x : B) = f x) :
    IsBaseChange S φ := by
  rw [IsBaseChange.iff_liftBaseChange_bijective]
  -- the base change of `φ` is the bijection `S ⊗[R] 𝒜ᵢ ≃ (𝒜ᵢ).baseChange S` followed by the
  -- restriction of the bijective graded comparison `S ⊗[R] A → B` to the degree-`i` pieces
  have h (t : S ⊗[R] 𝒜 i) :
      ((φ.liftBaseChange S t : ℬ i) : B) = baseChangeLift 𝒜 f hfR ((𝒜 i).toBaseChange S t) := by
    induction t using TensorProduct.inductionOn with
    | tmul s x => simp [hφ]
    | add x y hx hy => simp [hx, hy]
  have hb := bijective_baseChangeLift hf
  have hi := DirectSum.toBaseChange_bijective 𝒜 (S := S) i
  refine ⟨fun x y hxy ↦ hi.1 (Subtype.ext (hb.1 ?_)), fun y ↦ ?_⟩
  · rw [← h, ← h, hxy]
  · obtain ⟨x, hx⟩ := hb.2 (y : B)
    have hxi : x ∈ (𝒜 i).baseChange S :=
      (Graded.map_mem_iff_of_injective (baseChangeLift 𝒜 f hfR) hb.1).1 (hx ▸ y.property)
    obtain ⟨t, ht⟩ := hi.2 ⟨x, hxi⟩
    exact ⟨t, Subtype.ext ((h t).trans
      ((congrArg (baseChangeLift 𝒜 f hfR ∘ Subtype.val) ht).trans hx))⟩

end IsBaseChange

end TauCeti.GradedAlgebra

namespace HomogeneousIdeal

open scoped TensorProduct
open TauCeti.GradedAlgebra

variable {ι R A : Type*} [DecidableEq ι] [AddCommMonoid ι] [PartialOrder ι]
  [CanonicallyOrderedAdd ι] [CommSemiring R] [Semiring A] [Algebra R A]
  (S : Type*) [CommSemiring S] [Algebra R S]
  (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]

/-- The irrelevant ideal after scalar extension lies in the ideal generated by the images
of the original positive-degree elements. In particular, coefficient extension defines a morphism
of `Proj`. -/
theorem irrelevant_le_map_baseChangeMap :
    irrelevant (fun n ↦ (𝒜 n).baseChange S) ≤ (irrelevant 𝒜).map (baseChangeMap S 𝒜) := by
  refine (irrelevant_le _).mpr fun n hn x hx ↦ ?_
  obtain ⟨y, hy⟩ := (𝒜 n).toBaseChange_surjective S ⟨x, hx⟩
  have hmem : ∀ y : S ⊗[R] 𝒜 n, ((𝒜 n).toBaseChange S y : S ⊗[R] A) ∈
      ((irrelevant 𝒜).map (baseChangeMap S 𝒜)).toIdeal := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simpa only [map_add, Submodule.coe_add] using add_mem hy hz
    | tmul s a =>
      rw [HomogeneousIdeal.toIdeal_map]
      have ha := Ideal.mem_map_of_mem (baseChangeMap S 𝒜 : A →+* S ⊗[R] A)
        (mem_irrelevant_of_mem 𝒜 hn a.property)
      simpa only [Submodule.coe_toBaseChange_tmul, RingHom.coe_coe, baseChangeMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] using
        Ideal.mul_mem_left _ (s ⊗ₜ[R] (1 : A)) ha
  -- `irrelevant_le` presents membership in the additive submonoid; the tensor induction
  -- uses membership in the ideal, with the same underlying carrier.
  change x ∈ ((irrelevant 𝒜).map (baseChangeMap S 𝒜)).toIdeal
  simpa only [hy] using hmem y

variable {S} {B : Type*} [Semiring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
  {ℬ : ι → Submodule S B} [GradedAlgebra ℬ] (f : 𝒜 →+*ᵍ ℬ)
  (hfR : ∀ r : R, f (algebraMap R A r) = algebraMap R B r)

/-- If a graded ring homomorphism `f : 𝒜 →+*ᵍ ℬ` over `R → S` exhibits `B` as the base change
`S ⊗[R] A`, then `ℬ₊ ≤ 𝒜₊.map f`, so that `f` induces a morphism `Proj ℬ ⟶ Proj 𝒜`. -/
theorem irrelevant_le_map_of_isBaseChange
    (hf : IsBaseChange S ({ toRingHom := f.toRingHom, commutes' := hfR } : A →ₐ[R] B).toLinearMap) :
    irrelevant ℬ ≤ (irrelevant 𝒜).map f := by
  rw [← baseChangeLift_comp_baseChangeMap 𝒜 f hfR]
  exact irrelevant_le_map_comp (irrelevant_le_map_baseChangeMap S 𝒜)
    (irrelevant_le_map_of_surjective _ (bijective_baseChangeLift hf).surjective)

end HomogeneousIdeal
