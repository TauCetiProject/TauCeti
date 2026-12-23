/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import TauCeti.RingTheory.Patching.Data
public import TauCeti.RingTheory.Patching.Ideals

import Mathlib.Algebra.FiveLemma
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Range
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.RingTheory.FittingIdeal.Projective.Basic

/-!
# Finite projective patching data over an exact square

Let `R → R₁, R₂ → L` be an exact square of commutative rings (`TauCeti.ExactSquare`) and let
`D = (M₁, M₂, α)` be a patching datum over it, with module of sections `M`
(`TauCeti.PatchingData.sections`). The comparison maps `R₁ ⊗[R] M → M₁` and `R₂ ⊗[R] M → M₂` need
not be surjective in general. This file proves the results of Kedlaya–Liu that control them.

First, surjectivity of the first comparison map already gives surjectivity of the second, and
every element of the overlap `L ⊗[R₂] M₂` is then a difference `α (1 ⊗ x₁) - 1 ⊗ x₂`. When `M₁`
and `M₂` are moreover finite, a finitely generated submodule of `M` surjects onto both pieces
(Kedlaya–Liu, Lemma 1.3.8).

Second, suppose that the first comparison map is surjective for *every* patching datum whose
pieces are finite projective (`TauCeti.UniversalPatching`). Then for every such datum the module of
sections `M` is finitely presented and both comparison maps are bijective
(Kedlaya–Liu, Lemma 1.3.9(a)). So the datum is recovered from `M` by extension of scalars. The
surjectivity hypothesis has to be verified separately for each kind of square: by density for
glueing squares of complete Tate rings, and by the Beauville–Laszlo argument for completions.

Finally, if the corner spectra cover all maximal ideals of the base
(`TauCeti.ExactSquare.CoversMaximal`), the sections are projective (Kedlaya–Liu, Lemma 1.3.9(b)).
This descends idempotence of Fitting ideals through the exact square, without requiring flatness
of either corner map.

The proof presents `M` by a finite free module `F`: a morphism `Can F ⟶ D` with surjective
components exists by Lemma 1.3.8. Its kernel is again a finite projective patching datum, because
both components split, so the hypothesis applies to it. This makes the sequence of sections
`0 → sections (ker) → F → M → 0` exact on the right, and the five lemma compares it with the
pieces.

## Main definitions

* `TauCeti.UniversalPatching R R₁ R₂ L`: the first comparison map of every patching datum with
  finite projective pieces is surjective.

## Main results

* `TauCeti.ExactSquare.exists_transition_compareLeft_sub_compareRight_eq`,
  `TauCeti.ExactSquare.surjective_compareRight`,
  `TauCeti.ExactSquare.exists_fg_surjective_compareLeft_compareRight`: Kedlaya–Liu, Lemma 1.3.8.
* `TauCeti.ExactSquare.finite_sections`, `TauCeti.ExactSquare.finitePresentation_sections`: the
  sections of a finite projective datum are finitely presented, under `UniversalPatching`.
* `TauCeti.ExactSquare.bijective_compareLeft`, `TauCeti.ExactSquare.bijective_compareRight`: both
  comparison maps of a finite projective datum are bijective, under `UniversalPatching`.
* `TauCeti.ExactSquare.projective_of_baseChange`: projectivity of a finitely presented module
  is detected by its two scalar extensions under maximal-ideal covering.
* `TauCeti.ExactSquare.projective_sections`: the sections are projective under
  `UniversalPatching` and maximal-ideal covering.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemmas 1.3.8 and 1.3.9 ([arXiv:1301.0792](https://arxiv.org/abs/1301.0792)).
-/

public section

universe u

open TensorProduct

namespace TauCeti

/-- Projectivity of a finitely presented module is detected by its two scalar extensions over
an exact square whose corner spectra cover all maximal ideals of the base. -/
theorem ExactSquare.projective_of_baseChange
    {R R₁ R₂ L : Type*} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing L]
    [Algebra R R₁] [Algebra R R₂] [Algebra R₁ L] [Algebra R₂ L]
    [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L] (h : ExactSquare R R₁ R₂ L)
    (hcover : ExactSquare.CoversMaximal R R₁ R₂)
    (M : Type*) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]
    [Module.Projective R₁ (R₁ ⊗[R] M)] [Module.Projective R₂ (R₂ ⊗[R] M)] :
    Module.Projective R M := by
  apply projective_iff_forall_isIdempotentElem_fittingIdeal.mpr
  intro k
  apply h.isIdempotentElem_ideal_of_map hcover _ (fittingIdeal_fg k)
  · rw [← fittingIdeal_baseChange]
    exact projective_iff_forall_isIdempotentElem_fittingIdeal.mp inferInstance k
  · rw [← fittingIdeal_baseChange]
    exact projective_iff_forall_isIdempotentElem_fittingIdeal.mp inferInstance k

variable {R R₁ R₂ L : Type u} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing L]
  [Algebra R R₁] [Algebra R R₂] [Algebra R₁ L] [Algebra R₂ L]

open PatchingData

/-! ### The kernel of a morphism with split surjective components -/

section Kernel

variable {D E : PatchingData R R₁ R₂ L} (φ : E ⟶ D) (hφ₁ : Function.Surjective (Hom.left φ))
  (hφ₂ : Function.Surjective (Hom.right φ))

/-- The transition of `E` matches the kernels of the two components of `φ` over the overlap. -/
private theorem map_transition_ker_baseChange :
    (LinearMap.ker ((Hom.left φ).baseChange L)).map (E.transition : _ →ₗ[L] _) =
      LinearMap.ker ((Hom.right φ).baseChange L) := by
  ext y
  have hc := congr($(φ.transition_comp_baseChange) (E.transition.symm y))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at hc
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker,
    ← D.transition.map_eq_zero_iff, hc]

include hφ₁ hφ₂ in
private theorem map_transition_range_baseChange_subtype_ker :
    (LinearMap.range ((LinearMap.ker (Hom.left φ)).subtype.baseChange L)).map
        (E.transition : _ →ₗ[L] _) =
      LinearMap.range ((LinearMap.ker (Hom.right φ)).subtype.baseChange L) := by
  rw [LinearMap.range_baseChange, LinearMap.range_baseChange, Submodule.range_subtype,
    Submodule.range_subtype, ← LinearMap.ker_baseChange_of_surjective L _ hφ₁,
    ← LinearMap.ker_baseChange_of_surjective L _ hφ₂, map_transition_ker_baseChange]

variable [Module.Projective R₁ D.left] [Module.Projective R₂ D.right]

/-- The restriction of the transition of `E` to the kernels of the components of `φ`. -/
private noncomputable def kerTransition :
    L ⊗[R₁] LinearMap.ker (Hom.left φ) ≃ₗ[L] L ⊗[R₂] LinearMap.ker (Hom.right φ) :=
  (LinearEquiv.ofInjective _ (Submodule.baseChange_subtype_injective_of_isComplemented _
    ((Hom.left φ).isComplemented_ker_of_surjective hφ₁))).trans <|
    (E.transition.ofSubmodules _ _ (map_transition_range_baseChange_subtype_ker φ hφ₁ hφ₂)).trans
      (LinearEquiv.ofInjective _ (Submodule.baseChange_subtype_injective_of_isComplemented _
        ((Hom.right φ).isComplemented_ker_of_surjective hφ₂))).symm

private theorem baseChange_subtype_kerTransition (x : L ⊗[R₁] LinearMap.ker (Hom.left φ)) :
    (LinearMap.ker (Hom.right φ)).subtype.baseChange L (kerTransition φ hφ₁ hφ₂ x) =
      E.transition ((LinearMap.ker (Hom.left φ)).subtype.baseChange L x) := by
  simp only [kerTransition, LinearEquiv.trans_apply, LinearEquiv.ofInjective_symm_apply,
    LinearEquiv.ofSubmodules_apply, LinearEquiv.ofInjective_apply]

/-- The kernel of a morphism of patching data whose components are surjections onto projective
modules. -/
private noncomputable def kerData : PatchingData R R₁ R₂ L where
  left := LinearMap.ker (Hom.left φ)
  right := LinearMap.ker (Hom.right φ)
  transition := kerTransition φ hφ₁ hφ₂

/-- The inclusion of the kernel datum. -/
private noncomputable def kerHom : kerData φ hφ₁ hφ₂ ⟶ E :=
  ⟨(LinearMap.ker (Hom.left φ)).subtype, (LinearMap.ker (Hom.right φ)).subtype, fun x ↦
    (congrArg E.transition (LinearMap.baseChange_tmul
      (f := (LinearMap.ker (Hom.left φ)).subtype) (1 : L) x)).symm.trans
        (baseChange_subtype_kerTransition φ hφ₁ hφ₂ (1 ⊗ₜ x)).symm⟩

/-! The following lemmas state the defining properties of the kernel datum in terms of `kerHom`,
so that the proofs below never unfold `kerData`. -/

private theorem baseChange_right_kerHom_transition (x : L ⊗[R₁] (kerData φ hφ₁ hφ₂).left) :
    (Hom.right (kerHom φ hφ₁ hφ₂)).baseChange L ((kerData φ hφ₁ hφ₂).transition x) =
      E.transition ((Hom.left (kerHom φ hφ₁ hφ₂)).baseChange L x) :=
  baseChange_subtype_kerTransition φ hφ₁ hφ₂ x

private theorem injective_baseChange_right_kerHom :
    Function.Injective ((Hom.right (kerHom φ hφ₁ hφ₂)).baseChange L) :=
  Submodule.baseChange_subtype_injective_of_isComplemented _
    ((Hom.right φ).isComplemented_ker_of_surjective hφ₂)

private theorem range_baseChange_right_kerHom :
    LinearMap.range ((Hom.right (kerHom φ hφ₁ hφ₂)).baseChange L) =
      LinearMap.ker ((Hom.right φ).baseChange L) := by
  -- `kerHom` is the inclusion of the kernel, but its source is stated through `kerData`.
  have hr : LinearMap.range ((LinearMap.ker (Hom.right φ)).subtype.baseChange L) =
      LinearMap.ker ((Hom.right φ).baseChange L) := by
    rw [LinearMap.range_baseChange, Submodule.range_subtype,
      LinearMap.ker_baseChange_of_surjective L _ hφ₂]
  exact hr

private theorem exact_left_kerHom : Function.Exact (Hom.left (kerHom φ hφ₁ hφ₂)) (Hom.left φ) :=
  (Hom.left φ).exact_subtype_ker_map

private theorem exact_right_kerHom : Function.Exact (Hom.right (kerHom φ hφ₁ hφ₂)) (Hom.right φ) :=
  (Hom.right φ).exact_subtype_ker_map

private theorem finite_projective_kerData_left [Module.Finite R₁ E.left]
    [Module.Projective R₁ E.left] :
    Module.Finite R₁ (kerData φ hφ₁ hφ₂).left ∧ Module.Projective R₁ (kerData φ hφ₁ hφ₂).left :=
  have ⟨_, hq⟩ := (Hom.left φ).isComplemented_ker_of_surjective hφ₁
  ⟨Module.Finite.of_isCompl hq, Module.Projective.of_isCompl hq⟩

private theorem finite_projective_kerData_right [Module.Finite R₂ E.right]
    [Module.Projective R₂ E.right] :
    Module.Finite R₂ (kerData φ hφ₁ hφ₂).right ∧
      Module.Projective R₂ (kerData φ hφ₁ hφ₂).right :=
  have ⟨_, hq⟩ := (Hom.right φ).isComplemented_ker_of_surjective hφ₂
  ⟨Module.Finite.of_isCompl hq, Module.Projective.of_isCompl hq⟩

end Kernel

variable [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]

namespace ExactSquare

variable (h : ExactSquare R R₁ R₂ L) {D : PatchingData R R₁ R₂ L}
include h

/-- **Kedlaya–Liu, Lemma 1.3.8(a)**: if the first comparison map of a patching datum over an exact
square is surjective, every element of the overlap `L ⊗[R₂] M₂` is a difference
`α (1 ⊗ x₁) - 1 ⊗ x₂`, with `x₁` in the image of the first comparison map and `x₂` in the image of
the second. -/
theorem exists_transition_compareLeft_sub_compareRight_eq
    (hD : Function.Surjective D.compareLeft) (t : L ⊗[R₂] D.right) :
    ∃ z₁ z₂, D.transition (1 ⊗ₜ D.compareLeft z₁) - 1 ⊗ₜ D.compareRight z₂ = t := by
  -- The elements of this form are closed under addition.
  have hadd : ∀ t t' : L ⊗[R₂] D.right,
      (∃ z₁ z₂, D.transition (1 ⊗ₜ D.compareLeft z₁) - 1 ⊗ₜ D.compareRight z₂ = t) →
      (∃ z₁ z₂, D.transition (1 ⊗ₜ D.compareLeft z₁) - 1 ⊗ₜ D.compareRight z₂ = t') →
      ∃ z₁ z₂, D.transition (1 ⊗ₜ D.compareLeft z₁) - 1 ⊗ₜ D.compareRight z₂ = t + t' := by
    rintro _ _ ⟨z₁, z₂, rfl⟩ ⟨z₁', z₂', rfl⟩
    exact ⟨z₁ + z₁', z₂ + z₂', by simp only [map_add, tmul_add]; abel⟩
  obtain ⟨t, rfl⟩ := D.transition.surjective t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simpa only [map_add] using hadd _ _ hx hy
  | tmul l y =>
    obtain ⟨w, rfl⟩ := hD y
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => simpa only [map_add, tmul_add] using hadd _ _ hw hw'
    | tmul a m =>
      -- Split `l * a = b₁ - b₂` with `bᵢ ∈ Rᵢ`, using the surjectivity in the exact square.
      obtain ⟨⟨b₁, b₂⟩, hb⟩ := h.surjective (l * algebraMap R₁ L a)
      refine ⟨b₁ ⊗ₜ m, b₂ ⊗ₜ m, ?_⟩
      simp only [compareLeft_tmul, compareRight_tmul, ← smul_tmul, Algebra.smul_def, mul_one,
        D.transition_tmul_of_mem_sections m.property, ← sub_tmul]
      rw [show algebraMap R₁ L b₁ - algebraMap R₂ L b₂ = l * algebraMap R₁ L a from hb, mul_comm]

/-- **Kedlaya–Liu, Lemma 1.3.8(b)**: over an exact square, if the first comparison map
`R₁ ⊗[R] sections D → M₁` of a patching datum is surjective, so is the second. -/
theorem surjective_compareRight (hD : Function.Surjective D.compareLeft) :
    Function.Surjective D.compareRight := by
  intro v
  obtain ⟨z₁, z₂, hz⟩ := h.exists_transition_compareLeft_sub_compareRight_eq hD (1 ⊗ₜ v)
  have hs : (D.compareLeft z₁, v + D.compareRight z₂) ∈ D.sections := by
    rw [mem_sections_iff, tmul_add, ← hz, sub_add_cancel]
  exact ⟨1 ⊗ₜ ⟨_, hs⟩ - z₂, by simp⟩

/-- **Kedlaya–Liu, Lemma 1.3.8(c)**: over an exact square, if the pieces of a patching datum are
finite and its first comparison map is surjective, some finitely generated submodule of the
sections already surjects onto both pieces after extension of scalars. -/
theorem exists_fg_surjective_compareLeft_compareRight [Module.Finite R₁ D.left]
    [Module.Finite R₂ D.right] (hD : Function.Surjective D.compareLeft) :
    ∃ N : Submodule R D.sections, N.FG ∧
      Function.Surjective (D.compareLeft ∘ₗ N.subtype.baseChange R₁) ∧
      Function.Surjective (D.compareRight ∘ₗ N.subtype.baseChange R₂) := by
  obtain ⟨N₁, hN₁, h₁⟩ := D.compareLeft.exists_fg_surjective_comp_baseChange_subtype hD
  obtain ⟨N₂, hN₂, h₂⟩ :=
    D.compareRight.exists_fg_surjective_comp_baseChange_subtype (h.surjective_compareRight hD)
  exact ⟨N₁ ⊔ N₂, hN₁.sup hN₂,
    D.compareLeft.surjective_comp_baseChange_subtype_of_le le_sup_left h₁,
    D.compareRight.surjective_comp_baseChange_subtype_of_le le_sup_right h₂⟩

end ExactSquare

variable (R R₁ R₂ L) in
/-- The surjectivity hypothesis of Kedlaya–Liu, Lemma 1.3.9: for every patching datum whose two
pieces are finite projective, the first comparison map `R₁ ⊗[R] sections D → M₁` is surjective.
Over an exact square the second comparison map is then surjective as well
(`TauCeti.ExactSquare.surjective_compareRight`). -/
def UniversalPatching : Prop :=
  ∀ D : PatchingData R R₁ R₂ L, Module.Finite R₁ D.left → Module.Projective R₁ D.left →
    Module.Finite R₂ D.right → Module.Projective R₂ D.right → Function.Surjective D.compareLeft

/-- Unfold `UniversalPatching`, to prove it for a specific square. -/
theorem universalPatching_iff : UniversalPatching R R₁ R₂ L ↔
    ∀ D : PatchingData R R₁ R₂ L, Module.Finite R₁ D.left → Module.Projective R₁ D.left →
      Module.Finite R₂ D.right → Module.Projective R₂ D.right →
        Function.Surjective D.compareLeft :=
  .rfl

/-- Under `UniversalPatching`, the first comparison map of a patching datum with finite projective
pieces is surjective. -/
theorem UniversalPatching.surjective_compareLeft (hs : UniversalPatching R R₁ R₂ L)
    (D : PatchingData R R₁ R₂ L) [Module.Finite R₁ D.left] [Module.Projective R₁ D.left]
    [Module.Finite R₂ D.right] [Module.Projective R₂ D.right] :
    Function.Surjective D.compareLeft :=
  universalPatching_iff.mp hs D ‹_› ‹_› ‹_› ‹_›

/-! ### Sections of the kernel datum -/

section KernelSections

variable {D E : PatchingData R R₁ R₂ L} [Module.Projective R₁ D.left]
  [Module.Projective R₂ D.right] (φ : E ⟶ D) (hφ₁ : Function.Surjective (Hom.left φ))
  (hφ₂ : Function.Surjective (Hom.right φ))

/-- The sections functor is left exact on the kernel of `φ`. -/
private theorem exact_sectionsMap_kerHom :
    Function.Exact (sectionsMap (kerHom φ hφ₁ hφ₂)) (sectionsMap φ) := by
  intro x
  constructor
  · intro hx
    obtain ⟨k₁, hk₁⟩ := ((exact_left_kerHom φ hφ₁ hφ₂) _).mp
      (by simpa using congr(($hx : D.left × D.right).1))
    obtain ⟨k₂, hk₂⟩ := ((exact_right_kerHom φ hφ₁ hφ₂) _).mp
      (by simpa using congr(($hx : D.left × D.right).2))
    have hk : (k₁, k₂) ∈ (kerData φ hφ₁ hφ₂).sections := by
      rw [mem_sections_iff]
      apply injective_baseChange_right_kerHom φ hφ₁ hφ₂
      rw [baseChange_right_kerHom_transition, LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul, hk₁, hk₂]
      exact (E.mem_sections_iff _).mp x.property
    exact ⟨⟨_, hk⟩, by ext <;> simp [hk₁, hk₂]⟩
  · rintro ⟨k, rfl⟩
    ext
    · simpa using (exact_left_kerHom φ hφ₁ hφ₂).apply_apply_eq_zero _
    · simpa using (exact_right_kerHom φ hφ₁ hφ₂).apply_apply_eq_zero _

/-- If the first comparison map of the kernel datum is surjective, every section of `D` lifts to a
section of `E`. -/
private theorem surjective_sectionsMap (h : ExactSquare R R₁ R₂ L)
    (hK : Function.Surjective (kerData φ hφ₁ hφ₂).compareLeft) :
    Function.Surjective (sectionsMap φ) := by
  intro m
  obtain ⟨y₁, hy₁⟩ := hφ₁ (m : D.left × D.right).1
  obtain ⟨y₂, hy₂⟩ := hφ₂ (m : D.left × D.right).2
  -- The defect `α (1 ⊗ y₁) - 1 ⊗ y₂` of the pair `(y₁, y₂)` lies in the kernel of `φ` over `L`.
  have hδ : E.transition (1 ⊗ₜ y₁) - 1 ⊗ₜ y₂ ∈ LinearMap.ker ((Hom.right φ).baseChange L) := by
    rw [LinearMap.mem_ker, map_sub, ← φ.comm, LinearMap.baseChange_tmul, hy₁, hy₂,
      (D.mem_sections_iff _).mp m.property, sub_self]
  rw [← range_baseChange_right_kerHom φ hφ₁ hφ₂] at hδ
  obtain ⟨t, ht⟩ := hδ
  -- Correct the pair by a pair of elements of the kernels with the same defect.
  obtain ⟨z₁, z₂, hz⟩ := h.exists_transition_compareLeft_sub_compareRight_eq hK t
  set k₁ := Hom.left (kerHom φ hφ₁ hφ₂) ((kerData φ hφ₁ hφ₂).compareLeft z₁)
  set k₂ := Hom.right (kerHom φ hφ₁ hφ₂) ((kerData φ hφ₁ hφ₂).compareRight z₂)
  have hk := congr((Hom.right (kerHom φ hφ₁ hφ₂)).baseChange L $hz)
  rw [map_sub, baseChange_right_kerHom_transition, LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul, ht] at hk
  have hs : (y₁ - k₁, y₂ - k₂) ∈ E.sections := by
    rw [mem_sections_iff, tmul_sub, map_sub, tmul_sub, sub_eq_sub_iff_sub_eq_sub]
    exact hk.symm
  refine ⟨⟨_, hs⟩, ?_⟩
  ext
  · simp [k₁, hy₁, (exact_left_kerHom φ hφ₁ hφ₂).apply_apply_eq_zero]
  · simp [k₂, hy₂, (exact_right_kerHom φ hφ₁ hφ₂).apply_apply_eq_zero]

/-- If `φ` is surjective on sections, the sequence of sections
`sections (ker φ) → sections E → sections D` stays exact after any extension of scalars. -/
private theorem exact_baseChange_sectionsMap (S : Type u) [CommRing S] [Algebra R S]
    (hsec : Function.Surjective (sectionsMap φ)) :
    Function.Exact ((sectionsMap (kerHom φ hφ₁ hφ₂)).baseChange S)
      ((sectionsMap φ).baseChange S) := by
  rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
  exact lTensor_exact S (f := sectionsMap (kerHom φ hφ₁ hφ₂)) (g := sectionsMap φ)
    (exact_sectionsMap_kerHom φ hφ₁ hφ₂) hsec

end KernelSections

namespace ExactSquare

variable (h : ExactSquare R R₁ R₂ L) {D : PatchingData R R₁ R₂ L}
include h

/-- A finite patching datum with surjective first comparison map receives a morphism with
surjective components from the canonical datum of a finite free module (Kedlaya–Liu, proof of
Lemma 1.3.9). -/
private theorem exists_hom_can_surjective [Module.Finite R₁ D.left] [Module.Finite R₂ D.right]
    (hD : Function.Surjective D.compareLeft) :
    ∃ (n : ℕ) (φ : can R R₁ R₂ L (Fin n → R) ⟶ D),
      Function.Surjective (Hom.left φ) ∧ Function.Surjective (Hom.right φ) := by
  obtain ⟨N, hN, h₁, h₂⟩ := h.exists_fg_surjective_compareLeft_compareRight hD
  have := Module.Finite.iff_fg.mpr hN
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R N
  refine ⟨n, (homEquiv _ D).symm (N.subtype ∘ₗ f), ?_, ?_⟩
  · have : Hom.left ((homEquiv _ D).symm (N.subtype ∘ₗ f)) =
        (D.compareLeft ∘ₗ N.subtype.baseChange R₁) ∘ₗ f.baseChange R₁ := by
      ext
      simp
    rw [this]
    exact h₁.comp (LinearMap.baseChange_surjective R₁ hf)
  · have : Hom.right ((homEquiv _ D).symm (N.subtype ∘ₗ f)) =
        (D.compareRight ∘ₗ N.subtype.baseChange R₂) ∘ₗ f.baseChange R₂ := by
      ext
      simp
    rw [this]
    exact h₂.comp (LinearMap.baseChange_surjective R₂ hf)

variable [Module.Finite R₁ D.left] [Module.Projective R₁ D.left] [Module.Finite R₂ D.right]
  [Module.Projective R₂ D.right]

/-- Under `UniversalPatching`, a finite projective patching datum is presented by the canonical
datum of a finite free module: there is a morphism `Can (R^n) ⟶ D` with surjective components
whose kernel datum is again finite projective, with surjective first comparison map, and which is
surjective on sections. -/
private theorem exists_presentation (hs : UniversalPatching R R₁ R₂ L) :
    ∃ (n : ℕ) (φ : can R R₁ R₂ L (Fin n → R) ⟶ D) (hφ₁ : Function.Surjective (Hom.left φ))
      (hφ₂ : Function.Surjective (Hom.right φ)),
      (Module.Finite R₁ (kerData φ hφ₁ hφ₂).left ∧ Module.Projective R₁ (kerData φ hφ₁ hφ₂).left ∧
        Module.Finite R₂ (kerData φ hφ₁ hφ₂).right ∧
          Module.Projective R₂ (kerData φ hφ₁ hφ₂).right) ∧
      Function.Surjective (kerData φ hφ₁ hφ₂).compareLeft ∧
      Function.Surjective (sectionsMap φ) := by
  obtain ⟨n, φ, hφ₁, hφ₂⟩ := h.exists_hom_can_surjective (hs.surjective_compareLeft D)
  obtain ⟨_, _⟩ := finite_projective_kerData_left φ hφ₁ hφ₂
  obtain ⟨_, _⟩ := finite_projective_kerData_right φ hφ₁ hφ₂
  have hK := hs.surjective_compareLeft (kerData φ hφ₁ hφ₂)
  exact ⟨n, φ, hφ₁, hφ₂, ⟨‹_›, ‹_›, ‹_›, ‹_›⟩, hK, surjective_sectionsMap φ hφ₁ hφ₂ h hK⟩

/-- Under `UniversalPatching`, the sections of a finite projective patching datum over an exact
square form a finitely generated module (Kedlaya–Liu, Lemma 1.3.9(a)). -/
theorem finite_sections (hs : UniversalPatching R R₁ R₂ L) : Module.Finite R D.sections := by
  obtain ⟨n, φ, _, _, _, _, hsec⟩ := h.exists_presentation (D := D) hs
  have := Module.Finite.equiv (h.canUnitEquiv (L := L) (Fin n → R)
    (h.injective_patchingDiagonal (Fin n → R)))
  exact .of_surjective _ hsec

/-- **Kedlaya–Liu, Lemma 1.3.9(a)**: under `UniversalPatching`, the sections of a finite
projective patching datum over an exact square form a finitely presented module. -/
theorem finitePresentation_sections (hs : UniversalPatching R R₁ R₂ L) :
    Module.FinitePresentation R D.sections := by
  obtain ⟨n, φ, hφ₁, hφ₂, ⟨_, _, _, _⟩, _, hsec⟩ := h.exists_presentation (D := D) hs
  -- Present the sections by `R^n`. The kernel of the presentation is the image of the sections
  -- of the kernel datum, which are finitely generated by `finite_sections`.
  have := h.finite_sections (D := kerData φ hφ₁ hφ₂) hs
  let e := h.canUnitEquiv (L := L) (Fin n → R) (h.injective_patchingDiagonal (Fin n → R))
  refine Module.finitePresentation_of_surjective (sectionsMap φ ∘ₗ e.toLinearMap)
    (hsec.comp e.surjective) ?_
  rw [LinearMap.ker_comp, (exact_sectionsMap_kerHom φ hφ₁ hφ₂).linearMap_ker_eq,
    Submodule.comap_equiv_eq_map_symm]
  exact (Submodule.fg_range _).map _

/-- **Kedlaya–Liu, Lemma 1.3.9(a)**: under `UniversalPatching`, the first comparison map
`R₁ ⊗[R] sections D → M₁` of a finite projective patching datum over an exact square is
bijective. -/
theorem bijective_compareLeft (hs : UniversalPatching R R₁ R₂ L) :
    Function.Bijective D.compareLeft := by
  obtain ⟨n, φ, hφ₁, hφ₂, _, hK, hsec⟩ := h.exists_presentation (D := D) hs
  -- Five lemma: compare `R₁ ⊗ sections (ker φ) → R₁ ⊗ R^n → R₁ ⊗ sections D → 0` with
  -- `0 → ker φ₁ → R₁ ⊗ R^n → M₁ → 0`.
  exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact
    ((sectionsMap (kerHom φ hφ₁ hφ₂)).baseChange R₁) ((sectionsMap φ).baseChange R₁)
    (Hom.left (kerHom φ hφ₁ hφ₂)) (Hom.left φ) (kerData φ hφ₁ hφ₂).compareLeft
    (can R R₁ R₂ L (Fin n → R)).compareLeft D.compareLeft (left_comp_compareLeft _ _)
    (left_comp_compareLeft _ _) (exact_baseChange_sectionsMap φ hφ₁ hφ₂ R₁ hsec)
    (exact_left_kerHom φ hφ₁ hφ₂) hK
    (h.bijective_compareLeft_can _ (h.injective_patchingDiagonal _))
    (LinearMap.baseChange_surjective R₁ hsec) hφ₁

/-- **Kedlaya–Liu, Lemma 1.3.9(a)**: under `UniversalPatching`, the second comparison map
`R₂ ⊗[R] sections D → M₂` of a finite projective patching datum over an exact square is
bijective. -/
theorem bijective_compareRight (hs : UniversalPatching R R₁ R₂ L) :
    Function.Bijective D.compareRight := by
  obtain ⟨n, φ, hφ₁, hφ₂, _, hK, hsec⟩ := h.exists_presentation (D := D) hs
  -- Five lemma: compare `R₂ ⊗ sections (ker φ) → R₂ ⊗ R^n → R₂ ⊗ sections D → 0` with
  -- `0 → ker φ₂ → R₂ ⊗ R^n → M₂ → 0`.
  exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact
    ((sectionsMap (kerHom φ hφ₁ hφ₂)).baseChange R₂) ((sectionsMap φ).baseChange R₂)
    (Hom.right (kerHom φ hφ₁ hφ₂)) (Hom.right φ) (kerData φ hφ₁ hφ₂).compareRight
    (can R R₁ R₂ L (Fin n → R)).compareRight D.compareRight (right_comp_compareRight _ _)
    (right_comp_compareRight _ _) (exact_baseChange_sectionsMap φ hφ₁ hφ₂ R₂ hsec)
    (exact_right_kerHom φ hφ₁ hφ₂) (h.surjective_compareRight hK)
    (h.bijective_compareRight_can _ (h.injective_patchingDiagonal _))
    (LinearMap.baseChange_surjective R₂ hsec) hφ₂

/-- **Kedlaya–Liu, Lemma 1.3.9(b)**: under universal comparison surjectivity and maximal-ideal
covering, the sections of a finite projective patching datum are projective over the base. -/
theorem projective_sections (hs : UniversalPatching R R₁ R₂ L)
    (hcover : CoversMaximal R R₁ R₂)
    (D : PatchingData R R₁ R₂ L)
    [Module.Finite R₁ D.left] [Module.Projective R₁ D.left]
    [Module.Finite R₂ D.right] [Module.Projective R₂ D.right] :
    Module.Projective R D.sections := by
  have := h.finitePresentation_sections (D := D) hs
  have := Module.Projective.of_equiv
    (LinearEquiv.ofBijective D.compareLeft (h.bijective_compareLeft hs)).symm
  have := Module.Projective.of_equiv
    (LinearEquiv.ofBijective D.compareRight (h.bijective_compareRight hs)).symm
  exact h.projective_of_baseChange hcover D.sections

end ExactSquare

end TauCeti
