/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Ordered
public import TauCeti.Algebra.Category.ModuleCat.Indecomposable
public import TauCeti.Algebra.Homology.Ext.Realization

/-!
# Homological systems and their filtered objects

A homological system has indecomposable, pairwise nonisomorphic terms. Nonzero maps
respect its preorder and first extensions can only go strictly upwards. These
conditions make sense for infinite preorders as well.

For finite-length modules over any ring, the local endomorphism ring condition in
the ordered flag theorem follows from Fitting's lemma. This proves summand closure
as in Mendoza–Sáenz–Xi, Lemma 5.1(a), and Pérez Terrazas, *A note on homological
systems*, Corollary 0.8(3).
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian

universe u v w t

variable {I : Type w} [Preorder I] {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{t} C]

/-- A homological system indexed by a preorder. Distinct labels in the same stratum
still index distinct isomorphism classes. -/
structure IsHomologicalSystem (Θ : I → C) : Prop where
  /-- Every term is nonzero and indecomposable. -/
  indecomposable (i : I) : Indecomposable (Θ i)
  /-- Isomorphic terms have equal labels. -/
  distinct (i j : I) : Nonempty (Θ i ≅ Θ j) → i = j
  /-- Nonzero morphisms respect the preorder. -/
  hom_eq_zero (i j : I) : ¬ i ≤ j → ∀ f : Θ i ⟶ Θ j, f = 0
  /-- Nonzero first extensions require strict inequality of labels. -/
  ext_eq_zero (i j : I) : ¬ i < j → ∀ x : Ext.{t} (Θ i) (Θ j) 1, x = 0

/-- Precomposing a homological system with an order embedding gives a homological
system. In particular one may restrict to an arbitrary subset of labels. -/
theorem IsHomologicalSystem.comp {Θ : I → C} (h : IsHomologicalSystem.{u, v, w, t} Θ)
    {J : Type*} [Preorder J] (e : J ↪o I) :
    IsHomologicalSystem.{u, v, _, t} (Θ ∘ e) where
  indecomposable i := h.indecomposable (e i)
  distinct i j hij := e.injective (h.distinct _ _ hij)
  hom_eq_zero i j hij := h.hom_eq_zero _ _ (by simpa using hij)
  ext_eq_zero i j hij := h.ext_eq_zero _ _ (by simpa using hij)

/-- If the first-extension group vanishes, every conflation of the canonical
abelian exact structure with these end terms splits. -/
theorem ExactStructure.splitting_of_ext_eq_zero {S : ShortComplex C}
    (h : (ExactStructure.abelian C).Conflation S)
    (he : ∀ x : Ext.{t} S.X₃ S.X₁ 1, x = 0) : Nonempty S.Splitting := by
  have hS := (ExactStructure.abelian_conflation _).mp h
  obtain ⟨s, hs⟩ := hS.extClass_eq_zero_iff_exists_section.mp (he hS.extClass)
  exact ⟨ShortComplex.Splitting.ofExactOfSection _ hS.exact s hs hS.mono_f⟩

namespace IsHomologicalSystem

variable {Θ : I → C} (h : IsHomologicalSystem.{u, v, w, t} Θ) {s : Set I}

include h in
/-- For any upper set the corresponding factors can be put in a subobject, leaving
a quotient filtered by the complementary labels. This applies in particular to
a maximal stratum, with all its individual labels. -/
theorem exists_shortExact_of_isUpperSet (hs : IsUpperSet s) {X : C}
    (hX : (ExactStructure.abelian C).hasFiniteFlag (ObjectProperty.ofObj Θ) X) :
    ∃ (A B : C) (i : A ⟶ X) (p : X ⟶ B) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧
      (ExactStructure.abelian C).hasFiniteFlag (ObjectProperty.ofObj (fun j : s ↦ Θ j)) A ∧
      (ExactStructure.abelian C).hasFiniteFlag (ObjectProperty.ofObj (fun j : ↥sᶜ ↦ Θ j)) B := by
  let P := ObjectProperty.ofObj (fun j : s ↦ Θ j)
  let Q := ObjectProperty.ofObj (fun j : ↥sᶜ ↦ Θ j)
  have sub : ObjectProperty.ofObj Θ ≤ P ⊔ Q := by
    rintro _ ⟨i⟩
    by_cases hi : i ∈ s
    · exact Or.inl (ObjectProperty.ofObj_apply _ (⟨i, hi⟩ : s))
    · exact Or.inr (ObjectProperty.ofObj_apply _ (⟨i, hi⟩ : ↥sᶜ))
  have h' := (ExactStructure.abelian C).hasFiniteFlag_monotone sub _ hX
  simp only [← ExactStructure.abelian_conflation]
  refine h'.exists_conflation_of_sup ?_
  rintro @⟨A, M, B, a, b, w⟩ hS ⟨i⟩ ⟨j⟩
  exact ExactStructure.splitting_of_ext_eq_zero hS
    (h.ext_eq_zero i j fun hij ↦ j.property (hs hij.le i.property))

include h in
/-- The subobject and quotient cut out by an upper set are functorial. Every map
of middle terms extends uniquely between any two such short exact sequences. -/
theorem existsUnique_hom_of_isUpperSet (hs : IsUpperSet s) {S T : ShortComplex C}
    (hS : S.ShortExact) (hT : T.ShortExact)
    (h₁ : (ExactStructure.abelian C).hasFiniteFlag (ObjectProperty.ofObj
      (fun j : s ↦ Θ j)) S.X₁)
    (h₃ : (ExactStructure.abelian C).hasFiniteFlag (ObjectProperty.ofObj
      (fun j : ↥sᶜ ↦ Θ j)) T.X₃) (f : S.X₂ ⟶ T.X₂) : ∃! φ : S ⟶ T, φ.τ₂ = f := by
  refine (IsKernelCokernelPair.of_shortExact hS).existsUnique_hom_of_comp_eq_zero
    (IsKernelCokernelPair.of_shortExact hT) f (h₁.hom_eq_zero_of_factors h₃ ?_ _)
  rintro _ _ ⟨i⟩ ⟨j⟩
  exact h.hom_eq_zero i j fun hij ↦ j.property (hs hij i.property)

end IsHomologicalSystem

/-- First-extension vanishing gives the splitting hypothesis of the ordered flag
theorem. The labels need not represent distinct isomorphism classes. -/
theorem isStableUnderRetracts_hasFiniteFlag_of_ext (Θ : I → C)
    (hl : ∀ i, IsLocalRing (End (Θ i)))
    (ho : ∀ i j, ¬ i ≤ j → ∀ f : Θ i ⟶ Θ j, f = 0)
    (he : ∀ i j, ¬ i < j → ∀ x : Ext.{t} (Θ i) (Θ j) 1, x = 0) :
    ((ExactStructure.abelian C).hasFiniteFlag (ObjectProperty.ofObj Θ)).IsStableUnderRetracts := by
  refine (ExactStructure.abelian C).isStableUnderRetracts_hasFiniteFlag_of_ordered Θ hl ho ?_
  intro i j hij M a b w h
  exact ExactStructure.splitting_of_ext_eq_zero h (he i j hij)

/-- Direct summands of modules filtered by a homological system of finite-length
modules admit flags by the same family. -/
theorem IsHomologicalSystem.isStableUnderRetracts_hasFiniteFlag {R : Type u} [Ring R]
    [HasExt.{t} (ModuleCat.{v} R)] {Θ : I → ModuleCat.{v} R}
    (h : IsHomologicalSystem.{_, _, _, t} Θ) (hfin : ∀ i, IsFiniteLength R (Θ i)) :
    ((ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj Θ)).IsStableUnderRetracts :=
  isStableUnderRetracts_hasFiniteFlag_of_ext Θ
    (fun i ↦ (indecomposable_iff_isLocalRing_end _ (hfin i)).mp (h.indecomposable i))
    h.hom_eq_zero h.ext_eq_zero

end TauCeti
