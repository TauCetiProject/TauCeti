/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Abelian
public import TauCeti.CategoryTheory.Abelian.Fitting

/-!
# Homological systems and their filtered objects

In a preadditive category with binary biproducts, a homological system consists of
indecomposable, pairwise nonisomorphic terms. Nonzero maps respect the preorder, and
nonsplit short exact sequences can only go strictly upwards. The preorder may be infinite.

For finite-length objects in an abelian category, Fitting's lemma gives the local
endomorphism rings needed by the ordered flag theorem. This proves summand closure
as in Mendoza–Sáenz–Xi and Pérez Terrazas. The splitting axiom does not require
a choice of universe for extension groups.

## References

* O. Mendoza, C. Sáenz and C. Xi, *Homological systems in module categories over
  pre-ordered sets*, Q. J. Math. **60** (2009), 75–103, Lemma 5.1(a),
  <https://doi.org/10.1093/qmath/han003>.
* J. E. Pérez Terrazas, *A note on homological systems*, arXiv:2105.02355 (2021),
  Corollary 0.8(3).
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian

universe u v w t

variable {I : Type w} [Preorder I] {C : Type u} [Category.{v} C]

section

variable [Preadditive C] [Limits.HasBinaryBiproducts C]

/-- A homological system indexed by a preorder. Distinct labels in the same stratum
still index distinct isomorphism classes. -/
structure IsHomologicalSystem (Θ : I → C) : Prop where
  /-- Every term is nonzero and indecomposable. -/
  indecomposable (i : I) : Indecomposable (Θ i)
  /-- Isomorphic terms have equal labels. -/
  distinct (i j : I) : Nonempty (Θ i ≅ Θ j) → i = j
  /-- Nonzero morphisms respect the preorder. -/
  hom_eq_zero (i j : I) : ¬ i ≤ j → ∀ f : Θ i ⟶ Θ j, f = 0
  /-- Nonsplit short exact sequences require strict inequality of labels. -/
  nonempty_splitting (i j : I) : ¬ i < j → ∀ {M : C} {a : Θ j ⟶ M} {b : M ⟶ Θ i} {w : a ≫ b = 0},
    (ShortComplex.mk a b w).ShortExact → Nonempty (ShortComplex.mk a b w).Splitting

/-- Precomposing a homological system with an order embedding gives a homological
system. In particular one may restrict to an arbitrary subset of labels. -/
theorem IsHomologicalSystem.comp {Θ : I → C} (h : IsHomologicalSystem Θ)
    {J : Type*} [Preorder J] (e : J ↪o I) :
    IsHomologicalSystem (Θ ∘ e) where
  indecomposable i := h.indecomposable (e i)
  distinct i j hij := e.injective (h.distinct _ _ hij)
  hom_eq_zero i j hij := h.hom_eq_zero _ _ (by simpa using hij)
  nonempty_splitting i j hij := by
    intro M a b w hS
    exact h.nonempty_splitting (e i) (e j) (by simpa using hij) hS

end

namespace IsHomologicalSystem

variable [Abelian C] {Θ : I → C}

/-- First-extension vanishing supplies the splitting axiom of a homological system. -/
theorem of_ext_eq_zero [HasExt.{t} C] (hind : ∀ i, Indecomposable (Θ i))
    (hd : ∀ i j, Nonempty (Θ i ≅ Θ j) → i = j)
    (ho : ∀ i j, ¬ i ≤ j → ∀ f : Θ i ⟶ Θ j, f = 0)
    (he : ∀ i j, ¬ i < j → ∀ x : Ext.{t} (Θ i) (Θ j) 1, x = 0) :
    IsHomologicalSystem Θ where
  indecomposable := hind
  distinct := hd
  hom_eq_zero := ho
  nonempty_splitting i j hij := by
    intro M a b w hS
    exact hS.nonempty_splitting_of_ext_eq_zero (he i j hij)

/-- First extensions between terms of a homological system vanish unless the labels
increase strictly. -/
theorem ext_eq_zero [HasExt.{t} C] (h : IsHomologicalSystem Θ) (i j : I)
    (hij : ¬ i < j)
    (x : Ext.{t} (Θ i) (Θ j) 1) : x = 0 := by
  obtain ⟨M, a, b, w, hS, rfl⟩ := x.exists_extClass_eq
  exact hS.extClass_eq_zero_iff_nonempty_splitting.mpr (h.nonempty_splitting i j hij hS)

/-- Direct summands of objects filtered by a homological system of finite-length
objects in an abelian category admit flags by the same family. -/
theorem isStableUnderRetracts_hasFiniteFlag
    (h : IsHomologicalSystem Θ) (hfin : ∀ i, length (Θ i) ≠ ⊤) :
    ((ExactStructure.abelian C).hasFiniteFlag (ObjectProperty.ofObj Θ)).IsStableUnderRetracts := by
  refine (ExactStructure.abelian C).isStableUnderRetracts_hasFiniteFlag_of_ordered Θ
    (fun i ↦ (h.indecomposable i).isLocalRing_end (hfin i)) h.hom_eq_zero ?_
  intro i j hij M a b w hS
  exact h.nonempty_splitting i j hij ((ExactStructure.abelian_conflation _).mp hS)

end IsHomologicalSystem

end TauCeti
