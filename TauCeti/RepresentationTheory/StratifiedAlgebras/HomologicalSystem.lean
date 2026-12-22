/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Indecomposable

/-!
# Homological systems and their filtered objects

A homological system has indecomposable, pairwise nonisomorphic terms. Nonzero maps
respect its preorder and first extensions can only go strictly upwards. These
conditions make sense for infinite preorders as well.

For finite-length modules over any ring, the local endomorphism ring condition in
the ordered flag theorem follows from Fitting's lemma. This proves summand closure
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

variable {I : Type w} [Preorder I] {C : Type u} [Category.{v} C] [Abelian C]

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

namespace IsHomologicalSystem

variable {Θ : I → C}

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

/-- When the source admits a projective presentation, the splitting axiom forces
every first extension to vanish unless the labels increase strictly. -/
theorem ext_eq_zero [HasExt.{t} C] (h : IsHomologicalSystem Θ) (i j : I)
    [Nonempty (CategoryTheory.ProjectivePresentation (Θ i))] (hij : ¬ i < j)
    (x : Ext.{t} (Θ i) (Θ j) 1) : x = 0 := by
  obtain ⟨P⟩ := ‹Nonempty (CategoryTheory.ProjectivePresentation (Θ i))›
  have hP : (ShortComplex.mk (Limits.kernel.ι P.f) P.f (Limits.kernel.condition P.f)).ShortExact :=
    ShortComplex.ShortExact.mk (ShortComplex.exact_kernel P.f)
  obtain ⟨M, a, b, w, hS, rfl⟩ := hP.exists_extClass_eq (Θ j) x
  obtain ⟨s⟩ := h.nonempty_splitting i j hij hS
  exact hS.extClass_eq_zero_iff_exists_section.mpr ⟨s.s, s.s_g⟩

end IsHomologicalSystem

/-- Direct summands of modules filtered by a homological system of finite-length
modules admit flags by the same family. -/
theorem IsHomologicalSystem.isStableUnderRetracts_hasFiniteFlag {R : Type u} [Ring R]
    {Θ : I → ModuleCat.{v} R}
    (h : IsHomologicalSystem Θ) (hfin : ∀ i, IsFiniteLength R (Θ i)) :
    ((ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj Θ)).IsStableUnderRetracts := by
  refine (ExactStructure.abelian _).isStableUnderRetracts_hasFiniteFlag_of_ordered Θ
    (fun i ↦ (indecomposable_iff_isLocalRing_end _ (hfin i)).mp (h.indecomposable i))
    h.hom_eq_zero ?_
  intro i j hij M a b w hS
  exact h.nonempty_splitting i j hij ((ExactStructure.abelian_conflation _).mp hS)

end TauCeti
