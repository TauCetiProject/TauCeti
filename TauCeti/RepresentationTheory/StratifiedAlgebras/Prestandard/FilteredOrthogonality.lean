/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Orthogonality

/-!
# Orthogonality on finite flags

For arbitrary sets of labels, extensions from standard flags to flags by a
second family are detected on pairs of factors. For proper costandards the
positive groups vanish. In degree zero, a nonzero morphism forces the two
sets of labels to meet. The latter needs no stratification.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras

universe t u v w w'

variable {R : Type u} [Ring R] {I : Type w} {M N : ModuleCat.{v} R}
  {s r : Set I}

section Detection

variable [LE I] {P : I → ModuleCat.{v} R} [HasExt.{t} (ModuleCat.{v} R)]

/-- To test vanishing from standard flags to flags by a family, test just
the pairs of generators. The family on the right can use any index type. -/
theorem ext_eq_zero_of_hasFiniteFlag_standardObjects {J : Type w'}
    {Y : J → ModuleCat.{v} R}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects P s) M)
    (hN : (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj Y).isoClosure N)
    {n : ℕ} (h : ∀ i ∈ s, ∀ j, ∀ x : Ext.{t} (standardQuotient P i) (Y j) n, x = 0)
    (x : Ext.{t} M N n) : x = 0 := by
  let Q := (ExactStructure.abelian _).hasFiniteFlag (standardObjects P s)
  have he : (ExactStructure.abelian _).IsExtensionClosed (Q.extRightOrthogonal.{t} n) :=
    (ExactStructure.isExtensionClosed_abelian_iff _).mpr inferInstance
  have hle : (ObjectProperty.ofObj Y).isoClosure ≤ Q.extRightOrthogonal.{t} n := by
    rw [ObjectProperty.isoClosure_le_iff, ObjectProperty.ofObj_le_iff]
    intro j
    rw [ObjectProperty.extRightOrthogonal_iff]
    intro Z hZ y
    by_contra hy
    obtain ⟨i, hi, z, hz⟩ := exists_standardQuotient_ext_ne_zero hZ hy
    exact hz (h i hi j z)
  exact ObjectProperty.extRightOrthogonal_iff.mp
    (ExactStructure.hasFiniteFlag_le he hle N hN) hM x

end Detection

variable {L E : I → ModuleCat.{v} R}

/-- Proper costandards with labels in a given set, up to isomorphism. -/
abbrev properCostandardObjects [LT I] (ι : ∀ k, L k ⟶ E k) (s : Set I) :
    ObjectProperty (ModuleCat.{v} R) :=
  (ObjectProperty.ofObj fun j : s ↦ properCostandard ι j).isoClosure

variable [Preorder I] {D : LabelledCovers.{u, v} R I} {ι : ∀ k, D.L k ⟶ E k}
  [∀ k, Injective (E k)]

/-- A nonzero morphism from a standard flag to a proper costandard flag
requires a common label, even before imposing the stratification condition. -/
theorem hom_eq_zero_of_disjoint_standard_properCostandard
    (hι : ∀ k, IsEssentialMono (ι k)) (hs : Disjoint s r)
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P s) M)
    (hN : (ExactStructure.abelian _).hasFiniteFlag (properCostandardObjects ι r) N)
    (f : M ⟶ N) : f = 0 := by
  let := HasExt.standard (ModuleCat.{v} R)
  apply Ext.addEquiv₀.symm.map_eq_zero_iff.mp
  refine ext_eq_zero_of_hasFiniteFlag_standardObjects hM hN ?_ _
  intro i hi j x
  exact Ext.addEquiv₀.map_eq_zero_iff.mp
    (hom_standardQuotient_properCostandard_eq_zero hι
      (fun e : i = j.val ↦ Set.disjoint_left.mp hs hi (e.symm ▸ j.property)) (Ext.addEquiv₀ x))

variable [HasExt.{t} (ModuleCat.{v} R)]

/-- Standard flags are left orthogonal in every positive degree to flags
by proper costandards. Neither set of labels has to be an order ideal. -/
theorem IsPrestandardlyStratified.ext_standardFlags_properCostandardFlags_eq_zero
    (h : IsPrestandardlyStratified D) (hι : ∀ k, IsEssentialMono (ι k))
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P s) M)
    (hN : (ExactStructure.abelian _).hasFiniteFlag (properCostandardObjects ι r) N)
    {n : ℕ} (x : Ext.{t} M N (n + 1)) : x = 0 :=
  ext_eq_zero_of_hasFiniteFlag_standardObjects hM hN
    (fun _ _ _ ↦ h.ext_standardQuotient_properCostandard_eq_zero hι) x

end TauCeti.StratifiedAlgebras
