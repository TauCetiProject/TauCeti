/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Flag.Basic
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Ext
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Hom

/-!
# Disjoint labels for standard and proper costandard flags

Every morphism from a standard flag to a proper costandard flag vanishes if
their allowed labels are disjoint and the local embedding and injectivity conditions
hold for each allowed pair. The marks are arbitrary. No stratification is required.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {M N : ModuleCat.{v} R}
  {s r : Set I}

variable {E : I → ModuleCat.{v} R}
variable [Preorder I] {D : LabelledCovers.{u, v} R I} {ι : ∀ k, D.L k ⟶ E k}

/-- Disjoint allowed label sets force every map between the flags to vanish. For
an allowed pair `i`, `j` with `j ≤ i`, it suffices that the source simple embed in
its ambient injective. Otherwise the target simple must embed essentially in its
ambient module. The marks are arbitrary. -/
theorem hom_eq_zero_of_disjoint_of_hasFiniteFlag_standardObjects_properCostandardObjects
    (hu : ∀ i ∈ s, ∀ j ∈ r, j ≤ i → ∃ u : D.L i ⟶ E i, Mono u)
    (hE : ∀ i ∈ s, ∀ j ∈ r, j ≤ i → Injective (E i))
    (ht : ∀ i ∈ s, ∀ j ∈ r, ¬ j ≤ i → ∃ t : D.L j ⟶ E j, IsEssentialMono t)
    (hs : Disjoint s r)
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P s) M)
    (hN : (ExactStructure.abelian _).hasFiniteFlag (properCostandardObjects ι r) N)
    (f : M ⟶ N) : f = 0 := by
  let := HasExt.standard (ModuleCat.{v} R)
  apply Ext.addEquiv₀.symm.map_eq_zero_iff.mp
  refine ext_eq_zero_of_hasFiniteFlag_standardObjects hM hN ?_ _
  intro i hi j x
  exact Ext.addEquiv₀.map_eq_zero_iff.mp
    (hom_standardQuotient_properCostandard_eq_zero (hu i hi j.val j.property)
      (hE i hi j.val j.property) (ht i hi j.val j.property)
      (fun e : i = j.val ↦ Set.disjoint_left.mp hs hi (e.symm ▸ j.property)) (Ext.addEquiv₀ x))

end TauCeti.StratifiedAlgebras
