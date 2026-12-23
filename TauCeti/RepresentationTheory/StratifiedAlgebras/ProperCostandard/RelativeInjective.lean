/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Relative injectivity of proper costandards

Maps to a proper costandard extend across monomorphisms whose cokernel has no maps
to the ambient injectives outside the strict lower set. This yields first Ext vanishing.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {L E : I → ModuleCat.{v} R}

variable [LT I] (ι : ∀ i, L i ⟶ E i) {j : I} [Injective (E j)]

/-- A map into the proper costandard extends across a monomorphism if its cokernel
has no maps to any of the excluded ambient modules. -/
theorem exists_comp_properCostandard_of_shortExact {S : ShortComplex (ModuleCat.{v} R)}
    (hS : S.ShortExact) (h : ∀ k, ¬ k < j → ∀ f : S.X₃ ⟶ E k, f = 0)
    (a : S.X₁ ⟶ properCostandard ι j) :
    ∃ b : S.X₂ ⟶ properCostandard ι j, S.f ≫ b = a := by
  have := hS.mono_f
  have := hS.epi_g
  obtain ⟨g, hg⟩ := Injective.factors (a ≫ properCostandardι ι j) S.f
  have ht : ∀ k, ¬ k < j → ∀ f : E j ⟶ E k, ι j ≫ f = 0 → g ≫ f = 0 := by
    intro k hk f hf
    have hz : S.f ≫ g ≫ f = 0 := by
      rw [← Category.assoc, hg, Category.assoc,
        properCostandardι_comp_eq_zero ι j hk f hf, comp_zero]
    obtain ⟨b, hb⟩ := hS.exact.desc' _ hz
    rw [← hb, h k hk b, comp_zero]
  refine ⟨properCostandardLift ι j g ht, ?_⟩
  apply (cancel_mono (properCostandardι ι j)).mp
  rw [Category.assoc, properCostandardLift_ι, hg]

end TauCeti.StratifiedAlgebras
