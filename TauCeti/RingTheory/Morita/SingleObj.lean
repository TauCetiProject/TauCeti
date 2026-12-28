/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Morita.Basic
public import TauCeti.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj.Basic

/-!
# Morita equivalence of algebras through one-object categories

Two algebras `A` and `B` over a commutative ring `R` are Morita equivalent (Mathlib's
`IsMoritaEquivalent`) exactly when the module categories of the one-object categories
`SingleObj Aᵐᵒᵖ` and `SingleObj Bᵐᵒᵖ` are `R`-linearly equivalent
(`TauCeti.isMoritaEquivalent_iff_exists_linear_modCatEquivalence`). This transports Morita
theorems for preadditive categories to rings, through the `R`-linear equivalence
`TauCeti.moduleCatEquivModCat`.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

open scoped TauCeti.ModCat ModuleCat.Algebra in
/-- Two algebras are Morita equivalent exactly when the module categories of their one-object
categories are `R`-linearly equivalent. -/
theorem isMoritaEquivalent_iff_exists_linear_modCatEquivalence (R : Type*) [CommRing R]
    (A : Type u) [Ring A] (B : Type u) [Ring B] [Algebra R A] [Algebra R B] :
    IsMoritaEquivalent R A B ↔
      ∃ e : ModCat.{u} (SingleObj Aᵐᵒᵖ) ≌ ModCat.{u} (SingleObj Bᵐᵒᵖ), e.functor.Linear R := by
  rw [← (moduleCatEquivModCat A).exists_linear_congr R (moduleCatEquivModCat B)]
  exact ⟨fun ⟨⟨m⟩⟩ ↦ ⟨m.eqv, m.linear⟩, fun ⟨e, _⟩ ↦ ⟨⟨⟨e, inferInstance⟩⟩⟩⟩

end TauCeti
