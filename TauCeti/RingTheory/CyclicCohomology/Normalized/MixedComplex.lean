/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.Extend
public import TauCeti.RingTheory.CyclicCohomology.Normalized.Chains

/-!
# The normalized Hochschild mixed complex

The normalized Hochschild chains `C_n(A/R)` of an `R`-algebra `A`, with the Hochschild boundary
`b` and Connes' operator `B` (`TauCeti.normalizedHochschildChains.chainComplex`,
`TauCeti.normalizedHochschildChains.B`), form a mixed complex graded by `ℕ`: `b² = 0`, `B² = 0`,
`bB + Bb = 0` in positive degrees and `bB = 0` from degree `0`. Extended by zero into negative
degrees it is a mixed complex graded by `ℤ`,
`TauCeti.normalizedHochschildChains.mixedComplex R A`, whose underlying `b`-complex is the
extension by zero of the normalized Hochschild complex.

## Main definitions

* `TauCeti.normalizedHochschildChains.BFamily`: Connes' operator as the family of maps
  `C_a ⟶ C_b` of `ModuleCat R`, zero unless `b = a + 1`.
* `TauCeti.normalizedHochschildChains.mixedComplex`: the normalized Hochschild mixed complex.
-/

@[expose] public section

open CategoryTheory

namespace TauCeti

namespace normalizedHochschildChains

variable (R A : Type*) [CommRing R] [Ring A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A]

/-- Connes' operator on normalized Hochschild chains as a family of maps
`(chainComplex R A).X a ⟶ (chainComplex R A).X b`, equal to `B` when `b = a + 1` and zero
otherwise. -/
noncomputable def BFamily (a b : ℕ) : (chainComplex R A).X a ⟶ (chainComplex R A).X b :=
  if h : a + 1 = b then
    (chainComplexXIso R A a).hom ≫ ModuleCat.ofHom (B R A a) ≫
      (chainComplexXIso R A (a + 1)).inv ≫ eqToHom (congrArg (chainComplex R A).X h)
  else 0

lemma BFamily_succ (a : ℕ) :
    BFamily R A a (a + 1) =
      (chainComplexXIso R A a).hom ≫ ModuleCat.ofHom (B R A a) ≫
        (chainComplexXIso R A (a + 1)).inv := by
  simp [BFamily]

lemma BFamily_of_ne (a b : ℕ) (h : a + 1 ≠ b) : BFamily R A a b = 0 := by
  simp [BFamily, h]

lemma chainComplex_d_succ (a : ℕ) :
    (chainComplex R A).d (a + 1) a =
      (chainComplexXIso R A (a + 1)).hom ≫ ModuleCat.ofHom (b R A a) ≫
        (chainComplexXIso R A a).inv := by
  rw [← chainComplex_d_assoc, Iso.hom_inv_id, Category.comp_id]

lemma BFamily_BFamily (a b c : ℕ) : BFamily R A a b ≫ BFamily R A b c = 0 := by
  by_cases h₁ : a + 1 = b
  · subst h₁
    by_cases h₂ : a + 1 + 1 = c
    · subst h₂
      simp only [BFamily_succ, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (ModuleCat.ofHom (B R A a)), ← ModuleCat.ofHom_comp, B_B]
      simp
    · rw [BFamily_of_ne R A _ _ h₂, Limits.comp_zero]
  · rw [BFamily_of_ne R A _ _ h₁, Limits.zero_comp]

/-- **The normalized Hochschild mixed complex**: normalized Hochschild chains with `b` and
Connes' operator `B`, extended by zero into negative degrees. -/
noncomputable def mixedComplex : MixedComplex (ModuleCat.{_} R) :=
  MixedComplex.ofNat (chainComplex R A) (BFamily R A) (BFamily_of_ne R A) (BFamily_BFamily R A)
    (fun a ↦ by
      simp only [chainComplex_d_succ, BFamily_succ, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (ModuleCat.ofHom (b R A a)),
        ← Category.assoc (ModuleCat.ofHom (B R A (a + 1))), ← ModuleCat.ofHom_comp,
        ← ModuleCat.ofHom_comp, ← Preadditive.comp_add, ← Preadditive.add_comp,
        ← ModuleCat.ofHom_add, add_comm (B R A a ∘ₗ b R A a), b_B_add_B_b]
      simp)
    (by
      simp only [chainComplex_d_succ, BFamily_succ, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (ModuleCat.ofHom (B R A 0)), ← ModuleCat.ofHom_comp, b_B_zero]
      simp)

/-- The underlying `b`-complex of the normalized Hochschild mixed complex is the normalized
Hochschild complex extended by zero. -/
lemma mixedComplex_complex :
    (mixedComplex R A).complex =
      (chainComplex R A).extend ComplexShape.embeddingDownNatDownInt :=
  rfl

end normalizedHochschildChains

end TauCeti
