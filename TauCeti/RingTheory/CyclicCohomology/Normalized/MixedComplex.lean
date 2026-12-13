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

## Main results

* `TauCeti.normalizedHochschildChains.mixedComplex_complex`: its underlying `b`-complex is the
  normalized Hochschild complex extended by zero.
* `TauCeti.normalizedHochschildChains.mixedComplex_B`: its operator `B` in natural degrees is
  Connes' operator.

## References

* J.-L. Loday, *Cyclic Homology*, §2.1 (normalized Hochschild mixed complex).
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

/-- `b` followed by `B`, as a composite in the native complex. -/
lemma d_comp_BFamily_succ (n : ℕ) :
    (chainComplex R A).d (n + 1) n ≫ BFamily R A n (n + 1) =
      (chainComplexXIso R A (n + 1)).hom ≫ ModuleCat.ofHom (B R A n ∘ₗ b R A n) ≫
        (chainComplexXIso R A (n + 1)).inv := by
  rw [BFamily_succ, chainComplex_d_assoc, ModuleCat.ofHom_comp, Category.assoc]

/-- `B` followed by `b`, as a composite in the native complex. -/
lemma BFamily_succ_comp_d (n : ℕ) :
    BFamily R A n (n + 1) ≫ (chainComplex R A).d (n + 1) n =
      (chainComplexXIso R A n).hom ≫ ModuleCat.ofHom (b R A n ∘ₗ B R A n) ≫
        (chainComplexXIso R A n).inv := by
  rw [BFamily_succ, (Iso.eq_comp_inv _).mpr (chainComplex_d R A n), ModuleCat.ofHom_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The relation `b B + B b = 0` between the normalized Hochschild boundary and Connes'
operator, in positive degree `n + 1` of the native complex. -/
lemma d_comp_BFamily_add_BFamily_comp_d (n : ℕ) :
    (chainComplex R A).d (n + 1) n ≫ BFamily R A n (n + 1) +
      BFamily R A (n + 1) (n + 1 + 1) ≫ (chainComplex R A).d (n + 1 + 1) (n + 1) = 0 := by
  simp only [d_comp_BFamily_succ, BFamily_succ_comp_d, ← Preadditive.comp_add,
    ← Preadditive.add_comp, ← ModuleCat.ofHom_add, add_comm (B R A n ∘ₗ b R A n), b_B_add_B_b,
    ModuleCat.ofHom_zero, Limits.zero_comp, Limits.comp_zero]

/-- The relation `b B = 0` from degree `0` of the native complex, where the outgoing Hochschild
boundary vanishes. -/
lemma BFamily_comp_d_zero : BFamily R A 0 1 ≫ (chainComplex R A).d 1 0 = 0 := by
  simp [BFamily_succ_comp_d]

/-- **The normalized Hochschild mixed complex**: normalized Hochschild chains with `b` and
Connes' operator `B`, extended by zero into negative degrees. -/
noncomputable def mixedComplex : MixedComplex (ModuleCat.{_} R) :=
  MixedComplex.extendNat (chainComplex R A) (BFamily R A) (BFamily_of_ne R A) (BFamily_BFamily R A)
    (d_comp_BFamily_add_BFamily_comp_d R A) (BFamily_comp_d_zero R A)

/-- The underlying `b`-complex of the normalized Hochschild mixed complex is the normalized
Hochschild complex extended by zero. -/
@[simp]
lemma mixedComplex_complex :
    (mixedComplex R A).complex =
      (chainComplex R A).extend ComplexShape.embeddingDownNatDownInt :=
  MixedComplex.extendNat_complex ..

open ComplexShape in
/-- In natural degrees, the operator `B` of the normalized Hochschild mixed complex is Connes'
operator. -/
lemma mixedComplex_B (n : ℕ) :
    (mixedComplex R A).B n (n + 1 : ℕ) =
      ((chainComplex R A).extendXIso _ (embeddingDownNatDownInt_f n)).hom ≫
        (chainComplexXIso R A n).hom ≫ ModuleCat.ofHom (B R A n) ≫
        (chainComplexXIso R A (n + 1)).inv ≫
        ((chainComplex R A).extendXIso _ (embeddingDownNatDownInt_f (n + 1))).inv := by
  dsimp only [mixedComplex]
  rw [MixedComplex.extendNat_B_natCast, BFamily_succ, Category.assoc, Category.assoc]

end normalizedHochschildChains

end TauCeti
