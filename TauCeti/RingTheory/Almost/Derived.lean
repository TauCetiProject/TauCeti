/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Almost.SerreClass
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# Tor and Ext of almost zero modules

For a basic setup `S` over `V` and an almost zero `V`-module `M`, the modules `Tor_n(M, N)`,
`Ext^n(M, N)` and `Ext^n(N, M)` are almost zero, for every `n` and every `V`-module `N`.

## Main results

* `TauCeti.Almost.BasicSetup.IsAlmostZero.tor`
* `TauCeti.Almost.BasicSetup.IsAlmostZero.ext_left`
* `TauCeti.Almost.BasicSetup.IsAlmostZero.ext_right`

## References

* O. Gabber, L. Ramero, *Almost ring theory*, §2.
-/

public section

open CategoryTheory MonoidalCategory Abelian

universe w v u

namespace TauCeti.Almost.BasicSetup.IsAlmostZero

variable {V : Type u} [CommRing V] {S : BasicSetup V}

section Tor

/-- `Tor_n(M, N)` is almost zero if `M` is almost zero. -/
theorem tor {M : ModuleCat.{u} V} (h : S.IsAlmostZero M) (N : ModuleCat.{u} V) (n : ℕ) :
    S.IsAlmostZero (((Tor (ModuleCat.{u} V) n).obj M).obj N) := by
  rw [← S.almostZero_iff]
  let P := projectiveResolution N
  refine S.almostZero.prop_of_iso (P.isoLeftDerivedObj ((tensoringLeft _).obj M) n).symm ?_
  refine S.almostZero.prop_of_epi (HomologicalComplex.homologyπ _ n) ?_
  refine S.almostZero.prop_of_mono (HomologicalComplex.iCycles _ n) ?_
  refine (S.almostZero_iff _).2 (isAlmostZero_iff.2 fun ε hε x ↦ ?_)
  have h0 : ε • 𝟙 M = 0 := by
    ext m
    exact h.smul_eq_zero hε m
  have h1 : ε • 𝟙 (M ⊗ P.complex.X n) = 0 := by
    rw [← id_whiskerRight, ← MonoidalLinear.smul_whiskerRight, h0,
      MonoidalPreadditive.zero_whiskerRight]
  exact ConcreteCategory.congr_hom h1 x

end Tor

section Ext

variable [HasExt.{w} (ModuleCat.{v} V)] {M : ModuleCat.{v} V}

/-- `Ext^n(M, N)` is almost zero if `M` is almost zero. -/
theorem ext_left (h : S.IsAlmostZero M) (N : ModuleCat.{v} V) (n : ℕ) :
    S.IsAlmostZero (Ext M N n) := by
  refine isAlmostZero_iff.2 fun ε hε α ↦ ?_
  have h0 : ε • 𝟙 M = 0 := by
    ext m
    exact h.smul_eq_zero hε m
  rw [← Ext.mk₀_id_comp α, ← Ext.smul_comp, ← Ext.mk₀_smul, h0, Ext.mk₀_zero, Ext.zero_comp]

/-- `Ext^n(N, M)` is almost zero if `M` is almost zero. -/
theorem ext_right (h : S.IsAlmostZero M) (N : ModuleCat.{v} V) (n : ℕ) :
    S.IsAlmostZero (Ext N M n) := by
  refine isAlmostZero_iff.2 fun ε hε α ↦ ?_
  have h0 : ε • 𝟙 M = 0 := by
    ext m
    exact h.smul_eq_zero hε m
  rw [← Ext.comp_mk₀_id α, ← Ext.comp_smul, ← Ext.mk₀_smul, h0, Ext.mk₀_zero, Ext.comp_zero]

end Ext

end TauCeti.Almost.BasicSetup.IsAlmostZero
