/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Monoidal.Tor
public import TauCeti.RingTheory.Almost.SerreClass

import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.CategoryTheory.Abelian.LeftDerived

/-!
# Tor and Ext of almost zero modules

For a basic setup `S` over `V` and an almost zero `V`-module `M`, the modules `Tor_n(M, N)`,
`Ext^n(M, N)` and `Ext^n(N, M)` are almost zero, for every `n` and every `V`-module `N`.

## Main results

* `TauCeti.Almost.BasicSetup.IsAlmostZero.tor`
* `TauCeti.Almost.BasicSetup.IsAlmostZero.ext_of_domain`
* `TauCeti.Almost.BasicSetup.IsAlmostZero.ext_of_codomain`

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
  refine S.almostZero.prop_leftDerived_obj ((tensoringLeft _).obj M) (fun Y _ ↦ ?_) N n
  exact (S.almostZero_iff _).2
    (((TensorProduct.comm V Y M).isAlmostZero_iff S).1 (h.tensorProduct Y))

end Tor

section Ext

variable [HasExt.{w} (ModuleCat.{v} V)] {M : ModuleCat.{v} V}

/-- `Ext^n(M, N)` is almost zero if `M` is almost zero. -/
theorem ext_of_domain (h : S.IsAlmostZero M) (N : ModuleCat.{v} V) (n : ℕ) :
    S.IsAlmostZero (Ext M N n) :=
  isAlmostZero_iff.2 fun _ hε α ↦
    Ext.smul_eq_zero_of_mem_annihilator_left (isAlmostZero_iff_le_annihilator.1 h hε) α

/-- `Ext^n(N, M)` is almost zero if `M` is almost zero. -/
theorem ext_of_codomain (h : S.IsAlmostZero M) (N : ModuleCat.{v} V) (n : ℕ) :
    S.IsAlmostZero (Ext N M n) :=
  isAlmostZero_iff.2 fun _ hε α ↦
    Ext.smul_eq_zero_of_mem_annihilator_right (isAlmostZero_iff_le_annihilator.1 h hε) α

end Ext

end TauCeti.Almost.BasicSetup.IsAlmostZero
