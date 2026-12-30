/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Aleph
public import TauCeti.RingTheory.GlobalDimension.Weak

import Mathlib.Algebra.Ring.Shrink
import TauCeti.CategoryTheory.Preadditive.ModCat.GlobalDimension.Basic
import TauCeti.CategoryTheory.Preadditive.ModCat.GlobalDimension.Cardinality
import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj.Basic

/-!
# Global dimension bounds from the cardinality of a ring

Let `A` be a ring of cardinality at most `ℵₙ` (in any module universe `v`). Since `n` is finite,
`#A ≤ ℵₙ` already implies `Small.{v} A`. Applying the categorical cardinality bounds for
`ModCat (SingleObj Aᵐᵒᵖ)`
(`TauCeti.ModCat.globalDimension_le_weakGlobalDimension_add_of_mk_arrow_le_aleph`) to a `v`-small
copy of `A` yields Osofsky's cardinality estimate:

* `TauCeti.globalDimension_le_weakGlobalDimension_add_of_mk_le_aleph`:
  `globalDimension A ≤ weakGlobalDimension A + (n + 1)` (with `[Small.{v} A]` needed to state
  `weakGlobalDimension A`).
* `TauCeti.globalDimension_le_globalDimension_mulOpposite_add_of_mk_le_aleph`:
  `globalDimension A ≤ globalDimension Aᵐᵒᵖ + (n + 1)`.
* `TauCeti.globalDimension_mulOpposite_le_globalDimension_add_of_mk_le_aleph`:
  `globalDimension Aᵐᵒᵖ ≤ globalDimension A + (n + 1)`.

For countable rings (`n = 0`), the left and right global dimensions differ by at most `1`.
Over a ring of cardinality `ℵₙ`, the bounds are sharp: Pierce's free Boolean ring on `ℵₙ`
generators has weak global dimension `0` and global dimension `n + 1`, and Jategaonkar's principal
left ideal domains of cardinality `ℵₙ` have left global dimension `1` and right global dimension
`n + 2`.

## References

* B. L. Osofsky, *Upper bounds on homological dimensions*, Nagoya Math. J. 32 (1968), 315–322,
  Corollary 1.6, p. 320, and Theorem 2.3, pp. 320–321.
* A. V. Jategaonkar, *A counter-example in ring theory and homological algebra*, J. Algebra 12
  (1969), 418–440, Theorem 4.8, p. 438.
-/

public section

universe v u

open CategoryTheory Cardinal MulOpposite

namespace TauCeti

/-- For a ring `S`, the arrows of `SingleObj Sᵐᵒᵖ` are in bijection with `S`. -/
private def arrowSingleObjEquiv (S : Type v) [Ring S] : Arrow (SingleObj Sᵐᵒᵖ) ≃ S where
  toFun α := MulOpposite.unop (α.hom : Sᵐᵒᵖ)
  invFun s := Arrow.mk (X := SingleObj.star Sᵐᵒᵖ) (Y := SingleObj.star Sᵐᵒᵖ) (op s)
  left_inv α := by
    cases α with | mk l r hom =>
    cases l; cases r; rfl
  right_inv _ := rfl

/-- Any type of cardinality at most `ℵₙ` (for finite `n`) is `v`-small in every universe `v`. -/
private theorem small_of_mk_le_aleph {α : Type u} {n : ℕ}
    (hα : #α ≤ Cardinal.aleph.{u} n) : Small.{v} α := by
  have h : Cardinal.lift.{v, u} #α ≤ Cardinal.lift.{u, v} #(Cardinal.aleph.{v} n).out := by
    rw [Cardinal.mk_out, Cardinal.lift_aleph, Ordinal.lift_natCast]
    have h' : Cardinal.lift.{v, u} #α ≤ Cardinal.lift.{v, u} (Cardinal.aleph.{u} n) :=
      Cardinal.lift_le.2 hα
    rwa [Cardinal.lift_aleph, Ordinal.lift_natCast] at h'
  obtain ⟨f⟩ := Cardinal.lift_mk_le'.1 h
  exact small_of_injective f.injective

/-- If `A` is small in `v` and `#A ≤ ℵₙ`, then the shrunk copy `Shrink.{v} A` has cardinality at
most `ℵₙ` (in `v`). -/
private theorem mk_shrink_le_aleph (A : Type u) [Small.{v} A] {n : ℕ}
    (hA : #A ≤ Cardinal.aleph.{u} n) :
    #(Shrink.{v} A) ≤ Cardinal.aleph.{v} n := by
  have hlift : Cardinal.lift.{u, v} #(Shrink.{v} A) ≤
      Cardinal.lift.{u, v} (Cardinal.aleph.{v} n) := by
    have h1 := Cardinal.lift_mk_le_lift_mk_of_injective (equivShrink.{v} A).symm.injective
    have h2 : Cardinal.lift.{v, u} #A ≤ Cardinal.lift.{v, u} (Cardinal.aleph.{u} n) :=
      Cardinal.lift_le.2 hA
    rw [Cardinal.lift_aleph, Ordinal.lift_natCast] at h2 ⊢
    exact h1.trans h2
  exact Cardinal.lift_le.1 hlift

/-- **Osofsky's bound comparing global and weak global dimension of a ring.** If `#A ≤ ℵₙ`, then
`globalDimension A ≤ weakGlobalDimension A + (n + 1)`. -/
theorem globalDimension_le_weakGlobalDimension_add_of_mk_le_aleph (A : Type u) [Ring A]
    [Small.{v} A] {n : ℕ} (hA : #A ≤ Cardinal.aleph.{u} n) :
    globalDimension.{v} A ≤ weakGlobalDimension.{v} A + (n + 1 : ℕ) := by
  let S := Shrink.{v} A
  let eM : ModuleCat.{v} A ≌ ModuleCat.{v} S :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv (Shrink.ringEquiv.{v} A)
  have hArrow : #(Arrow (SingleObj Sᵐᵒᵖ)) ≤ Cardinal.aleph.{v} n := by
    rw [Cardinal.mk_congr (arrowSingleObjEquiv S)]
    exact mk_shrink_le_aleph A hA
  have hgd : globalDimension.{v} A = Abelian.globalDimension (ModCat.{v} (SingleObj Sᵐᵒᵖ)) :=
    eM.globalDimension_eq.trans (globalDimension_moduleCat_eq_singleObj S)
  have hwg : weakGlobalDimension.{v} A = ModCat.weakGlobalDimension (SingleObj Sᵐᵒᵖ) :=
    weakGlobalDimension_eq_of_equivalence (eM.trans (moduleCatEquivModCat S))
  rw [hgd, hwg]
  exact ModCat.globalDimension_le_weakGlobalDimension_add_of_mk_arrow_le_aleph hArrow

/-- **Osofsky's bound comparing left and right global dimension** (Osofsky 1968, Corollary 1.6;
Jategaonkar 1969, Theorem 4.8). If `#A ≤ ℵₙ`, then
`globalDimension A ≤ globalDimension Aᵐᵒᵖ + (n + 1)`. -/
theorem globalDimension_le_globalDimension_mulOpposite_add_of_mk_le_aleph (A : Type u) [Ring A]
    {n : ℕ} (hA : #A ≤ Cardinal.aleph.{u} n) :
    globalDimension.{v} A ≤ globalDimension.{v} Aᵐᵒᵖ + (n + 1 : ℕ) := by
  have : Small.{v} A := small_of_mk_le_aleph hA
  refine (globalDimension_le_weakGlobalDimension_add_of_mk_le_aleph A hA).trans ?_
  rw [← weakGlobalDimension_mulOpposite]
  gcongr
  exact weakGlobalDimension_le_globalDimension Aᵐᵒᵖ

/-- **Symmetric cardinality bound**: if `#A ≤ ℵₙ`, then
`globalDimension Aᵐᵒᵖ ≤ globalDimension A + (n + 1)`. -/
theorem globalDimension_mulOpposite_le_globalDimension_add_of_mk_le_aleph (A : Type u) [Ring A]
    {n : ℕ} (hA : #A ≤ Cardinal.aleph.{u} n) :
    globalDimension.{v} Aᵐᵒᵖ ≤ globalDimension.{v} A + (n + 1 : ℕ) := by
  have : Small.{v} A := small_of_mk_le_aleph hA
  have hAop : #Aᵐᵒᵖ ≤ Cardinal.aleph.{u} n := by
    rw [Cardinal.mk_congr opEquiv.symm]
    exact hA
  refine (globalDimension_le_weakGlobalDimension_add_of_mk_le_aleph Aᵐᵒᵖ hAop).trans ?_
  rw [weakGlobalDimension_mulOpposite]
  gcongr
  exact weakGlobalDimension_le_globalDimension A

end TauCeti
