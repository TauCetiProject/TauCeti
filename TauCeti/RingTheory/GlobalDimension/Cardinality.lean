/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Aleph
public import TauCeti.RingTheory.GlobalDimension.Weak

import Mathlib.Algebra.Ring.Shrink
import Mathlib.SetTheory.Ordinal.Univ
import TauCeti.CategoryTheory.Preadditive.ModCat.GlobalDimension.Basic
import TauCeti.CategoryTheory.Preadditive.ModCat.GlobalDimension.Cardinality
import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj.Basic
import TauCeti.CategoryTheory.SingleObj
import TauCeti.SetTheory.Cardinal.Aleph

/-!
# Global dimension bounds from the cardinality of a ring

Let `A : Type u` be a ring of cardinality at most `ℵₙ`, and let `v` be any universe for its modules.
Since `n` is finite, `#A ≤ ℵₙ` already implies `Small.{v} A`. Applying the categorical bounds for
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
Sharpness is known from the literature and is not proved here. Pierce's free Boolean ring on `ℵₙ`
generators has weak global dimension `0` and global dimension `n + 1`, and Jategaonkar's principal
left ideal domains of cardinality `ℵₙ` have left global dimension `1` and right global dimension
`n + 2` (Theorem 4.10).

## References

* B. L. Osofsky, *Upper bounds on homological dimensions*, Nagoya Math. J. 32 (1968), 315–322,
  Corollary 1.6, p. 320, and Theorem 2.3, pp. 320–321.
* A. V. Jategaonkar, *A counter-example in ring theory and homological algebra*, J. Algebra 12
  (1969), 418–440, Theorems 4.8 and 4.10, pp. 438–439.
* R. S. Pierce, *The global dimension of Boolean rings*, J. Algebra 7 (1967), 91–99,
  Corollary 5.2, p. 97.
-/

public section

universe v u

open CategoryTheory Cardinal MulOpposite

namespace TauCeti

/-- **Osofsky's bound comparing global and weak global dimension of a ring.** If `#A ≤ ℵₙ`, then
`globalDimension A ≤ weakGlobalDimension A + (n + 1)`. -/
theorem globalDimension_le_weakGlobalDimension_add_of_mk_le_aleph (A : Type u) [Ring A]
    [Small.{v} A] {n : ℕ} (hA : #A ≤ Cardinal.aleph.{u} n) :
    globalDimension.{v} A ≤ weakGlobalDimension.{v} A + (n + 1 : ℕ) := by
  let S := Shrink.{v} A
  let eM : ModuleCat.{v} A ≌ ModuleCat.{v} S :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv (Shrink.ringEquiv.{v} A)
  have hArrow : #(Arrow (SingleObj Sᵐᵒᵖ)) ≤ Cardinal.aleph.{v} n := by
    rw [Cardinal.mk_congr ((SingleObj.arrowEquiv Sᵐᵒᵖ).trans MulOpposite.opEquiv.symm)]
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
