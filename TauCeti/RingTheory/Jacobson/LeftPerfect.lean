/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Jacobson.Semilocal
public import TauCeti.RingTheory.Jacobson.TNilpotent

/-!
# Left perfect rings

A ring `A` is **left perfect** (`TauCeti.IsLeftPerfectRing A`) when it is semilocal, that is when
`A ⧸ Ring.jacobson A` is a semisimple ring, and its Jacobson radical is left T-nilpotent: every
sequence `a₀, a₁, …` of elements of the radical has a vanishing product `a₀ ⋯ aₙ₋₁`
(`TauCeti.IsLeftTNilpotent`). By Bass's Theorem P these are exactly the rings over which every left
module has a projective cover. A ring `A` is *right perfect* when `Aᵐᵒᵖ` is left perfect.

A left perfect ring is the one-object case of a left perfect preadditive category: `A` is left
perfect exactly when `SingleObj Aᵐᵒᵖ` is (`TauCeti.isLeftPerfectCategory_singleObj_iff`), and the
general properties of left perfect rings, for instance that semiprimary rings are left perfect
(`TauCeti.IsLeftPerfectRing.of_isSemiprimaryRing`), are deduced from the categorical statements in
`TauCeti.CategoryTheory.Preadditive.LeftPerfect`.

## Main definitions

* `TauCeti.IsLeftPerfectRing A`: `A` is semilocal and its Jacobson radical is left T-nilpotent.

## References

* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), 466–488, the definition of left T-nilpotence on p. 466 and
  Theorem P, (1) ⇔ (2).
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics 131,
  Springer, 2001, Definitions (23.13) and (23.18).
-/

public section

namespace TauCeti

/-- A ring is **left perfect** if it is semilocal and its Jacobson radical is left T-nilpotent:
every sequence `a₀, a₁, …` in the radical has a vanishing product `a₀ ⋯ aₙ₋₁`. -/
class IsLeftPerfectRing (A : Type*) [Ring A] : Prop extends IsSemilocalRing A where
  /-- The Jacobson radical of a left perfect ring is left T-nilpotent. -/
  isLeftTNilpotent : IsLeftTNilpotent (Ring.jacobson A : Set A)

end TauCeti
