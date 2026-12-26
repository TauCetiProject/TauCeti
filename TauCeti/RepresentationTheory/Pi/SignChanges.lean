/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Pi.External
import TauCeti.Algebra.CharP.Two
import TauCeti.Algebra.Ring.Int.Units

/-!
# Sign changes of the coordinates

Let `K` be a commutative ring. The group `σ → ℤˣ` acts on `K^σ` by changing the signs of the
coordinates, `(ε • v) i = ε i • v i`. This representation is the external product
(`Representation.externalPi`) of copies of the action of `ℤˣ` on `K`, one for each `i : σ`.

In characteristic two `-1 = 1` in `K`, so the sign changes act trivially. This is the case left out
by results on sign changes that need `2 ≠ 0` in `K`. For instance, if `σ` is finite and `K` is a
domain with `2 ≠ 0`, the invariant polynomial functions on `K^σ` are the polynomials in the squares
of the coordinates, while in characteristic two every polynomial function is invariant.

## Main results

* `Representation.signChanges_eq_trivial`: in characteristic two the sign changes of the coordinates
  are the trivial representation.
-/

public section

namespace Representation

variable {K σ : Type*} [CommRing K]

/-- In characteristic two the sign changes of the coordinates of `K^σ` act trivially. -/
theorem signChanges_eq_trivial [CharP K 2] :
    (externalPi fun _ : σ ↦ ofDistribMulAction K ℤˣ K) = trivial K (σ → ℤˣ) (σ → K) := by
  ext ε v i
  simp [Int.units_smul_eq_cast_mul]

end Representation
