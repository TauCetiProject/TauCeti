/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

/-!
# Invariants of `GL_m(A)` representations under transvections and diagonal translates

For any representation `ρ` of `GL m A` over a commutative ring `R`, if `z` is fixed by a subgroup
`H ≤ GL m A` and conjugation by `GeneralLinearGroup.diagonal t` carries a transvection
`transvectionUnit h c` into `H`,
then `transvectionUnit h c` fixes `ρ (GeneralLinearGroup.diagonal t) z`
(`Representation.apply_transvectionUnit_diagGL_of_mem_invariants`).

## Main results

* `Representation.apply_transvectionUnit_diagGL_of_mem_invariants`: transvection invariance of a
  diagonal translate of an `H`-invariant vector.
-/

public section

open Matrix

namespace Representation

/-- If `z` is fixed by a subgroup `H ≤ GL m A` and `GeneralLinearGroup.diagonal t` conjugates
`transvectionUnit h c`
into `H`, then `transvectionUnit h c` fixes `ρ (GeneralLinearGroup.diagonal t) z`. -/
theorem apply_transvectionUnit_diagGL_of_mem_invariants {R A V m : Type*} [CommRing R] [Ring A]
    [AddCommGroup V] [Module R V] [Fintype m] [DecidableEq m] {ρ : Representation R (GL m A) V}
    {H : Subgroup (GL m A)} {i j : m} (h : i ≠ j) {c : A} {t : m → Aˣ} {z : V}
    (hz : z ∈ invariants (ρ.comp H.subtype))
    (hmem : TauCeti.transvectionUnit h ((((t i)⁻¹ : Aˣ) : A) * c * (t j : A)) ∈ H) :
    ρ (TauCeti.transvectionUnit h c) (ρ (GeneralLinearGroup.diagonal t) z) =
        ρ (GeneralLinearGroup.diagonal t) z := by
  rw [← mul_apply_eq_comp, ← map_mul, TauCeti.transvectionUnit_mul_diagGL, map_mul,
    mul_apply_eq_comp]
  exact congrArg (ρ (GeneralLinearGroup.diagonal t)) (hz ⟨_, hmem⟩)

end Representation
