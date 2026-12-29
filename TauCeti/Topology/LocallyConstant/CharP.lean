/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Characteristic, reducedness and perfectness of rings of locally constant functions

For a topological space `X` and a ring `R`, the ring `LC(X, R)` of locally constant functions
`X → R` inherits the characteristic of `R` when `X` is nonempty, and is reduced or perfect whenever
`R` is. The instances are stated for the weakest structure on `R` in which each property makes
sense.

## Main results

* `LocallyConstant.charP`: `LC(X, R)` inherits the characteristic of `R` when `X` is nonempty.
* `LocallyConstant.isReduced` and `LocallyConstant.perfectRing`: `LC(X, R)` inherits reducedness
  and perfectness of `R` for every `X`.
-/

public section

namespace LocallyConstant

variable {X : Type*} [TopologicalSpace X] {R : Type*}

/-- On a nonempty space, `LC(X, R)` has the characteristic of `R`: a natural number is zero in
`LC(X, R)` exactly when it is zero in `R`. -/
instance charP [AddMonoidWithOne R] (p : ℕ) [CharP R p] [Nonempty X] :
    CharP (LocallyConstant X R) p where
  cast_eq_zero_iff n := by
    simp [LocallyConstant.ext_iff, CharP.cast_eq_zero_iff R p]

/-- If `R` is reduced, so is `LC(X, R)`: powers are computed pointwise. -/
instance isReduced [Zero R] [Pow R ℕ] [IsReduced R] : IsReduced (LocallyConstant X R) where
  eq_zero f := fun ⟨n, hn⟩ ↦ LocallyConstant.ext fun x ↦
    IsReduced.eq_zero (f x) ⟨n, by simpa using DFunLike.congr_fun hn x⟩

/-- If `R` is perfect, so is `LC(X, R)`: the `p`-th power map acts pointwise. This holds for empty
`X` too, where `LC(X, R)` is zero. -/
instance perfectRing (p : ℕ) [Pow R ℕ] [PerfectRing R p] :
    PerfectRing (LocallyConstant X R) p where
  bijective_frobenius := by
    have hR := PerfectRing.bijective_frobenius (R := R) (p := p)
    refine ⟨fun f g h ↦ LocallyConstant.ext fun x ↦ hR.injective ?_, fun g ↦
      ⟨g.map (Equiv.ofBijective _ hR).symm, LocallyConstant.ext fun x ↦ ?_⟩⟩
    · simpa using DFunLike.congr_fun h x
    · simpa using Equiv.ofBijective_apply_symm_apply _ hR (g x)

end LocallyConstant
