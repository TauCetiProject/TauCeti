/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.Topology.LocallyConstant.Algebra

import Mathlib.Algebra.CharP.Algebra

/-!
# Characteristic and perfectness of rings of locally constant functions

For a topological space `X` and a ring `R`, the ring `LC(X, R)` of locally constant functions
`X → R` inherits the characteristic of `R` when `X` is nonempty, and is perfect whenever `R` is.
Over an empty space it is the zero ring.

## Main results

* `LocallyConstant.charP` and `LocallyConstant.perfectRing`: `LC(X, R)` inherits the
  characteristic of `R` when `X` is nonempty, and perfectness of `R` for every `X`.
* `LocallyConstant.subsingleton`: `LC(X, R)` has one element when `X` is empty.
-/

public section

namespace LocallyConstant

variable {X : Type*} [TopologicalSpace X] {R : Type*}

/-- Over an empty space there is only one locally constant function. -/
instance subsingleton [IsEmpty X] : Subsingleton (LocallyConstant X R) :=
  ⟨fun _ _ ↦ LocallyConstant.ext isEmptyElim⟩

/-- On a nonempty space, `LC(X, R)` has the characteristic of `R`: the constant functions embed
`R`. -/
instance charP [NonAssocSemiring R] (p : ℕ) [CharP R p] [Nonempty X] :
    CharP (LocallyConstant X R) p :=
  charP_of_injective_ringHom (f := constRingHom) (fun a b hab ↦ by
    simpa using DFunLike.congr_fun hab (Classical.arbitrary X)) p

/-- If `R` is perfect, so is `LC(X, R)`: the `p`-th power map acts pointwise. This holds for empty
`X` too, where `LC(X, R)` is zero. -/
instance perfectRing (p : ℕ) [Monoid R] [PerfectRing R p] :
    PerfectRing (LocallyConstant X R) p where
  bijective_frobenius := by
    have hR := PerfectRing.bijective_frobenius (R := R) (p := p)
    refine ⟨fun f g h ↦ LocallyConstant.ext fun x ↦ hR.injective ?_, fun g ↦
      ⟨g.map (Equiv.ofBijective _ hR).symm, LocallyConstant.ext fun x ↦ ?_⟩⟩
    · simpa using DFunLike.congr_fun h x
    · simpa using Equiv.ofBijective_apply_symm_apply _ hR (g x)

end LocallyConstant
