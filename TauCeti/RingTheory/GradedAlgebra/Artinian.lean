/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.RingTheory.Artinian.Ring

/-!
# The degree-zero part of a graded algebra over an Artinian ring

If the degree-zero part of a graded algebra is a finite module over an Artinian commutative
coefficient ring, then it is an Artinian ring. The algebra itself need not be finite over the
coefficients, nor Artinian.

## Main results

* `SetLike.GradeZero.isArtinianRing`: a degree-zero part finite over an Artinian commutative ring
  is Artinian.
-/

public section

/-- The degree-zero part of a graded algebra over an Artinian commutative ring is Artinian if it
is a finite module over that ring. -/
theorem SetLike.GradeZero.isArtinianRing {ι k A : Type*} [AddMonoid ι] [CommRing k]
    [IsArtinianRing k] [Ring A] [Algebra k A] (𝒜 : ι → Submodule k A) [SetLike.GradedMonoid 𝒜]
    [Module.Finite k (𝒜 0)] : IsArtinianRing (𝒜 0) :=
  have : Module.Finite k (SetLike.GradeZero.subalgebra 𝒜) := ‹Module.Finite k (𝒜 0)›
  IsArtinianRing.of_finite k (SetLike.GradeZero.subalgebra 𝒜)
