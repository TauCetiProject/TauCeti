/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GradedMonoid
public import Mathlib.RingTheory.PicardGroup
import TauCeti.RingTheory.GradedAlgebra.MulEquiv

/-!
# Invertible pieces of a graded algebra

Let `A` be an algebra over `R`, graded by a group `G`, with `R` as its piece of degree zero. If
`1 = ∑ j, e j * f j` for finitely many `e j` of degree `g` and `f j` of degree `-g`, then the piece
of degree `g` is an invertible `R`-module. In particular, it is finite and projective. It need not
be free: the finite sum replaces a single unit of degree `g`.

## Main results

* `TauCeti.invertible_graded_of_sum_mul_eq_one`: the piece of degree `g` is an invertible module.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  Theorem 2.
-/

public section

namespace TauCeti

/-- Let `𝒜` be a grading of an `R`-algebra `A` by a group, such that `algebraMap R A` is injective
and `𝒜 0` is contained in the image of `R`. If `∑ j, e j * f j = 1` for elements `e j` of degree `g`
and `f j` of degree `-g`, then `𝒜 g` is an invertible `R`-module. -/
theorem invertible_graded_of_sum_mul_eq_one {R A G : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [AddGroup G] (𝒜 : G → Submodule R A) [SetLike.GradedMonoid 𝒜]
    (hinj : Function.Injective (algebraMap R A)) (h₀ : 𝒜 0 ≤ 1) {κ : Type*} [Fintype κ] {g : G}
    {e : κ → 𝒜 g} {f : κ → 𝒜 (-g)} (hef : ∑ j, (e j : A) * f j = 1) :
    Module.Invertible R (𝒜 g) := by
  have h : 𝒜 (g + -g) = LinearMap.range (Algebra.linearMap R A) := by
    rw [add_neg_cancel, ← Submodule.one_eq_range]
    exact le_antisymm h₀ (Submodule.one_le.2 SetLike.GradedOne.one_mem)
  exact .left <| gradedTensorEquivMul 𝒜 h₀ hef (-g) ≪≫ₗ .ofEq _ _ h ≪≫ₗ
    (LinearEquiv.ofInjective (Algebra.linearMap R A) hinj).symm

end TauCeti
