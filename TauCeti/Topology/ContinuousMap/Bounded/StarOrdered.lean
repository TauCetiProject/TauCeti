/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Topology.ContinuousMap.Bounded.Star

/-!
# The pointwise order on bounded continuous complex functions

Mathlib orders `X →ᵇ β` pointwise when `β` is a normed lattice, which excludes `β = ℂ`. This file
puts the pointwise order on `X →ᵇ ℂ` and shows that it makes `X →ᵇ ℂ` a star-ordered ring: a
function with nonnegative values is `star s * s` for its pointwise square root `s`. So results on
positive functionals on C⋆-algebras, such as the GNS construction, apply to `X →ᵇ ℂ`.

Like the order on `ℂ` from which they come, the instances are scoped to the namespace
`ComplexOrder`: use `open scoped ComplexOrder` to activate them.

## Main definitions

* `BoundedContinuousFunction.complexPartialOrder`: the pointwise order on `X →ᵇ ℂ`.

## Main results

* `BoundedContinuousFunction.complex_le_def`: `f ≤ g` means `f x ≤ g x` for all `x`.
* `BoundedContinuousFunction.complexStarOrderedRing`: `X →ᵇ ℂ` is a star-ordered ring.
-/

public section

open scoped BoundedContinuousFunction ComplexOrder

namespace BoundedContinuousFunction

variable {X : Type*} [TopologicalSpace X]

/-- The pointwise order on the bounded continuous functions `X →ᵇ ℂ`, for the order `ComplexOrder`
on `ℂ`. It is an instance in the scope `ComplexOrder`. -/
@[instance_reducible]
def complexPartialOrder : PartialOrder (X →ᵇ ℂ) :=
  PartialOrder.lift (fun f ↦ ⇑f) DFunLike.coe_injective

scoped[ComplexOrder] attribute [instance] BoundedContinuousFunction.complexPartialOrder

/-- The order on `X →ᵇ ℂ` is pointwise. -/
theorem complex_le_def {f g : X →ᵇ ℂ} : f ≤ g ↔ ∀ x, f x ≤ g x :=
  Iff.rfl

/-- With the pointwise order, `X →ᵇ ℂ` is a star-ordered ring. It is an instance in the scope
`ComplexOrder`. -/
theorem complexStarOrderedRing : StarOrderedRing (X →ᵇ ℂ) := by
  refine .of_le_iff fun f g ↦ ⟨fun h ↦ ?_, ?_⟩
  · -- The square root of `g - f` is continuous, and bounded by the square root of `‖g - f‖`.
    refine ⟨.ofNormedAddCommGroup (fun x ↦ (√((g - f) x).re : ℂ)) (by fun_prop) √‖g - f‖
      fun x ↦ ?_, ext fun x ↦ ?_⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((Complex.re_le_norm _).trans ((g - f).norm_coe_le_norm x))
    · have hx : 0 ≤ g x - f x := sub_nonneg.2 (complex_le_def.1 h x)
      have hsq : (√(g x - f x).re : ℂ) * √(g x - f x).re = g x - f x := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Complex.nonneg_iff.1 hx).1]
        exact (Complex.eq_re_of_ofReal_le hx).symm
      simp [-Complex.sub_re, hsq]
  · rintro ⟨s, rfl⟩
    exact complex_le_def.2 fun x ↦ le_add_of_nonneg_right (star_mul_self_nonneg (s x))

scoped[ComplexOrder] attribute [instance] BoundedContinuousFunction.complexStarOrderedRing

end BoundedContinuousFunction
