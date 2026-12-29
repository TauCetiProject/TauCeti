/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Subalgebra.Center.DividedCommutator
public import TauCeti.RingTheory.Poisson.Basic

/-!
# The Poisson bracket on the center of a specialization

Let `π : A → B` be a surjective homomorphism of associative algebras whose kernel consists of
multiples of a central regular element `h`. Dividing commutators of lifts by `h` defines a bracket
on the center of `B`, `AlgHom.centerDividedCommutator`. It is alternating and satisfies the Leibniz
rule and the Jacobi identity, so the center of `B` is a Poisson algebra. This file bundles it as a
`TauCeti.PoissonBracket`, which gives access to the cotangent Lie–Rinehart algebra of the center.

## Main definitions

* `AlgHom.centerPoissonBracket`: the Poisson bracket `{π x, π y} = π ((x * y - y * x) / h)`.

## References

* T. Hayashi, *Sugawara operators and Kac–Kazhdan conjecture*, Invent. Math. 94 (1988), 13–52, for
  this bracket on the center at the critical level.
-/

public section

namespace AlgHom

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  (π : A →ₐ[R] B) (h : A) (hπ : Function.Surjective π) (hcentral : h ∈ Subalgebra.center R A)
  (hregular : IsLeftRegular h) (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)

/-- **The Poisson bracket on the center of a specialization**, given by the commutator of lifts
divided by the parameter `h`. -/
noncomputable def centerPoissonBracket : TauCeti.PoissonBracket R (Subalgebra.center R B) :=
  .ofBilinear (centerDividedCommutator π h hπ hcentral hregular hkernel)
    (centerDividedCommutator_self π h hπ hcentral hregular hkernel)
    (fun a b c ↦ by
      rw [centerDividedCommutator_mul_right, mul_comm _ c])
    fun a b c ↦ by
      let β := centerDividedCommutator π h hπ hcentral hregular hkernel
      have hs (x y) : β x y = -β y x :=
        centerDividedCommutator_swap π h hπ hcentral hregular hkernel x y
      have hj : β (β a b) c + β (β b c) a + β (β c a) b = 0 :=
        centerDividedCommutator_jacobi π h hπ hcentral hregular hkernel a b c
      refine (?_ : β a (β b c) + β b (β c a) + β c (β a b) = 0)
      rw [← add_rotate, hs c (β a b), hs a (β b c), hs b (β c a), ← neg_add, ← neg_add, hj,
        neg_zero]

/-- The values of the Poisson bracket are those of `AlgHom.centerDividedCommutator`. -/
@[simp]
theorem centerPoissonBracket_apply (a b : Subalgebra.center R B) :
    centerPoissonBracket π h hπ hcentral hregular hkernel a b =
      centerDividedCommutator π h hπ hcentral hregular hkernel a b := by
  unfold centerPoissonBracket
  exact TauCeti.PoissonBracket.ofBilinear_apply _ _ _ _ a b

end AlgHom
