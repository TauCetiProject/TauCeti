/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Subalgebra.Center.DividedCommutator
public import TauCeti.RingTheory.HochschildCohomology.Bimodule
import Mathlib.Tactic.NoncommRing

/-!
# The product defect of a linear section of a specialization

Let `π : A →ₐ[R] B` be a homomorphism of associative algebras and let `h : A` be a left-regular
element which divides every element of the kernel of `π`. For a deformation `A` of `B` with
parameter `h`, this is the specialization at `h = 0`. Let `s : B →ₗ[R] A` be a linear section of
`π`. Then `s (x y) - s x * s y` lies in the kernel of `π`, so it is divisible by `h` in a unique
way, and

`δ(x, y) = π ((s (x y) - s x * s y) / h)`

is a bilinear map `B × B → B`, the **product defect** of `s` (`AlgHom.sectionProductDefect`).

If `h` is central, then `δ` is a Hochschild `2`-cocycle of `B` with coefficients in `B`, by
associativity of `A`, and the bracket `AlgHom.centerDividedCommutator` on the center of `B` is its
antisymmetrization: `{x, y} = δ(y, x) - δ(x, y)`.

## Main definitions

* `AlgHom.sectionProductDefect`: the product defect of a linear section.

## Main results

* `AlgHom.sectionProductDefect_eq_of_mul_eq`: `δ(x, y) = π q` for any `q` with
  `h * q = s (x y) - s x * s y`.
* `AlgHom.sectionProductDefect_mem_hochschildBimoduleCocycles`: the product defect is a Hochschild
  `2`-cocycle.
* `AlgHom.centerDividedCommutator_eq_sectionProductDefect_sub`: the bracket on the center is the
  antisymmetrized product defect.

## References

* M. Gerstenhaber, *On the deformation of rings and algebras*, Annals of Mathematics 79 (1964),
  59--103.
-/

public section

noncomputable section

open TauCeti

namespace AlgHom

variable {R A B : Type*} [CommSemiring R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  (π : A →ₐ[R] B) (h : A) (s : B →ₗ[R] A) (hregular : IsLeftRegular h)
  (hs : ∀ x, π (s x) = x) (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)

include hs hkernel in
/-- A linear section is multiplicative modulo `h`. -/
theorem exists_mul_eq_section_mul_sub (x y : B) : ∃ q : A, h * q = s (x * y) - s x * s y :=
  hkernel _ (by simp [hs])

/-- The quotient `(s (x y) - s x * s y) / h`, as a bilinear map. -/
private def sectionDivision : B →ₗ[R] B →ₗ[R] A :=
  LinearMap.codRestrict₂ ((LinearMap.mul R B).compr₂ s - (LinearMap.mul R A).compl₁₂ s s)
    (LinearMap.mul R A h) hregular fun x y ↦ by
      obtain ⟨q, hq⟩ := exists_mul_eq_section_mul_sub π h s hs hkernel x y
      exact ⟨q, by simpa using hq⟩

private theorem mul_sectionDivision (x y : B) :
    h * sectionDivision π h s hregular hs hkernel x y = s (x * y) - s x * s y := by
  unfold sectionDivision
  simpa using LinearMap.codRestrict₂_apply
    ((LinearMap.mul R B).compr₂ s - (LinearMap.mul R A).compl₁₂ s s) (LinearMap.mul R A h)
    hregular _ x y

/-- **The product defect** `δ(x, y) = π ((s (x y) - s x * s y) / h)` of a linear section `s` of
`π : A →ₐ[R] B`, as a bilinear map, for a left-regular element `h` which divides the kernel
of `π`. -/
def sectionProductDefect : B →ₗ[R] B →ₗ[R] B :=
  (sectionDivision π h s hregular hs hkernel).compr₂ π.toLinearMap

variable {π h s}

/-- **The product defect is computed by any division by `h`**: if `h * q = s (x y) - s x * s y`,
then `δ(x, y) = π q`. -/
theorem sectionProductDefect_eq_of_mul_eq {x y : B} {q : A} (hq : h * q = s (x * y) - s x * s y) :
    π.sectionProductDefect h s hregular hs hkernel x y = π q := by
  rw [sectionProductDefect, LinearMap.compr₂_apply, AlgHom.toLinearMap_apply,
    hregular ((mul_sectionDivision π h s hregular hs hkernel x y).trans hq.symm)]

/-- The product defect of a unital section vanishes if the first argument is `1`. -/
@[simp]
theorem sectionProductDefect_one_left (h1 : s 1 = 1) (x : B) :
    π.sectionProductDefect h s hregular hs hkernel 1 x = 0 := by
  rw [sectionProductDefect_eq_of_mul_eq (q := 0) _ _ _ (by simp [h1]), map_zero]

/-- The product defect of a unital section vanishes if the second argument is `1`. -/
@[simp]
theorem sectionProductDefect_one_right (h1 : s 1 = 1) (x : B) :
    π.sectionProductDefect h s hregular hs hkernel x 1 = 0 := by
  rw [sectionProductDefect_eq_of_mul_eq (q := 0) _ _ _ (by simp [h1]), map_zero]

/-- **The product defect is a Hochschild `2`-cocycle** of `B` with coefficients in `B`, if `h` is
central, by associativity of `A`. -/
theorem sectionProductDefect_mem_hochschildBimoduleCocycles (hcentral : h ∈ Subalgebra.center R A) :
    (MultilinearMap.ofSubsingletonₗ R (RingHom.id R) B B (0 : Fin 1) ∘ₗ
        π.sectionProductDefect h s hregular hs hkernel).uncurryLeft ∈
      hochschildBimoduleCocycles R B B 2 := by
  refine (mem_hochschildBimoduleCocycles_two_iff _).2 fun x y z ↦ ?_
  obtain ⟨p, hp⟩ := exists_mul_eq_section_mul_sub π h s hs hkernel y z
  obtain ⟨q, hq⟩ := exists_mul_eq_section_mul_sub π h s hs hkernel (x * y) z
  obtain ⟨r, hr⟩ := exists_mul_eq_section_mul_sub π h s hs hkernel x (y * z)
  obtain ⟨t, ht⟩ := exists_mul_eq_section_mul_sub π h s hs hkernel x y
  have hzero : s x * p - q + r - t * s z = 0 := hregular <| by
    have hp' : h * (s x * p) = s x * (s (y * z) - s y * s z) := by
      rw [← mul_assoc, ← Subalgebra.mem_center_iff.1 hcentral, mul_assoc, hp]
    have ht' : h * (t * s z) = (s (x * y) - s x * s y) * s z := by rw [← mul_assoc, ht]
    simp only [mul_sub h, mul_add h, mul_zero, hp', hq, hr, ht', mul_assoc x y z]
    noncomm_ring
  have hδ (v w : B) : (MultilinearMap.ofSubsingletonₗ R (RingHom.id R) B B (0 : Fin 1) ∘ₗ
      π.sectionProductDefect h s hregular hs hkernel).uncurryLeft ![v, w] =
        π.sectionProductDefect h s hregular hs hkernel v w := by
    simp [LinearMap.uncurryLeft_apply, Fin.tail_def]
  rw [hδ, hδ, hδ, hδ, sectionProductDefect_eq_of_mul_eq hregular hs hkernel hp,
    sectionProductDefect_eq_of_mul_eq hregular hs hkernel hq,
    sectionProductDefect_eq_of_mul_eq hregular hs hkernel hr,
    sectionProductDefect_eq_of_mul_eq hregular hs hkernel ht]
  simpa [hs] using congrArg π hzero

/-- **The bracket on the center is the antisymmetrized product defect**:
`{x, y} = δ(y, x) - δ(x, y)`. -/
theorem centerDividedCommutator_eq_sectionProductDefect_sub (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A) (x y : Subalgebra.center R B) :
    (π.centerDividedCommutator h hπ hcentral hregular hkernel x y : B) =
      π.sectionProductDefect h s hregular hs hkernel y x -
        π.sectionProductDefect h s hregular hs hkernel x y := by
  obtain ⟨p, hp⟩ := exists_mul_eq_section_mul_sub π h s hs hkernel (y : B) x
  obtain ⟨q, hq⟩ := exists_mul_eq_section_mul_sub π h s hs hkernel (x : B) y
  rw [sectionProductDefect_eq_of_mul_eq hregular hs hkernel hp,
    sectionProductDefect_eq_of_mul_eq hregular hs hkernel hq, ← map_sub]
  have hx : π (s x) ∈ Subalgebra.center R B := by simp [hs]
  have hy : π (s y) ∈ Subalgebra.center R B := by simp [hs]
  have key := centerDividedCommutator_apply_of_commutator_eq π h hπ hcentral hregular hkernel
    (s x) (s y) (p - q) hx hy
    (by rw [mul_sub, hp, hq, Subalgebra.mem_center_iff.1 x.property]; abel)
  simpa [hs] using key

end AlgHom
