/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
import Mathlib.RingTheory.IntegralDomain
import TauCeti.Algebra.BigOperators.Finset.Average

/-!
# The averaging idempotent of a group algebra

For a finite group `G` whose order is invertible in `k`, Mathlib's `GroupAlgebra.average k G` is
the element `e = #G⁻¹ ∑ g` of `k[G]`, and Mathlib records that it is absorbed by every group
element on either side. This file records that `e` is an idempotent and computes its
coefficients: every coefficient of `e` is `#G⁻¹`. More generally, every `x ∈ k[G]` multiplies `e`
on either side by its augmentation, so `e` is central. It also evaluates `e` under characters: the
trivial character (the augmentation) sends `e` to `1`, and a nontrivial character with values in a
domain sends it to `0`, by row orthogonality. For a homomorphism `ρ : G →* A` into a `k`-algebra,
the image `MonoidAlgebra.lift k A G ρ e` is absorbed by every `ρ g` on both sides, is a star
projection when `star (ρ g) = ρ g⁻¹`, equals `1` when every `ρ g = 1`, and projects a module onto
its `G`-fixed vectors.

For a subring `R` of `k`, the coefficient computation shows that `e` lies outside `R[G]` when
`#G` is not a unit of `R`, while idempotence makes `e` integral over `R`. Together these show that
the group ring `R[G]` is then not a maximal `R`-order in `k[G]`.
-/

public section

open MonoidAlgebra

namespace GroupAlgebra

variable (k G : Type*) [CommSemiring k] [Group G] [Fintype G] [Invertible (Fintype.card G : k)]

/-- Every coefficient of `average k G` is `⅟#G`. -/
@[simp]
theorem coeff_average (g : G) : (average k G).coeff g = ⅟(Fintype.card G : k) := by
  classical
  simp [average, coeff_sum, coeff_single, Finsupp.single_apply]

/-- `average k G` is an idempotent of `k[G]`. -/
theorem isIdempotentElem_average : IsIdempotentElem (average k G) :=
  calc average k G * average k G
      = ⅟(Fintype.card G : k) • ∑ g : G, of k G g * average k G := by
        rw [← Finset.sum_mul, ← Algebra.smul_mul_assoc, ← average.eq_1]
    _ = average k G := by simp [← Nat.cast_smul_eq_nsmul k, smul_smul]

variable {k G}

/-- Multiplying `average k G` on the left by any `x` multiplies it by the augmentation of `x`. -/
theorem mul_average (x : MonoidAlgebra k G) :
    x * average k G = augmentation k G x • average k G := by
  induction x using MonoidAlgebra.induction_on with
  | of g => rw [of_apply, mul_average_left, augmentation_single, one_smul]
  | add x y hx hy => rw [add_mul, hx, hy, map_add, add_smul]
  | smul r x hx =>
    rw [smul_mul_assoc, hx, augmentation_smul, smul_smul]

/-- Multiplying `average k G` on the right by any `x` multiplies it by the augmentation of `x`. -/
theorem average_mul (x : MonoidAlgebra k G) :
    average k G * x = augmentation k G x • average k G := by
  induction x using MonoidAlgebra.induction_on with
  | of g => rw [of_apply, mul_average_right, augmentation_single, one_smul]
  | add x y hx hy => rw [mul_add, hx, hy, map_add, add_smul]
  | smul r x hx =>
    rw [mul_smul_comm, hx, augmentation_smul, smul_smul]

/-- `average k G` is central in `k[G]`. -/
theorem average_mem_center : average k G ∈ Subalgebra.center k (MonoidAlgebra k G) :=
  Subalgebra.mem_center_iff.mpr fun x ↦ by rw [mul_average, average_mul]

/-- The coefficient-sum augmentation sends `average k G` to `1`. -/
@[simp]
theorem augmentation_average : augmentation k G (average k G) = 1 := by
  simp only [average, augmentation_smul, map_sum, of_apply, augmentation_single,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, invOf_mul_self]

/-- The augmentation sends `average k G` to `1`. -/
@[simp]
theorem lift_one_average {A : Type*} [Semiring A] [Algebra k A] :
    lift k A G 1 (average k G) = 1 := by
  rw [lift_one_apply, augmentation_average, map_one]

/-- A nontrivial character with values in a domain sends `average k G` to `0`. -/
theorem lift_average_of_ne_one {A : Type*} [CommRing A] [IsDomain A] [Algebra k A] {χ : G →* A}
    (hχ : χ ≠ 1) : lift k A G χ (average k G) = 0 := by
  rw [average, map_smul, map_sum]
  simp [sum_hom_units_eq_zero χ hχ]

/-- Left absorption of `ρ g` by the image of `average k G` under `ρ : G →* A`. -/
theorem mul_lift_average {A : Type*} [Semiring A] [Algebra k A] (ρ : G →* A) (g : G) :
    ρ g * lift k A G ρ (average k G) = lift k A G ρ (average k G) := by
  conv_rhs => rw [← mul_average_left k G g]
  rw [map_mul, lift_single, one_smul]

/-- Right absorption of `ρ g` by the image of `average k G` under `ρ : G →* A`. -/
theorem lift_average_mul {A : Type*} [Semiring A] [Algebra k A] (ρ : G →* A) (g : G) :
    lift k A G ρ (average k G) * ρ g = lift k A G ρ (average k G) := by
  conv_rhs => rw [← mul_average_right k G g]
  rw [map_mul, lift_single, one_smul]

/-- If `ρ : G →* A` sends inverses to adjoints, the image of `average k G` under `ρ` is a star
projection. -/
theorem isStarProjection_lift_average {A : Type*} [Semiring A] [StarRing k] [StarRing A]
    [Algebra k A] [StarModule k A] (ρ : G →* A) (hρ : ∀ g, star (ρ g) = ρ g⁻¹) :
    IsStarProjection (lift k A G ρ (average k G)) := by
  have hinv : star (⅟(Fintype.card G : k)) = ⅟(Fintype.card G : k) := by
    calc star (⅟(Fintype.card G : k))
        = star (⅟(Fintype.card G : k)) * ((Fintype.card G : k) * ⅟(Fintype.card G : k)) := by
            rw [mul_invOf_self, mul_one]
      _ = star ((Fintype.card G : k) * ⅟(Fintype.card G : k)) * ⅟(Fintype.card G : k) := by
            rw [star_mul, star_natCast, mul_assoc]
      _ = ⅟(Fintype.card G : k) := by rw [mul_invOf_self, star_one, one_mul]
  refine ⟨(isIdempotentElem_average k G).map _, ?_⟩
  rw [IsSelfAdjoint, average, map_smul, map_sum, star_smul, star_sum, hinv]
  simp_rw [of_apply, lift_single, one_smul, hρ]
  exact congrArg _ (Equiv.sum_comp (Equiv.inv G) ρ)

/-- If every `ρ g = 1`, the image of `average k G` under `ρ` is `1`. -/
theorem lift_average_eq_one_of_forall {A : Type*} [Semiring A] [Algebra k A] (ρ : G →* A)
    (hρ : ∀ g, ρ g = 1) : lift k A G ρ (average k G) = 1 := by
  rw [average, map_smul, map_sum]
  simp_rw [of_apply, lift_single, one_smul, hρ]
  exact Fintype.invOf_card_smul_sum_const (R := k) (1 : A)

/-- Under a representation `φ : A →ₐ[k] Module.End k M`, the fixed points of the image of
`average k G` under `ρ` are precisely the vectors fixed by every `ρ g`. -/
theorem algHom_lift_average_apply_eq_self_iff {A M : Type*} [Semiring A] [Algebra k A]
    [AddCommMonoid M] [Module k M] (φ : A →ₐ[k] Module.End k M) (ρ : G →* A) (ψ : M) :
    φ (lift k A G ρ (average k G)) ψ = ψ ↔ ∀ g : G, φ (ρ g) ψ = ψ := by
  constructor
  · intro h g
    have hmul := congrArg (fun x => φ x ψ) (mul_lift_average (k := k) ρ g)
    simpa [map_mul, mul_apply_eq_comp, h] using hmul
  · intro h
    rw [average, map_smul, map_sum, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
    simp_rw [of_apply, lift_single, one_smul, h]
    exact Fintype.invOf_card_smul_sum_const (R := k) ψ

end GroupAlgebra
