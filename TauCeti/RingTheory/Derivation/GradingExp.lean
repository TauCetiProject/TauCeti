/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Rat
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.RingTheory.Nilpotent.Exp.Basic
import Mathlib.Tactic.Ring

/-!
# Grading derivations and exponentials of scaled derivations

An additive weight on the grading monoid of an internally graded commutative algebra defines a
derivation that multiplies each homogeneous element by its weight. Integer normal weights give the
degree derivations used to exponentiate function walls in scattering diagrams.

Multiplying a derivation by a nilpotent element in its kernel produces a nilpotent endomorphism
with the same vanishing-power bound. On an eigenvector of the original derivation with eigenvalue
in the kernel of the derivation (in particular, a scalar or integer weight), the finite exponential
of the scaled derivation acts as multiplication by the exponential of the weighted coefficient.
This allows degree derivations, which need not be nilpotent themselves, to generate finite
exponential automorphisms.

References: T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
Example 2.1(i), [arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5); M. Gross, P. Hacking,
S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*, §1.1,
[arXiv:1411.1394v2](https://arxiv.org/abs/1411.1394v2); M. Carl, M. Pumperla, and B. Siebert,
*A tropical view on Landau–Ginzburg models*,
[arXiv:2205.07753v2](https://arxiv.org/abs/2205.07753v2).

Adapted from `Mei/RingTheory/Derivation/Grading.lean` and `Mei/RingTheory/Derivation/Exp.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei) at commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

noncomputable section

namespace TauCeti.GradedAlgebra

open DirectSum

variable {ι R A : Type*} [DecidableEq ι] [AddMonoid ι]
  [CommSemiring R] [CommSemiring A] [Algebra R A]
  (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]
  {S : Type*} [Semiring S] [Module S A] [SMulCommClass R S A]

private def gradingLinearMap (φ : ι →+ S) : A →ₗ[R] A :=
  (DirectSum.toModule R ι A fun i => φ i • (𝒜 i).subtype).comp
    (decomposeLinearEquiv 𝒜).toLinearMap

private theorem gradingLinearMap_apply (φ : ι →+ S) {i : ι} {a : A}
    (ha : a ∈ 𝒜 i) : gradingLinearMap 𝒜 φ a = φ i • a := by
  simp [gradingLinearMap, decomposeLinearEquiv_apply, decompose_of_mem 𝒜 ha, ← lof_eq_of R]

variable [IsScalarTower S A A]

/-- The derivation multiplying degree `i` by the additive weight `φ i`. -/
def gradingDerivation (φ : ι →+ S) : Derivation R A A where
  __ := gradingLinearMap 𝒜 φ
  map_one_eq_zero' := by
    rw [gradingLinearMap_apply 𝒜 φ SetLike.GradedOne.one_mem]
    simp
  leibniz' a b := by
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous i a =>
      induction b using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | @homogeneous j b =>
        rw [gradingLinearMap_apply 𝒜 φ (SetLike.GradedMul.mul_mem a.property b.property),
          gradingLinearMap_apply 𝒜 φ a.property, gradingLinearMap_apply 𝒜 φ b.property,
          map_add, add_smul, smul_eq_mul, smul_eq_mul,
          mul_comm (a : A) (φ j • (b : A)), mul_comm (b : A) (φ i • (a : A)),
          smul_mul_assoc, smul_mul_assoc, mul_comm (b : A) (a : A), add_comm]
      | add b c hb hc => simp only [mul_add, map_add, hb, hc, smul_eq_mul]; ring
    | add a b ha hb => simp only [add_mul, map_add, ha, hb, smul_eq_mul]; ring

/-- On a homogeneous element the grading derivation is scalar multiplication by its weight. -/
theorem gradingDerivation_apply_of_mem (φ : ι →+ S) {i : ι} {a : A}
    (ha : a ∈ 𝒜 i) : gradingDerivation 𝒜 φ a = φ i • a :=
  gradingLinearMap_apply 𝒜 φ ha

/-- The grading derivation on a homogeneous element with degree in its type. -/
@[simp]
theorem gradingDerivation_apply (φ : ι →+ S) {i : ι} (a : 𝒜 i) :
    gradingDerivation 𝒜 φ a = φ i • (a : A) :=
  gradingDerivation_apply_of_mem 𝒜 φ a.property

end TauCeti.GradedAlgebra

namespace Derivation

variable {R A : Type*} [CommSemiring R]

section Semiring

variable [CommSemiring A] [Algebra R A]

/-- Powers of a derivation multiplied by a coefficient in its kernel factor as multiplication by
the coefficient's power followed by the derivation's power. -/
theorem smul_toLinearMap_pow (D : Derivation R A A) {x : A} (hx : D x = 0) (k : ℕ) :
    (x • D).toLinearMap ^ k = LinearMap.mulLeft R (x ^ k) * D.toLinearMap ^ k := by
  have hc : Commute (LinearMap.mulLeft R x) D.toLinearMap := by
    ext a
    simp [Derivation.leibniz, hx, smul_eq_mul]
  have he : (x • D).toLinearMap = LinearMap.mulLeft R x * D.toLinearMap := by
    ext a
    rfl
  rw [he, hc.mul_pow, LinearMap.pow_mulLeft]

/-- A nilpotent coefficient killed by a derivation makes its multiple nilpotent, with the same
vanishing-power bound as the coefficient. -/
theorem smul_toLinearMap_pow_eq_zero (D : Derivation R A A) {x : A}
    (hx : D x = 0) {k : ℕ} (hk : x ^ k = 0) : (x • D).toLinearMap ^ k = 0 := by
  rw [D.smul_toLinearMap_pow hx, hk]
  simp

end Semiring

section Exp

variable [CommRing A] [Algebra R A] [Module ℚ A]

/-- On an eigenvector `a` with eigenvalue `c` in the kernel of `D`, exponentiating a derivation
scaled by an invariant nilpotent coefficient `x` multiplies by `exp (c * x)`. -/
theorem exp_smul_toLinearMap_apply_of_mul (D : Derivation R A A) {x c a : A}
    (hx : D x = 0) (hn : IsNilpotent x) (hc : D c = 0) (ha : D a = c * a) :
    IsNilpotent.exp (x • D).toLinearMap a = IsNilpotent.exp (c * x) * a := by
  obtain ⟨k, hk⟩ := hn
  have hcp (j : ℕ) : D (c ^ j) = 0 := by
    simp [D.leibniz_pow, hc]
  have hp (j : ℕ) : (D.toLinearMap ^ j) a = c ^ j * a := by
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [pow_succ', mul_apply_eq_comp, ih, coeFn_coe, Derivation.leibniz,
        hcp, ha, smul_eq_mul, mul_zero, add_zero]
      ring
  have ht (j : ℕ) : ((x • D).toLinearMap ^ j) a = (LinearMap.mulLeft R (c * x) ^ j) a := by
    rw [D.smul_toLinearMap_pow hx, mul_apply_eq_comp, hp, LinearMap.pow_mulLeft]
    simp only [LinearMap.mulLeft_apply, mul_pow]
    ring
  have hr : (c * x) ^ k = 0 := by rw [mul_pow, hk, mul_zero]
  rw [IsNilpotent.exp_eq_sum (D.smul_toLinearMap_pow_eq_zero hx hk),
    ← IsNilpotent.exp_mulLeft_apply (R := R) ⟨k, hr⟩ a,
    IsNilpotent.exp_eq_sum (a := LinearMap.mulLeft R (c * x))
      (by rw [LinearMap.pow_mulLeft, hr]; simp)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ht]

/-- On a vector of scalar weight `r`, exponentiating a derivation with an invariant nilpotent
coefficient multiplies by `exp (r • x)`. -/
theorem exp_smul_toLinearMap_apply (D : Derivation R A A) {x : A}
    (hx : D x = 0) (hn : IsNilpotent x) {r : R} {a : A} (ha : D a = r • a) :
    IsNilpotent.exp (x • D).toLinearMap a = IsNilpotent.exp (r • x) * a := by
  simpa only [Algebra.smul_def] using
    D.exp_smul_toLinearMap_apply_of_mul hx hn (D.map_algebraMap r)
      (by simpa only [Algebra.smul_def] using ha)

end Exp

end Derivation
