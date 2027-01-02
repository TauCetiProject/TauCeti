/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Nakayama's lemma for a contraction to a closed subscheme

Let `A` be a commutative ring and `γ : A → A[X]` a ring homomorphism whose value at `X = 1` is the
identity. Geometrically `γ` is a family of endomorphisms `γ_t` of `Spec A`, for `t` in the affine
line, with `γ_1 = id`. Let `I` be the kernel of its value `γ_0` at `X = 0`. When `γ` comes from a
grading of `A` by natural numbers, `γ a = ∑ a_n X ^ n`, the ideal `I` is the irrelevant ideal. The
argument for Nakayama's lemma in a graded ring only uses the coefficients of `γ`, which need not be
homogeneous components, and it shows that an ideal `K` with `K ≤ I K` is zero.

No finiteness of `A`, `I` or `K` is assumed. The statement serves to recognize a polynomial ring
from its linear part: it applies to the kernel `K` of a surjection from `A` onto a formally smooth
algebra as soon as `K ≤ I ^ 2`, by `AlgHom.ker_le_mul_ker_of_ker_le_sq`.

## Main results

* `RingHom.ideal_eq_bot_of_le_ker_mul_of_eval_one_eq`: an ideal `K` with `K ≤ I K` is zero.

## References

* N. Bourbaki, *Algèbre commutative*, Chapitre III, §1 (graded rings and their irrelevant ideals).
-/

public section

open Polynomial

namespace RingHom

/-- **Nakayama's lemma for a contraction.** Let `γ : A → A[X]` be a homomorphism of semirings with
`γ a (1) = a`, and let `I` be the kernel of `a ↦ γ a (0)`. A left ideal `K` with `K ≤ I K` is
zero. -/
theorem ideal_eq_bot_of_le_ker_mul_of_eval_one_eq {A : Type*} [Semiring A] (γ : A →+* A[X])
    (h₁ : ∀ a, (γ a).eval 1 = a) {K : Ideal A}
    (hK : K ≤ RingHom.ker (constantCoeff.comp γ) * K) : K = ⊥ := by
  have key (n : ℕ) : ∀ a ∈ K, (γ a).coeff n = 0 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a ha
      refine Submodule.mul_induction_on (hK ha) (fun b hb c hc ↦ ?_) fun b c hb hc ↦ ?_
      · rw [map_mul, coeff_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hp := Finset.mem_antidiagonal.mp hp
        by_cases h₀ : p.1 = 0
        · have hb : (γ b).coeff 0 = 0 := by simpa using hb
          rw [h₀, hb, zero_mul]
        · rw [ih p.2 (by lia) c hc, mul_zero]
      · rw [map_add, coeff_add, hb, hc, add_zero]
  refine eq_bot_iff.mpr fun a ha ↦ ?_
  have h₀ : γ a = 0 := by
    ext n
    simp [key n a ha]
  rw [Ideal.mem_bot, ← h₁ a, h₀, eval_zero]

end RingHom
