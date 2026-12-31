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
arguments for Nakayama's lemma in a graded ring only use the coefficients of `γ`, which need not be
homogeneous components, and they give:

* an ideal `K` with `K ≤ I K` is zero;
* a subring that is stable under the coefficients of `γ` and maps onto `A / I ^ 2` is all of `A`;
* a ring homomorphism from `A` that has a section, and whose kernel lies in `I ^ 2`, is injective.

No finiteness of `A`, `I` or `K` is assumed. The last two statements serve to recognize a polynomial
ring from its linear part.

## Main results

* `Ideal.eq_bot_of_le_ker_mul_of_eval_one_eq`: the statement for ideals.
* `Subring.eq_top_of_coeff_mem_of_eval_one_eq`: the statement for subrings.
* `RingHom.injective_of_ker_le_sq_of_eval_one_eq`: the statement for homomorphisms.

## References

* N. Bourbaki, *Algèbre commutative*, Chapitre III, §1 (graded rings and their irrelevant ideals).
-/

public section

open Polynomial

variable {A : Type*} [CommRing A] (γ : A →+* A[X]) (h₁ : ∀ a, (γ a).eval 1 = a)

include h₁

/-- **Nakayama's lemma for a contraction.** Let `γ : A → A[X]` be a ring homomorphism with
`γ a (1) = a`, and let `I` be the kernel of `a ↦ γ a (0)`. An ideal `K` with `K ≤ I K` is zero. -/
theorem Ideal.eq_bot_of_le_ker_mul_of_eval_one_eq {K : Ideal A}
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

/-- **Generation from the linear part.** Let `γ : A → A[X]` be a ring homomorphism with
`γ a (1) = a`, and let `I` be the kernel of `a ↦ γ a (0)`. A subring `S` that contains all
coefficients of `γ s` for `s ∈ S` is equal to `A` as soon as it maps onto `A / I ^ 2`. -/
theorem Subring.eq_top_of_coeff_mem_of_eval_one_eq {S : Subring A}
    (hS : ∀ a ∈ S, ∀ n, (γ a).coeff n ∈ S)
    (hI : ∀ a, ∃ s ∈ S, a - s ∈ RingHom.ker (constantCoeff.comp γ) ^ 2) : S = ⊤ := by
  have key (n : ℕ) : ∀ a, (γ a).coeff n ∈ S := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a
      obtain ⟨s, hs, ha⟩ := hI a
      rw [← sub_add_cancel a s, map_add, coeff_add]
      refine add_mem ?_ (hS s hs n)
      rw [sq] at ha
      refine Submodule.mul_induction_on ha (fun b hb c hc ↦ ?_) fun b c hb hc ↦ ?_
      · have hb : (γ b).coeff 0 = 0 := by simpa using hb
        have hc : (γ c).coeff 0 = 0 := by simpa using hc
        rw [map_mul, coeff_mul]
        refine sum_mem fun p hp ↦ ?_
        have hp := Finset.mem_antidiagonal.mp hp
        by_cases hp₁ : p.1 = 0
        · rw [hp₁, hb, zero_mul]
          exact zero_mem S
        by_cases hp₂ : p.2 = 0
        · rw [hp₂, hc, mul_zero]
          exact zero_mem S
        exact mul_mem (ih _ (by lia) b) (ih _ (by lia) c)
      · rw [map_add, coeff_add]
        exact add_mem hb hc
  refine eq_top_iff.mpr fun a _ ↦ ?_
  rw [← h₁ a, eval_eq_sum_range]
  exact sum_mem fun n _ ↦ by simpa using key n a

/-- **Injectivity from the linear part.** Let `γ : A → A[X]` be a ring homomorphism with
`γ a (1) = a`, and let `I` be the kernel of `a ↦ γ a (0)`. A ring homomorphism `φ : A → B` that
has a section is injective as soon as its kernel is contained in `I ^ 2`. -/
theorem RingHom.injective_of_ker_le_sq_of_eval_one_eq {B : Type*} [CommRing B] (φ : A →+* B)
    (s : B →+* A) (hs : ∀ b, φ (s b) = b)
    (h : RingHom.ker φ ≤ RingHom.ker (constantCoeff.comp γ) ^ 2) : Function.Injective φ := by
  rw [RingHom.injective_iff_ker_eq_bot]
  refine Ideal.eq_bot_of_le_ker_mul_of_eval_one_eq γ h₁ ?_
  set I := RingHom.ker (constantCoeff.comp γ)
  have hsub (a : A) : a - s (φ a) ∈ RingHom.ker φ := by simp [RingHom.mem_ker, hs]
  -- The projection `a ↦ a - s (φ a)` onto `ker φ` takes `I ^ 2` into `I * ker φ`.
  suffices ∀ a ∈ I * I, a - s (φ a) ∈ I * RingHom.ker φ by
    intro a ha
    have := this a (sq I ▸ h ha)
    rwa [RingHom.mem_ker.mp ha, map_zero, sub_zero] at this
  intro a ha
  refine Submodule.mul_induction_on ha (fun b hb c hc ↦ ?_) fun b c hb hc ↦ ?_
  · have hsc : s (φ c) ∈ I := by
      simpa using I.sub_mem hc (Ideal.pow_le_self two_ne_zero (h (hsub c)))
    have : b * c - s (φ (b * c)) = b * (c - s (φ c)) + s (φ c) * (b - s (φ b)) := by
      simp only [map_mul]
      ring
    rw [this]
    exact add_mem (Ideal.mul_mem_mul hb (hsub c)) (Ideal.mul_mem_mul hsc (hsub b))
  · rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hb hc
