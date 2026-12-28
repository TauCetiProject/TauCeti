/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.Ideal.AffineBlowup.Coordinates
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Derivation.Logarithmic

/-!
# Partial derivatives on the polynomial charts of a coordinate blowup

The chart of the pivot variable `Xₚ` of the centre `{Xᵢ = 0 : i ∈ s}` is the substitution
`TauCeti.coordinateBlowupSubst s p`, which sends `Xᵢ` to `Xᵢ Xₚ` for `i ∈ s` other than `p`
and fixes the remaining variables. This file compares partial derivatives before and after the
substitution. For a centre variable `Xₘ` other than the pivot, differentiating along `Xₘ` after
the substitution is `Xₚ` times the substitution of the derivative (the derivative blowup
formula). For a variable outside the centre and other than the pivot, differentiation commutes
with the substitution. In the chart of `Xₘ` itself, it commutes only modulo the ideal of the other
centre variables.

## Main results

* `TauCeti.iterate_pderiv_coordinateBlowupSubst_of_mem`: the derivative blowup formula,
  `∂ᵏ/∂Xₘᵏ ∘ φ = Xₚᵏ · φ ∘ ∂ᵏ/∂Xₘᵏ` for a centre variable `Xₘ` other than the pivot.
* `TauCeti.iterate_pderiv_coordinateBlowupSubst_of_notMem`: for `Xₘ` outside the centre and
  other than the pivot, iterated partial derivatives along `Xₘ` commute with the substitution.
* `TauCeti.iterate_pderiv_coordinateBlowupSubst_self_sub_mem`: in the chart of `Xₘ`, they
  commute with the substitution modulo the ideal of the other centre variables.

## References

* E. Bierstone and P. D. Milman, *Canonical desingularization in characteristic zero by blowing
  up the maximum strata of a local invariant*, Invent. Math. 128 (1997), proof of
  Proposition 4.12, pp. 251–252.
-/

public section

namespace TauCeti

open MvPolynomial

variable {R σ : Type*}

section CommSemiring

variable [CommSemiring R] {s : Set σ} {p m : σ}

/-- After the substitution, a variable other than `Xₘ` and `Xₚ` has zero derivative along
`Xₘ`. -/
private theorem pderiv_coordinateBlowupSubst_X_of_ne {i : σ} (hi : i ≠ m) (hmp : m ≠ p) :
    pderiv m (coordinateBlowupSubst (R := R) s p (X i)) = 0 := by
  obtain rfl | hip := eq_or_ne i p
  · rw [coordinateBlowupSubst_X_pivot, pderiv_X_of_ne hi]
  by_cases his : i ∈ s
  · rw [coordinateBlowupSubst_X_of_mem s p his hip, Derivation.leibniz, pderiv_X_of_ne hi,
      pderiv_X_of_ne hmp.symm, smul_zero, smul_zero, add_zero]
  · rw [coordinateBlowupSubst_X_of_notMem s p his, pderiv_X_of_ne hi]

/-- If differentiating along `Xₘ` after the substitution is multiplication by `c` after
differentiating, on the variables, then so on all polynomials and all iterates, provided `c` has
zero derivative along `Xₘ`. -/
private theorem iterate_pderiv_coordinateBlowupSubst_of_forall {c : MvPolynomial σ R}
    (hc : pderiv m c = 0)
    (h : ∀ i, pderiv m (coordinateBlowupSubst s p (X i)) =
      c * coordinateBlowupSubst s p (pderiv m (X i))) (k : ℕ) (g : MvPolynomial σ R) :
    (pderiv m)^[k] (coordinateBlowupSubst s p g) =
      c ^ k * coordinateBlowupSubst s p ((pderiv m)^[k] g) := by
  have step (g : MvPolynomial σ R) :
      pderiv m (coordinateBlowupSubst s p g) = c * coordinateBlowupSubst s p (pderiv m g) := by
    induction g using MvPolynomial.induction_on with
    | C r => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add, mul_add]
    | mul_X g i hg =>
      rw [map_mul, Derivation.leibniz, hg, h i, Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul]
      ring
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, step, (pderiv m).iterate_apply_mul_of_apply_eq_zero hc, ih,
      ← mul_assoc, ← pow_succ', Function.iterate_succ_apply]

/-- **The derivative blowup formula.** For a centre variable `Xₘ` other than the pivot `Xₚ`,
`∂ᵏ/∂Xₘᵏ` of the substitution of `g` is `Xₚ ^ k` times the substitution of `∂ᵏg/∂Xₘᵏ`. -/
theorem iterate_pderiv_coordinateBlowupSubst_of_mem (hm : m ∈ s) (hmp : m ≠ p) (k : ℕ)
    (g : MvPolynomial σ R) :
    (pderiv m)^[k] (coordinateBlowupSubst s p g) =
      X p ^ k * coordinateBlowupSubst s p ((pderiv m)^[k] g) := by
  refine iterate_pderiv_coordinateBlowupSubst_of_forall (pderiv_X_of_ne hmp.symm) (fun i ↦ ?_) k g
  obtain rfl | hi := eq_or_ne i m
  · rw [coordinateBlowupSubst_X_of_mem s p hm hmp, Derivation.leibniz, pderiv_X_self,
      pderiv_X_of_ne hmp.symm, map_one]
    simp
  · rw [pderiv_coordinateBlowupSubst_X_of_ne hi hmp, pderiv_X_of_ne hi, map_zero, mul_zero]

/-- For a variable `Xₘ` outside the centre and other than the pivot, differentiation along `Xₘ`
commutes with the substitution. -/
theorem iterate_pderiv_coordinateBlowupSubst_of_notMem (hm : m ∉ s) (hmp : m ≠ p) (k : ℕ)
    (g : MvPolynomial σ R) :
    (pderiv m)^[k] (coordinateBlowupSubst s p g) =
      coordinateBlowupSubst s p ((pderiv m)^[k] g) := by
  simpa using iterate_pderiv_coordinateBlowupSubst_of_forall (c := 1) (pderiv_one) (fun i ↦ by
    obtain rfl | hi := eq_or_ne i m
    · rw [coordinateBlowupSubst_X_of_notMem s p hm, pderiv_X_self, map_one, mul_one]
    · rw [pderiv_coordinateBlowupSubst_X_of_ne hi hmp, pderiv_X_of_ne hi, map_zero, mul_zero])
    k g

end CommSemiring

section CommRing

variable [CommRing R] {s : Set σ} {m : σ}

/-- In the chart of a centre variable `Xₘ`, differentiation along `Xₘ` commutes with the
substitution modulo the ideal of the other centre variables. -/
theorem iterate_pderiv_coordinateBlowupSubst_self_sub_mem (hm : m ∈ s) (k : ℕ)
    (g : MvPolynomial σ R) :
    (pderiv m)^[k] (coordinateBlowupSubst s m g) - coordinateBlowupSubst s m ((pderiv m)^[k] g) ∈
      Ideal.span (X '' (s \ {m})) := by
  set J : Ideal (MvPolynomial σ R) := Ideal.span (X '' (s \ {m}))
  -- The ideal `J` is stable under differentiation along `Xₘ`.
  have hJ : pderiv m ∈ Derivation.logarithmic R J :=
    Derivation.mem_logarithmic_span_iff.mpr fun _ ⟨i, hi, h⟩ ↦ by
      rw [← h, pderiv_X_of_ne (Set.mem_sdiff_singleton.mp hi).2]
      exact J.zero_mem
  -- One differentiation commutes with the substitution modulo `J`.
  have step (g : MvPolynomial σ R) :
      pderiv m (coordinateBlowupSubst s m g) - coordinateBlowupSubst s m (pderiv m g) ∈ J := by
    induction g using MvPolynomial.induction_on with
    | C r => simp
    | add f g hf hg => simpa [add_sub_add_comm] using J.add_mem hf hg
    | mul_X g i hg =>
      have hX : pderiv m (coordinateBlowupSubst s m (X i)) -
          coordinateBlowupSubst s m (pderiv m (X i)) ∈ J := by
        obtain rfl | hi := eq_or_ne i m
        · simp
        by_cases his : i ∈ s
        · rw [coordinateBlowupSubst_X_of_mem s m his hi, Derivation.leibniz, pderiv_X_self,
            pderiv_X_of_ne hi, map_zero]
          simpa using Ideal.subset_span
            (Set.mem_image_of_mem X (Set.mem_sdiff_singleton.mpr ⟨his, hi⟩))
        · simp [coordinateBlowupSubst_X_of_notMem s m his, pderiv_X_of_ne hi]
      convert J.add_mem (J.mul_mem_left (coordinateBlowupSubst s m (X i)) hg)
        (J.mul_mem_left (coordinateBlowupSubst s m g) hX) using 1
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add]
      ring
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    convert J.add_mem (Derivation.mem_logarithmic_iff.mp hJ _ ih) (step ((pderiv m)^[k] g)) using 1
    rw [map_sub]
    ring

end CommRing

end TauCeti
