/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.ForwardDiff.Basic
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Module.Rat
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Data.Rat.Lemmas

/-!
# Continuous functions annihilated by iterated differences

A function `f` on the real line satisfies Fréchet's functional equation if, for every step `h`, some
iterated forward difference `Δ_[h]^[n] f` vanishes. The continuous solutions are the polynomial
functions. The order `n` may depend on `h`, and the steps `h = 1 / m` with natural `m` suffice.

## Main results

* `TauCeti.exists_forall_eq_eval_algebraMap_of_fwdDiff_iter_eq_zero`: a continuous function on `ℝ`
  that is annihilated by an iterated forward difference for every step `1 / m` is a polynomial.

## References

* M. Fréchet, *Une définition fonctionnelle des polynômes*, Nouv. Ann. Math. (4) 9 (1909),
  pp. 145–162.
-/

public section

open Polynomial
open scoped fwdDiff

namespace TauCeti

/-- **Fréchet's theorem.** Let `R` be a commutative Hausdorff topological `ℝ`-algebra. A continuous
function `f : ℝ → R` such that for every natural number `m` some iterated forward difference of `f`
with step `1 / m` vanishes is given by a polynomial with coefficients in `R`. -/
theorem exists_forall_eq_eval_algebraMap_of_fwdDiff_iter_eq_zero {R : Type*} [CommRing R]
    [Algebra ℝ R] [TopologicalSpace R] [T2Space R] [ContinuousAdd R]
    [ContinuousSMul ℝ R] {f : ℝ → R} (hf : Continuous f)
    (h : ∀ m : ℕ, ∃ n, Δ_[(m : ℝ)⁻¹]^[n] f = 0) :
    ∃ p : R[X], ∀ t, f t = p.eval (algebraMap ℝ R t) := by
  have : Module ℚ R := Module.compHom R (algebraMap ℚ ℝ)
  have : HasUniqueDiv R := .of_module_rat R
  have hu (n : ℕ) : IsUnit (n.factorial : R) := by
    simpa using (Nat.cast_ne_zero (R := ℝ).2 n.factorial_ne_zero).isUnit.map (algebraMap ℝ R)
  -- Along each arithmetic progression `k ↦ a + k / m` the function `f` is given by a polynomial.
  have key (a : ℝ) (m : ℕ) : ∃ q : R[X], ∀ k : ℕ, f (a + k * (m : ℝ)⁻¹) = q.eval (k : R) := by
    obtain ⟨n, hn⟩ := h m
    obtain ⟨q, -, hq⟩ := exists_eq_eval_natCast_of_fwdDiff_iter_eq_zero
      (f := fun k : ℕ ↦ f (a + k * (m : ℝ)⁻¹)) (hu n) <| by
        funext k
        have := congrFun (fwdDiff_iter_eq_zero_of_le hn n.le_succ) (a + k * (m : ℝ)⁻¹)
        rw [fwdDiff_iter_eq_sum_shift] at this ⊢
        simpa [add_mul, add_assoc] using this
    exact ⟨q, hq⟩
  obtain ⟨p, hp⟩ := key 0 1
  have hpc : Continuous fun t : ℝ ↦ p.eval (algebraMap ℝ R t) := by
    simp only [eval_eq_sum_range, ← map_pow, mul_comm (p.coeff _), ← Algebra.smul_def]
    fun_prop
  refine ⟨p, congrFun <| (Rat.denseRange_cast (𝕜 := ℝ)).equalizer hf hpc <| funext fun r ↦ ?_⟩
  -- Put `r` on a progression `k ↦ -N + k / m` with natural `N` and `m`, and compare the polynomial
  -- `q` of that progression with `p` at the natural numbers.
  have hm : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  obtain ⟨N, k, hr⟩ : ∃ N k : ℕ, (r : ℝ) = -N + k * (r.den : ℝ)⁻¹ := by
    obtain ⟨N, k, h⟩ := r.exists_eq_neg_add_mul_inv_den
    exact ⟨N, k, by simpa using congrArg (Rat.cast (K := ℝ)) h⟩
  obtain ⟨q, hq⟩ := key (-N) r.den
  have hpq : q.comp (C (r.den : R) * (C (N : R) + X)) = p := by
    refine sub_eq_zero.1 (eq_zero_of_eval_natCast_eq_zero _ fun j _ ↦ ?_)
    have h₁ := hq (r.den * (N + j))
    have : -(N : ℝ) + (r.den * (N + j) : ℕ) * (r.den : ℝ)⁻¹ = 0 + j * ((1 : ℕ) : ℝ)⁻¹ := by
      push_cast
      field_simp
      ring
    rw [this, hp j] at h₁
    simp [h₁]
  have hk : (k : R) = r.den * (N + algebraMap ℝ R r) := by
    have : (k : ℝ) = r.den * (N + r) := by
      rw [hr]
      field_simp
      ring
    simpa using congrArg (algebraMap ℝ R) this
  rw [Function.comp_apply, Function.comp_apply, ← hpq, hr, hq, ← hr, hk]
  simp

end TauCeti
