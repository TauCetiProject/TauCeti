/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Henselian.Newton
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import TauCeti.RingTheory.Norm.Charpoly.Rev
import TauCeti.RingTheory.Norm.Congruence

/-!
# Hensel's lemma for the norm

Let `R` be a ring Henselian at an ideal `I`, and `S` an `R`-algebra containing an element
`w` whose trace is a unit of `R`. Then every unit `v` of `R` that is a norm modulo `I` is a norm:
if `N_{S/R}(a) ≡ v (mod I)` then `N_{S/R}(y) = v` for some `y ≡ a` (mod `IS`).

So a norm equation over `R` with a unit right-hand side is solvable as soon as it is solvable
modulo `I`, with a solution as close to the approximate one as the approximation was good. At the
maximal ideal of a Henselian local ring this makes the norm surjective on units in an unramified
extension of local fields, where the residue norm is surjective and the residue trace is nonzero.
At a power `𝔪 ^ i` of the maximal ideal of a complete local ring, applied to the approximate
solution `a = 1`, it makes the norm surjective on the depth-`i` step of the unit filtration.

In a ramified extension there may be no such `w`. In that case Newton's lemma replaces Hensel's: an
approximate solution can be corrected to a solution once its relative error lies in `τ ^ 2 I`, where
`τ` is the trace of some element of `S`. Over a Henselian discrete valuation ring `R` it is enough
that some trace `τ` is nonzero: then an element that is a norm modulo every power of the maximal
ideal is a norm. If `R` is a complete local ring, a norm equation can also be solved by successive
approximation, without any condition on the trace, once approximate solutions can be improved.

## Main results

* `TauCeti.Algebra.exists_norm_eq_of_norm_eq_mul`: if `N(a) = v (1 + τ ^ 2 c)` with `c ∈ I` and `τ`
  the trace of an element, then `v` is the norm of an element congruent to `a` modulo `IS`.
* `TauCeti.Algebra.exists_norm_eq_of_norm_sub_mem`: if some trace is a unit, a unit that is a norm
  modulo `I` is the norm of an element congruent to the approximate solution modulo `IS`.
* `TauCeti.Algebra.exists_norm_eq_of_forall_exists_norm_sub_mem`: over a Henselian discrete
  valuation ring, if some trace is nonzero, an element that is a norm modulo every power of the
  maximal ideal is a norm.
* `TauCeti.Algebra.exists_norm_eq_of_forall_exists_sub_mem`: over a complete local ring, an
  element is a norm if its approximations by norms can be improved step by step.

## References

* J.-P. Serre, *Local Fields*, Chapter V, §2.
-/

public section

open IsLocalRing Polynomial

namespace TauCeti

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- **Newton's lemma for the norm.** Let `S` be an algebra over a ring `R` Henselian at an ideal
`I`, and let `w` be an element of `S` with trace `τ`. If the norm of `a` is `v (1 + τ ^ 2 c)` with
`c ∈ I`, then `v` is the norm of some `y` congruent to `a` modulo `IS`. -/
theorem Algebra.exists_norm_eq_of_norm_eq_mul {I : Ideal R} [HenselianRing R I] {w a : S} {v c : R}
    (hc : c ∈ I) (hav : Algebra.norm R a = v * (1 + Algebra.trace R S w ^ 2 * c)) :
    ∃ y : S, Algebra.norm R y = v ∧ y - a ∈ I.map (algebraMap R S) := by
  -- We look for `y` on the line `t ↦ a (1 - t w)`. Along it the norm is `N(a) · P(t)`, where
  -- `P = det (1 - X M)` for the matrix `M` of multiplication by `w`, with `P(0) = 1` and
  -- `P'(0) = -τ`. Let `κ` be the unit `1 + τ ^ 2 c`. Then `f = κ P - 1` has the value `τ ^ 2 c` and
  -- the derivative `-κ τ` at `0`, so Newton's lemma gives a root of `f` in `I`.
  classical
  by_cases hb : ∃ s : Finset S, Nonempty (Module.Basis s R S)
  swap
  · -- Here the norm is constant and the trace is zero.
    refine ⟨a, ?_, by simp⟩
    simpa [Algebra.trace_eq_zero_of_not_exists_basis R hb] using hav
  obtain ⟨_, ⟨b⟩⟩ := hb
  let M := Algebra.leftMulMatrix b w
  set τ := Algebra.trace R S w
  have hτM : τ = M.trace := Algebra.trace_eq_matrix_trace b w
  -- `κ` is a unit, since `I` lies in the Jacobson radical.
  obtain ⟨κ, hκ⟩ : IsUnit (1 + τ ^ 2 * c) := by
    have := Ring.mem_jacobson_iff.mp (HenselianRing.jac hc) (τ ^ 2)
    rwa [mul_comm, add_comm] at this
  have hf0 : (C (κ : R) * M.charpolyRev - 1).eval 0 = τ ^ 2 * c := by simp [hκ]
  have hf1 : (C (κ : R) * M.charpolyRev - 1).derivative.eval 0 = -(κ * τ) := by
    simp [← coeff_zero_eq_eval_zero, coeff_derivative, hτM]
  obtain ⟨s, -, hs⟩ := HenselianRing.exists_isRoot_add_mul_of_eval_eq_mul (J := I)
    (f := C (κ : R) * M.charpolyRev - 1) (a := 0) (c := (↑κ⁻¹ : R) ^ 2 * c)
    (I.mul_mem_left _ hc) (by
      rw [hf0, hf1]
      linear_combination (-τ ^ 2 * c * (κ * ↑κ⁻¹ + 1)) * κ.mul_inv)
  set t := 0 + (C (κ : R) * M.charpolyRev - 1).derivative.eval 0 * ((↑κ⁻¹ : R) ^ 2 * c) * s
  have ht : t ∈ I := by
    simpa [t] using I.mul_mem_right s (I.mul_mem_left _ (I.mul_mem_left _ hc))
  refine ⟨a * (1 - t • w), ?_, ?_⟩
  · have hroot : κ * Algebra.norm R (1 - t • w) = 1 := by
      rw [← Algebra.eval_charpolyRev_leftMulMatrix b]
      simpa [sub_eq_zero] using hs
    rw [map_mul, hav, ← hκ, mul_assoc, hroot, mul_one]
  · rw [mul_sub, mul_one, sub_sub_cancel_left, Algebra.smul_def]
    exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ht)))

/-- **Hensel's lemma for the norm.** Let `S` be an algebra over a ring `R` Henselian at an ideal
`I`, containing an element `w` whose trace is a unit. If a unit `v` of `R` is congruent to the norm
of `a` modulo `I`, then `v` is the norm of some `y` congruent to `a` modulo `IS`. -/
theorem Algebra.exists_norm_eq_of_norm_sub_mem {I : Ideal R} [HenselianRing R I] {w : S}
    (htr : IsUnit (Algebra.trace R S w)) {a : S} {v : R} (hv : IsUnit v)
    (hav : Algebra.norm R a - v ∈ I) :
    ∃ y : S, Algebra.norm R y = v ∧ y - a ∈ I.map (algebraMap R S) := by
  obtain ⟨u, hu⟩ := hv.mul (htr.pow 2)
  refine exists_norm_eq_of_norm_eq_mul (w := w) (I.mul_mem_left (↑u⁻¹ : R) hav) ?_
  linear_combination -(Algebra.norm R a - v) * u.mul_inv + ↑u⁻¹ * (Algebra.norm R a - v) * hu

/-- **Solving a norm equation from approximate solutions.** Let `S` be an algebra over a Henselian
discrete valuation ring `R` whose trace is not identically zero. If an element `v` of `R` is a norm
modulo every power of the maximal ideal, then `v` is a norm. -/
theorem Algebra.exists_norm_eq_of_forall_exists_norm_sub_mem [IsDomain R]
    [IsDiscreteValuationRing R] [HenselianLocalRing R] (htr : Algebra.trace R S ≠ 0) {v : R}
    (H : ∀ n : ℕ, ∃ a : S, Algebra.norm R a - v ∈ maximalIdeal R ^ n) :
    ∃ y : S, Algebra.norm R y = v := by
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 htr
  rw [LinearMap.zero_apply] at hw
  rcases eq_or_ne v 0 with rfl | hv
  · -- A nonzero trace makes `S` a nonzero finite free `R`-module.
    have : Nontrivial S := ⟨w, 0, by rintro rfl; exact hw (map_zero _)⟩
    obtain ⟨_, ⟨b⟩⟩ := not_imp_comm.1 (Algebra.trace_eq_zero_of_not_exists_basis R) htr
    have := Module.Free.of_basis b
    have := Module.Finite.of_basis b
    exact ⟨0, Algebra.norm_zero⟩
  -- Take a solution modulo `v τ ^ 2 π`, for a uniformizer `π` and a nonzero trace `τ`.
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (mul_ne_zero hv (pow_ne_zero 2 hw)) hπ
  obtain ⟨a, ha⟩ := H (n + 1)
  obtain ⟨d, hd⟩ := (IsLocalRing.mem_maximalIdeal_pow_iff_dvd hπ.maximalIdeal_eq).1 ha
  obtain ⟨y, hy, -⟩ := exists_norm_eq_of_norm_eq_mul (I := maximalIdeal R) (w := w) (a := a)
    (v := v) (c := ↑u⁻¹ * d * π)
    (Ideal.mul_mem_left _ _ ((mem_maximalIdeal _).2 hπ.not_isUnit)) (by
      linear_combination hd - π ^ (n + 1) * d * u.mul_inv - ↑u⁻¹ * d * π * hu)
  exact ⟨y, hy⟩

/-- **Successive approximation for the norm.** Let `S` be a local algebra over a complete local ring
`R`. Suppose that `a` is a norm modulo `𝔪_R`, and that each `b` whose norm is `a` modulo
`𝔪_R ^ (n + 1)` is congruent, modulo `𝔪_S ^ (n + 1)`, to some `b'` whose norm is `a` modulo
`𝔪_R ^ (n + 2)`. Then `a` is a norm. The norm is constant unless `S` is finite over `R`. -/
theorem Algebra.exists_norm_eq_of_forall_exists_sub_mem [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] [IsLocalRing S] {a : R}
    (h₀ : ∃ b : S, Algebra.norm R b - a ∈ maximalIdeal R)
    (step : ∀ (n : ℕ) (b : S), Algebra.norm R b - a ∈ maximalIdeal R ^ (n + 1) →
      ∃ b' : S, Algebra.norm R b' - a ∈ maximalIdeal R ^ (n + 2) ∧
        b' - b ∈ maximalIdeal S ^ (n + 1)) :
    ∃ b : S, Algebra.norm R b = a := by
  obtain ⟨b₀, hb₀⟩ := h₀
  choose! next hnext hdiff using step
  let b : ℕ → S := fun n ↦ Nat.rec b₀ next n
  have hb (n : ℕ) : Algebra.norm R (b n) - a ∈ maximalIdeal R ^ (n + 1) := by
    induction n with
    | zero => rw [zero_add, pow_one]; exact hb₀
    | succ n ih => exact hnext n _ ih
  by_cases hfin : Module.Finite R S
  swap
  · refine ⟨1, sub_eq_zero.1 (IsHausdorff.haus' (I := maximalIdeal R) _ fun n ↦ ?_)⟩
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    simpa [Algebra.norm_eq_one_of_not_module_finite hfin] using
      Ideal.pow_le_pow_right n.le_succ (hb n)
  have : IsPrecomplete (maximalIdeal S) S := .of_finite_of_isLocalRing R S
  obtain ⟨l, hl⟩ := IsPrecomplete.exists_forall_sub_mem_of_succ_sub_mem
    (I := maximalIdeal S) (u := b) fun n ↦ by
      simpa using Ideal.pow_le_pow_right n.le_succ (hdiff n _ (hb n))
  -- The norm is continuous, so the norm of the limit is `a`.
  refine ⟨l, sub_eq_zero.1 (IsHausdorff.haus' (I := maximalIdeal R) _ fun n ↦ ?_)⟩
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
  obtain ⟨k, -, hk⟩ := IsLocalRing.exists_maximalIdeal_pow_le_map (R := R) (S := S)
  have h₁ : Algebra.norm R (b (n + k * n)) - Algebra.norm R l ∈ maximalIdeal R ^ n := by
    apply Algebra.norm_sub_norm_mem_of_sub_mem_map
    rw [Ideal.map_pow]
    refine Ideal.pow_right_mono hk n ?_
    rw [← pow_mul]
    exact Ideal.pow_le_pow_right (Nat.le_add_left _ _) (by simpa using hl (n + k * n))
  have h₂ := Ideal.pow_le_pow_right (by omega : n ≤ n + k * n + 1) (hb (n + k * n))
  simpa using sub_mem h₂ h₁

end TauCeti
