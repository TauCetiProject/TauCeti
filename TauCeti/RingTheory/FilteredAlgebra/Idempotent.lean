/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
public import TauCeti.RingTheory.FilteredAlgebra.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Idempotents and the Jacobson radical of a complete filtered ring

Let `A` be a ring, not necessarily commutative, with a decreasing multiplicative filtration `F` by
two-sided ideals (`TauCeti.AlgFiltration`) that is complete and separated
(`TauCeti.IsCompleteFiltration`). The ideal `F¹` lies in the Jacobson radical, and an element which
is idempotent modulo `Fᵐ`, for some `m`, is congruent modulo `Fᵐ` to an idempotent of `A`. So
idempotents lift along every surjective ring homomorphism with kernel `Fᵐ`.

The main examples are the powers of a two-sided ideal `I` for which `A` is `I`-adically complete.
This includes every nilpotent ideal (`Ideal.isCompleteFiltration_algFiltration_of_isNilpotent`),
and the ideal extended from a commutative ring `R` to an `R`-algebra that is adically complete as
an `R`-module (`Ideal.isCompleteFiltration_algFiltration_map`).

The idempotent is the limit of Newton's iteration for the polynomial `X ^ 2 - X`. If
`a = x ^ 2 - x`, then `x' = x + a * (1 - 2 * x) = 3 * x ^ 2 - 2 * x ^ 3` satisfies
`x' ^ 2 - x' = a ^ 2 * (4 * a - 3)`, so the defect `a` is squared at each step while `x' - x` is a
multiple of `a`. Every iterate is a polynomial in the initial element, so noncommutativity of `A`
plays no role. The polynomials have no constant term, so if `c * x₀ = x₀` and `x₀ * d = x₀` for
given `c` and `d`, the iterates and their limit satisfy the same two equations. For idempotent `c`
and `d` these equations say exactly that an element lies in the corner `cAd`, so the lift of an
element of `cAd` can be chosen in `cAd`.

## Main results

* `Ideal.isCompleteFiltration_algFiltration_of_isNilpotent`: the filtration by the powers of a
  nilpotent two-sided ideal is complete and separated.
* `TauCeti.AlgFiltration.ideal_le_jacobson`: `Fᵐ` lies in the Jacobson radical for `m ≠ 0`.
* `TauCeti.AlgFiltration.exists_isIdempotentElem_sub_mem_of_mul_eq`: lifting of an element
  idempotent modulo `Fᵐ` to an idempotent, inside a given corner.
* `TauCeti.AlgFiltration.exists_isIdempotentElem_sub_mem`: the same without the corner.
* `TauCeti.AlgFiltration.exists_isIdempotentElem_eq`: idempotents in the range of a ring
  homomorphism with kernel `Fᵐ` lift.

## References

* C. W. Curtis, I. Reiner, *Methods of Representation Theory, Vol. I*, §6.
* T. Y. Lam, *A First Course in Noncommutative Rings*, §21.
-/

public section

/-- The filtration by the powers of a nilpotent two-sided ideal is complete and separated. -/
theorem Ideal.isCompleteFiltration_algFiltration_of_isNilpotent {A : Type*} [Ring A] {I : Ideal A}
    [I.IsTwoSided] (hI : IsNilpotent I) :
    TauCeti.IsCompleteFiltration I.algFiltration.ideal := by
  obtain ⟨N, hN⟩ := hI
  exact .of_eq_bot I.algFiltration.antitone (N := N) (by simpa using hN)

namespace TauCeti.AlgFiltration

variable {A : Type*} [Ring A] {F : AlgFiltration A}

/-- **A complete filtration starts in the radical.** In a ring complete and separated for the
filtration `F`, every step `Fᵐ` with `m ≠ 0` lies in the Jacobson radical. -/
theorem ideal_le_jacobson (hF : IsCompleteFiltration F.ideal) {m : ℕ} (hm : m ≠ 0) :
    F.ideal m ≤ Ring.jacobson A := by
  intro x hx
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  -- Right multiplication by `y * x` raises the filtration, so `1 + y * x` has a left inverse.
  have hT (n : ℕ) : Submodule.map (LinearMap.toSpanSingleton A A (y * x)) (F.ideal n) ≤
      F.ideal (n + 1) := by
    rw [Submodule.map_le_iff_le_comap]
    exact fun a ha ↦ F.mul_mem ha
      (Ideal.mul_mem_left _ y (F.antitone (Nat.one_le_iff_ne_zero.2 hm) hx))
  obtain ⟨z, hz⟩ := ((Module.End.isUnit_iff _).1 (hF.isUnit_one_add F.ideal_zero hT)).2 1
  refine ⟨z, ?_⟩
  rw [← hz]
  simp [mul_assoc, add_comm]

section Newton

variable {S : Type*} [NonAssocRing S] in
/-- One step of Newton's iteration for `X ^ 2 - X`. -/
private def newtonIdempotent (x : S) : S :=
  x + (x * x - x) * (1 - 2 * x)

/-- The defect `x ^ 2 - x` is squared by a Newton step. -/
private theorem newtonIdempotent_mul_self_sub (x : A) :
    newtonIdempotent x * newtonIdempotent x - newtonIdempotent x =
      (x * x - x) * ((x * x - x) * (4 * (x * x - x) - 3)) := by
  simp only [newtonIdempotent]
  noncomm_ring

/-- If `c * x = x`, a Newton step from `x` satisfies the same equation. -/
private theorem mul_newtonIdempotent {c x : A} (hc : c * x = x) :
    c * newtonIdempotent x = newtonIdempotent x := by
  have h : newtonIdempotent x = x * (x * (3 - 2 * x)) := by
    simp only [newtonIdempotent]
    noncomm_ring
  rw [h, ← mul_assoc, hc]

/-- If `x * d = x`, a Newton step from `x` satisfies the same equation. -/
private theorem newtonIdempotent_mul {d x : A} (hd : x * d = x) :
    newtonIdempotent x * d = newtonIdempotent x := by
  have h : newtonIdempotent x = (3 - 2 * x) * x * x := by
    simp only [newtonIdempotent]
    noncomm_ring
  rw [h, mul_assoc, hd]

/-- The `n`-th Newton iterate of an element idempotent modulo `Fᵐ` has defect in `Fⁿ⁺ᵐ`. -/
private theorem iterate_newtonIdempotent_defect_mem {m : ℕ} (hm : m ≠ 0) {x₀ : A}
    (hx₀ : x₀ * x₀ - x₀ ∈ F.ideal m) (n : ℕ) :
    newtonIdempotent^[n] x₀ * newtonIdempotent^[n] x₀ - newtonIdempotent^[n] x₀ ∈
      F.ideal (n + m) := by
  induction n with
  | zero => simpa using hx₀
  | succ n ih =>
    rw [Function.iterate_succ_apply', newtonIdempotent_mul_self_sub]
    exact F.antitone (by omega : n + 1 + m ≤ n + m + (n + m))
      (F.mul_mem ih (Ideal.mul_mem_right _ _ ih))

end Newton

/-- **Idempotents lift in a complete filtered ring, inside a corner.** Let `A` be complete and
separated for the filtration `F`. An element `x₀` idempotent modulo `Fᵐ` is congruent modulo `Fᵐ`
to an idempotent `e`, which for given `c` and `d` with `c * x₀ = x₀` and `x₀ * d = x₀` satisfies
`c * e = e` and `e * d = e`. For an idempotent `c = d` these equations say that `x₀` and `e` lie in
the corner ring `cAc`. -/
theorem exists_isIdempotentElem_sub_mem_of_mul_eq (hF : IsCompleteFiltration F.ideal) {m : ℕ}
    {x₀ c d : A} (hx₀ : x₀ * x₀ - x₀ ∈ F.ideal m) (hc : c * x₀ = x₀) (hd : x₀ * d = x₀) :
    ∃ e : A, IsIdempotentElem e ∧ e - x₀ ∈ F.ideal m ∧ c * e = e ∧ e * d = e := by
  rcases eq_or_ne m 0 with rfl | hm
  · -- `F⁰` is the whole ring, so the idempotent `0` will do.
    exact ⟨0, .zero, by simp [F.ideal_zero], mul_zero c, zero_mul d⟩
  have hdefect := iterate_newtonIdempotent_defect_mem hm hx₀
  -- The iterates converge for the filtration `n ↦ Fⁿ⁺ᵐ`, and the limit is the idempotent.
  obtain ⟨L, hL⟩ := (hF.comp_add_right m).exists_limit (fun n ↦ newtonIdempotent^[n] x₀) fun n ↦ by
    rw [Function.iterate_succ_apply', newtonIdempotent, add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ (hdefect n)
  have hzero := (hF.comp_add_right m).eq_zero_of_forall_mem
  refine ⟨L, sub_eq_zero.1 <| hzero _ fun n ↦ ?_, by simpa using hL 0,
    sub_eq_zero.1 <| hzero _ fun n ↦ ?_, sub_eq_zero.1 <| hzero _ fun n ↦ ?_⟩
  · -- Writing `δ = L - x`, the defect of `L` is that of the iterate `x` plus `x * δ + δ * L - δ`.
    have hsplit (x : A) : L * L - L = (x * x - x) + x * (L - x) + (L - x) * L - (L - x) := by
      noncomm_ring
    rw [hsplit (newtonIdempotent^[n] x₀)]
    exact sub_mem (add_mem (add_mem (hdefect n) (Ideal.mul_mem_left _ _ (hL n)))
      (Ideal.mul_mem_right _ _ (hL n))) (hL n)
  · -- The iterates satisfy `c * x = x`, and hence so does their limit.
    have hcx : c * newtonIdempotent^[n] x₀ = newtonIdempotent^[n] x₀ :=
      Function.Iterate.rec (fun x ↦ c * x = x) hc (fun _ ↦ mul_newtonIdempotent) n
    simpa [mul_sub, hcx] using sub_mem (Ideal.mul_mem_left _ c (hL n)) (hL n)
  · have hxd : newtonIdempotent^[n] x₀ * d = newtonIdempotent^[n] x₀ :=
      Function.Iterate.rec (fun x ↦ x * d = x) hd (fun _ ↦ newtonIdempotent_mul) n
    simpa [sub_mul, hxd] using sub_mem (Ideal.mul_mem_right d _ (hL n)) (hL n)

/-- **Idempotents lift in a complete filtered ring.** If `A` is complete and separated for the
filtration `F`, an element idempotent modulo `Fᵐ` is congruent modulo `Fᵐ` to an idempotent of
`A`. -/
theorem exists_isIdempotentElem_sub_mem (hF : IsCompleteFiltration F.ideal) {m : ℕ}
    {x₀ : A} (hx₀ : x₀ * x₀ - x₀ ∈ F.ideal m) :
    ∃ e : A, IsIdempotentElem e ∧ e - x₀ ∈ F.ideal m :=
  (exists_isIdempotentElem_sub_mem_of_mul_eq hF hx₀ (one_mul x₀) (mul_one x₀)).imp
    fun _ h ↦ ⟨h.1, h.2.1⟩

/-- **Idempotents lift along a homomorphism with kernel a step of a complete filtration.** Let `A`
be complete and separated for the filtration `F`, and let `f` be a ring homomorphism out of `A` with
kernel `Fᵐ`. Every idempotent of the target in the range of `f` is the image of an idempotent of
`A`. The target need not be associative. -/
theorem exists_isIdempotentElem_eq (hF : IsCompleteFiltration F.ideal) {m : ℕ} {B : Type*}
    [NonAssocRing B] (f : A →+* B) (hf : ∀ x, f x = 0 ↔ x ∈ F.ideal m) {e : B} (he : e ∈ f.range)
    (he' : IsIdempotentElem e) : ∃ e' : A, IsIdempotentElem e' ∧ f e' = e := by
  obtain ⟨x, rfl⟩ := he
  obtain ⟨e', he', hx⟩ := exists_isIdempotentElem_sub_mem hF (x₀ := x)
    ((hf _).1 (by simp [he'.eq]))
  exact ⟨e', he', sub_eq_zero.1 (by simpa using (hf _).2 hx)⟩

end TauCeti.AlgFiltration
