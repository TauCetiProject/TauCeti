/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Ideal.Operations

/-!
# Dividing by an invertible ideal in powers of a larger ideal

Let `I` be an invertible ideal of a commutative ring `A` such that the `r`-power torsion of `A ⧸ I`
is bounded. If `a I` lies in a high power of `(r) + I`, then `a` lies in a given power of `(r) + I`,
with an explicit bound on the exponent.

Since `I` is invertible, `1` is a sum of values `φ i` of linear forms `φ : I → A` at elements `i` of
`I`, so `a` is the sum of the values `φ (a i)`. A linear form maps `I ^ (n + 1)` into `I ^ n`, which
bounds each summand.

## Main results

* `Ideal.colon_sup_pow_le_pow`: `((r) + I) ^ (n + k + (n + 1)) : I` is contained in `((r) + I) ^ n`,
  where `r ^ k` kills the `r ^ (n + k)`-torsion modulo `I`.
-/

public section

variable {A : Type*} [CommRing A]

/-- A linear form on an ideal `I` maps the elements of `I ^ (n + 1)` into `I ^ n`. -/
private theorem Ideal.apply_mem_pow_of_mem_pow_succ {I : Ideal A} (φ : I →ₗ[A] A) {n : ℕ} {x : I}
    (hx : (x : A) ∈ I ^ (n + 1)) : φ x ∈ I ^ n := by
  have h : I ^ (n + 1) ≤ Submodule.map I.subtype (Submodule.comap φ (I ^ n)) := by
    rw [pow_succ]
    refine Ideal.mul_le.mpr fun a ha b hb ↦ ⟨a • ⟨b, hb⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, map_smul]
    exact Ideal.mul_mem_right _ _ ha
  obtain ⟨y, hy, hyx⟩ := h hx
  exact Subtype.ext hyx ▸ hy

/-- If `I` is an invertible ideal and `r ^ k` kills the `r ^ (n + k)`-torsion of `A ⧸ I`, then
`a I ⊆ ((r) + I) ^ (n + k + (n + 1))` implies `a ∈ ((r) + I) ^ n`. -/
theorem Ideal.colon_sup_pow_le_pow {I : Ideal A} [Module.Invertible A I] {r : A} {k : ℕ} (n : ℕ)
    (hb : ∀ x : A, r ^ (n + k) * x ∈ I → r ^ k * x ∈ I) :
    ((Ideal.span {r} ⊔ I) ^ (n + k + (n + 1))).colon (I : Set A) ≤ (Ideal.span {r} ⊔ I) ^ n := by
  intro a ha
  have key (φ : I →ₗ[A] A) (i : I) : a * φ i ∈ (Ideal.span {r} ⊔ I) ^ n := by
    obtain ⟨b, hb', c, hc, hbc⟩ := Submodule.mem_sup.mp
      (Ideal.sup_pow_add_le_pow_sup_pow (Submodule.mem_colon.mp ha i i.property))
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hb'
    obtain ⟨b, rfl⟩ := hb'
    have hcI : c ∈ I := Ideal.pow_le_self n.succ_ne_zero hc
    have hbI : r ^ (n + k) * b ∈ I :=
      (Submodule.add_mem_iff_left _ hcI).mp (hbc ▸ Ideal.mul_mem_left _ _ i.property)
    have hi : a • i = r ^ n • (⟨r ^ k * b, hb b hbI⟩ : I) + ⟨c, hcI⟩ := Subtype.ext <| by
      simp only [Submodule.coe_smul, Submodule.coe_add, smul_eq_mul] at hbc ⊢
      linear_combination -hbc
    rw [← smul_eq_mul, ← map_smul, hi, map_add, map_smul, smul_eq_mul]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ ?_) ?_
    · exact Ideal.pow_mem_pow (Submodule.mem_sup_left (Ideal.mem_span_singleton_self r)) n
    · exact Ideal.pow_right_mono le_sup_right n (Ideal.apply_mem_pow_of_mem_pow_succ φ hc)
  obtain ⟨t, ht⟩ := (Module.Invertible.linearEquiv A I).surjective 1
  have (t : TensorProduct A (Module.Dual A I) I) :
      a * Module.Invertible.linearEquiv A I t ∈ (Ideal.span {r} ⊔ I) ^ n := by
    induction t using TensorProduct.inductionOn with
    | tmul φ i => exact key φ i
    | add x y hx hy => rw [map_add, mul_add]; exact Ideal.add_mem _ hx hy
  simpa only [ht, mul_one] using this t
