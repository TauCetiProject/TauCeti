/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Nakayama

/-!
# Lifts of central idempotents are central

Let `A` be an algebra over a commutative ring `R`, finitely generated as an `R`-module, and `I` an
ideal of `R` in the Jacobson radical. An idempotent of `A` which is central modulo `I A` is central
(`IsIdempotentElem.isMulCentral_of_map`). So the lifts to `A` of a complete family of orthogonal
central idempotents of `A ⧸ I A` decompose `A` itself as a product.

For idempotents `a` and `b` of `A` with `a A b ⊆ I A` one has `a A b = I (a A b)`, so `a A b = 0` by
Nakayama's lemma; for an idempotent `e` central modulo `I A` this applies to `e` and `1 - e`.

It is not enough that the idempotent is central modulo the Jacobson radical of `A`: in the upper
triangular matrices over a field the diagonal matrix units are central modulo the radical.
-/

public section

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Module.Finite R A] [Ring B]
  {I : Ideal R}

/-- If `a` and `b` are idempotents of a module-finite `R`-algebra `A` and `a A b ⊆ I A`, for an
ideal `I` of `R` in the Jacobson radical, then `a A b = 0`. -/
theorem IsIdempotentElem.mul_mul_eq_zero_of_forall_mem_smul_top (hI : I ≤ Ring.jacobson R) {a b : A}
    (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (h : ∀ x, a * x * b ∈ I • (⊤ : Submodule R A)) (x : A) : a * x * b = 0 := by
  let u := LinearMap.mulLeftRight R (a, b)
  have hu (y : A) : u y = a * y * b := LinearMap.mulLeftRight_apply a b y
  have hbot : LinearMap.range u = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson I _
      (Module.Finite.iff_fg.mp inferInstance) ?_ hI
    rintro _ ⟨y, rfl⟩
    -- `a y b = a (a y b) b` is the image under `u` of an element of `I A`.
    have hy : u (u y) = u y := by
      rw [hu, hu, ← mul_assoc, ← mul_assoc, ha.eq, mul_assoc _ b b, hb.eq]
    rw [← hy, ← Submodule.map_top, ← Submodule.map_smul'']
    exact Submodule.mem_map_of_mem (hu y ▸ h y)
  have := LinearMap.mem_range_self u x
  rwa [hbot, Submodule.mem_bot, hu] at this

/-- **Lifts of central idempotents are central.** Let `A` be a module-finite `R`-algebra, `I` an
ideal of `R` in the Jacobson radical, and `f` a ring homomorphism from `A` whose kernel lies in
`I A`. An idempotent `e` of `A` such that `f e` commutes with the image of `f` is central. -/
theorem IsIdempotentElem.isMulCentral_of_map (hI : I ≤ Ring.jacobson R) (f : A →+* B)
    (hf : ∀ x, f x = 0 → x ∈ I • (⊤ : Submodule R A)) {e : A} (he : IsIdempotentElem e)
    (hc : ∀ x, Commute (f e) (f x)) : IsMulCentral e := by
  have hfe : f e * f e = f e := by rw [← map_mul, he.eq]
  have h₁ (x : A) : e * x * (1 - e) = 0 :=
    he.mul_mul_eq_zero_of_forall_mem_smul_top hI he.one_sub (fun y ↦ hf _ <| by
      simp only [map_mul, map_sub, map_one]
      rw [(hc y).eq, mul_assoc, mul_sub, mul_one, hfe, sub_self, mul_zero]) x
  have h₂ (x : A) : (1 - e) * x * e = 0 :=
    he.one_sub.mul_mul_eq_zero_of_forall_mem_smul_top hI he (fun y ↦ hf _ <| by
      simp only [map_mul, map_sub, map_one]
      rw [mul_assoc, ← (hc y).eq, ← mul_assoc, sub_mul, one_mul, hfe, sub_self, zero_mul]) x
  refine Semigroup.mem_center_iff.mpr fun x ↦ ?_
  replace h₁ := h₁ x
  replace h₂ := h₂ x
  rw [mul_sub, mul_one, sub_eq_zero] at h₁
  rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at h₂
  rw [h₂, ← h₁]
