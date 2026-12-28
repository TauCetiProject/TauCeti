/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
import Mathlib.RingTheory.Ideal.Span
import TauCeti.Algebra.Polynomial.Idempotent

/-!
# Indecomposability of the left regular module

If `x + y = 1` and `x * y = 0` in a semiring, the two principal left ideals are
complementary. Thus one of `x` and `y` is zero when the left regular module is indecomposable.

For an augmented algebra presented by homogeneous relations of positive degree,
scaling every generator by `X` embeds the algebra into its polynomial algebra. The constant term
of this embedding remembers only the scalars. If the coefficient semiring is indecomposable
over itself, the same holds for the algebra, with no restriction on its rank or on additive
cancellation.
-/

public section

open Polynomial

namespace TauCeti

/-- When the left regular module is indecomposable, a sum of two elements giving
the unit with zero product has a zero summand. -/
theorem IsIndecomposableModule.eq_zero_or_eq_zero_of_add_eq_one_of_mul_eq_zero
    {R : Type*} [Semiring R] (hR : IsIndecomposableModule R R)
    {x y : R} (h : x + y = 1) (hm : x * y = 0) : x = 0 ∨ y = 0 := by
  have hy : y * y = y := by simpa [add_mul, hm] using congrArg (· * y) h
  rw [← Ideal.span_singleton_eq_bot, ← Ideal.span_singleton_eq_bot (x := y)]
  apply hR.eq_bot_or_eq_bot
  constructor
  · refine Submodule.disjoint_def.mpr fun z hx hz ↦ ?_
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hx
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hz
    calc
      z = z * y := by rw [← hb, mul_assoc, hy]
      _ = 0 := by rw [← ha, mul_assoc, hm, mul_zero]
  · rw [codisjoint_iff, Ideal.eq_top_iff_one]
    exact Submodule.mem_sup.mpr ⟨x, Ideal.mem_span_singleton_self _,
      y, Ideal.mem_span_singleton_self _, h⟩

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- An augmented algebra over an indecomposable coefficient semiring is indecomposable
as a left module over itself if it embeds into its polynomial algebra with constant
coefficient given by the augmentation. -/
theorem IsIndecomposableModule.of_injective_polynomial (hR : IsIndecomposableModule R R)
    (ε : A →ₐ[R] R) (f : A →ₐ[R] A[X]) (h₁ : Function.Injective f)
    (h₀ : ∀ a, (f a).coeff 0 = algebraMap R A (ε a)) :
    IsIndecomposableModule A A := by
  have := hR.nontrivial
  have : Nontrivial A := ε.toRingHom.domain_nontrivial
  refine isIndecomposableModule_of_forall_isCompl fun U V h ↦ ?_
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp h.sup_eq_top)
  have hc : a * b = b * a := by
    apply h₁
    rw [map_mul, map_mul]
    apply Polynomial.commute_of_add_eq_one (by rw [← map_add, hab, map_one])
    rw [h₀, h₀]
    exact Algebra.commutes _ _
  have hm : a * b = 0 := Submodule.disjoint_def.mp h.disjoint _
    (by rw [hc]; exact Ideal.mul_mem_left U b ha) (Ideal.mul_mem_left V a hb)
  have zero {x y : A} (hs : x + y = 1) (hp : x * y = 0) (hx : ε x = 0) : x = 0 := by
    have hi : x * x = x := by simpa [mul_add, hp] using congrArg (x * ·) hs
    apply h₁
    rw [map_zero]
    apply Polynomial.eq_zero_of_isIdempotentElem_of_coeff_zero_eq_zero
    · exact (map_mul f x x).symm.trans (congrArg f hi)
    · rw [h₀, hx, map_zero]
  rcases hR.eq_zero_or_eq_zero_of_add_eq_one_of_mul_eq_zero (x := ε a) (y := ε b)
    (by rw [← map_add, hab, map_one]) (by rw [← map_mul, hm, map_zero]) with hₐ | hᵦ
  · rw [zero hab hm hₐ, zero_add] at hab
    have ht := (Ideal.eq_top_iff_one V).mpr (hab ▸ hb)
    exact Or.inl (by simpa [ht] using h.disjoint)
  · rw [zero (by rw [add_comm, hab]) (hc.symm.trans hm) hᵦ, add_zero] at hab
    have ht := (Ideal.eq_top_iff_one U).mpr (hab ▸ ha)
    exact Or.inr (by simpa [ht] using h.disjoint)

end TauCeti
