/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Seminormal rings

A commutative ring `A` is *seminormal* when it is reduced and every pair `x`, `y` with
`x ^ 2 = y ^ 3` has the form `x = z ^ 3`, `y = z ^ 2`. The element `z` is then unique. This is
Swan's definition ([Stacks, Tag 0EUL](https://stacks.math.columbia.edu/tag/0EUL), with the
roles of `x` and `y` exchanged; Kedlaya--Liu, *Relative p-adic Hodge theory II*,
Definition 1.4.1).

## Main results

* `TauCeti.isSeminormalRing_iff_existsUnique`: unique lifting alone characterises seminormality.
* Integrally closed domains are seminormal.
* A product of rings is seminormal exactly when the factors are.
-/

public section

namespace TauCeti

/-- A commutative ring is *seminormal* if it is reduced and every relation `x ^ 2 = y ^ 3` comes
from an element `z` with `x = z ^ 3` and `y = z ^ 2`. -/
class IsSeminormalRing (A : Type*) [CommRing A] : Prop extends IsReduced A where
  /-- Every relation `x ^ 2 = y ^ 3` comes from a common root. -/
  exists_eq_pow : ∀ x y : A, x ^ 2 = y ^ 3 → ∃ z : A, x = z ^ 3 ∧ y = z ^ 2

variable {A B : Type*} [CommRing A] [CommRing B]

/-- In a reduced ring an element is determined by its square and its cube. -/
theorem eq_of_sq_eq_sq_of_pow_three_eq [IsReduced A] {z w : A} (h₂ : z ^ 2 = w ^ 2)
    (h₃ : z ^ 3 = w ^ 3) : z = w := by
  refine sub_eq_zero.1 (IsReduced.eq_zero _ ⟨3, ?_⟩)
  linear_combination 4 * h₃ - (3 * z + 3 * w) * h₂

/-- In a seminormal ring a relation `x ^ 2 = y ^ 3` has a unique common root. -/
theorem IsSeminormalRing.existsUnique_eq_pow [IsSeminormalRing A] {x y : A} (h : x ^ 2 = y ^ 3) :
    ∃! z : A, x = z ^ 3 ∧ y = z ^ 2 := by
  obtain ⟨z, hx, hy⟩ := IsSeminormalRing.exists_eq_pow x y h
  exact ⟨z, ⟨hx, hy⟩, fun w hw ↦
    eq_of_sq_eq_sq_of_pow_three_eq (hw.2.symm.trans hy) (hw.1.symm.trans hx)⟩

/-- A commutative ring is seminormal exactly when every relation `x ^ 2 = y ^ 3` has a unique
common root. Reducedness follows from uniqueness over `(0, 0)`. -/
theorem isSeminormalRing_iff_existsUnique :
    IsSeminormalRing A ↔ ∀ x y : A, x ^ 2 = y ^ 3 → ∃! z : A, x = z ^ 3 ∧ y = z ^ 2 := by
  refine ⟨fun _ _ _ h ↦ IsSeminormalRing.existsUnique_eq_pow h, fun h ↦ ?_⟩
  have : IsReduced A := (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun a ha ↦
    (h 0 0 (by simp)).unique ⟨by rw [pow_succ, ha, zero_mul], ha.symm⟩ (by simp)
  exact ⟨fun x y hxy ↦ (h x y hxy).exists⟩

/-- An integrally closed domain is seminormal. -/
instance (priority := 100) [IsDomain A] [IsIntegrallyClosed A] : IsSeminormalRing A where
  exists_eq_pow x y h := by
    rcases eq_or_ne y 0 with rfl | hy
    · have hx : x = 0 := eq_zero_of_pow_eq_zero (n := 2) (by simpa using h)
      exact ⟨0, by simp [hx]⟩
    let K := FractionRing A
    set a := algebraMap A K x
    set b := algebraMap A K y
    have hb : b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hy
    have hab : a ^ 2 = b ^ 3 := by rw [← map_pow, h, map_pow]
    -- The quotient `x / y` is a square root of `y`, hence integral.
    have hsq : (a / b) ^ 2 = b := by
      rw [div_pow, hab, pow_succ b 2, mul_div_cancel_left₀ _ (pow_ne_zero 2 hb)]
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := A)
      (x := a / b) two_pos (by rw [hsq]; exact isIntegral_algebraMap)
    have hzy : z ^ 2 = y := IsFractionRing.injective A K (by rw [map_pow, hz, hsq])
    refine ⟨z, IsFractionRing.injective A K ?_, hzy.symm⟩
    rw [map_pow, hz, pow_succ, hsq, mul_div_cancel₀ _ hb]

/-- An arbitrary product of seminormal rings is seminormal. -/
instance {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)] [∀ i, IsSeminormalRing (R i)] :
    IsSeminormalRing (Π i, R i) where
  exists_eq_pow x y h := by
    choose z hx hy using fun i ↦
      IsSeminormalRing.exists_eq_pow (x i) (y i) (congr_fun h i)
    exact ⟨z, funext hx, funext hy⟩

/-- A binary product is seminormal exactly when both factors are. -/
@[simp]
theorem isSeminormalRing_prod_iff :
    IsSeminormalRing (A × B) ↔ IsSeminormalRing A ∧ IsSeminormalRing B := by
  refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun ⟨_, _⟩ ↦ ⟨fun x y h ↦ ?_⟩⟩
  · have : IsReduced A := ⟨fun a ⟨n, hn⟩ ↦ by
      have h : IsNilpotent ((a, 0) : A × B) := ⟨n + 1, Prod.ext (by simp [pow_succ, hn]) (by simp)⟩
      exact congr_arg Prod.fst h.eq_zero⟩
    refine ⟨fun x y h ↦ ?_⟩
    obtain ⟨z, hx, hy⟩ := IsSeminormalRing.exists_eq_pow ((x, 0) : A × B) (y, 0)
      (by simp [h])
    exact ⟨z.1, congr_arg Prod.fst hx, congr_arg Prod.fst hy⟩
  · have : IsReduced B := ⟨fun b ⟨n, hn⟩ ↦ by
      have h : IsNilpotent ((0, b) : A × B) := ⟨n + 1, Prod.ext (by simp) (by simp [pow_succ, hn])⟩
      exact congr_arg Prod.snd h.eq_zero⟩
    refine ⟨fun x y h ↦ ?_⟩
    obtain ⟨z, hx, hy⟩ := IsSeminormalRing.exists_eq_pow ((0, x) : A × B) (0, y)
      (by simp [h])
    exact ⟨z.2, congr_arg Prod.snd hx, congr_arg Prod.snd hy⟩
  · obtain ⟨z, hz₁, hz₂⟩ := IsSeminormalRing.exists_eq_pow x.1 y.1 (congr_arg Prod.fst h)
    obtain ⟨w, hw₁, hw₂⟩ := IsSeminormalRing.exists_eq_pow x.2 y.2 (congr_arg Prod.snd h)
    exact ⟨(z, w), Prod.ext hz₁ hw₁, Prod.ext hz₂ hw₂⟩

end TauCeti
