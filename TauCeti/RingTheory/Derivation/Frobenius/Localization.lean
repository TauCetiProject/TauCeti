/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.RingTheory.Derivation.Frobenius

/-!
# Localization and the Frobenius image

Inverting an element `s` of `A` is the same as inverting `s ^ p`, which lies in the subalgebra
`frobeniusImage R A p`. So for a localization `B` of `A` at `S`, the Frobenius image of `B` consists
of the elements `a / s ^ p` with `a` in the Frobenius image of `A` and `s ∈ S`. This is what makes
Cartier descent a Zariski-local statement.

## Main results

* `TauCeti.isLocalization_map_powMonoidHom`: `B` is the localization of `A` at the `n`-th powers
  of the elements of `S`, for `n ≠ 0`.
* `TauCeti.mem_frobeniusImage_iff_of_isLocalization`: the Frobenius image of a localization.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Theorem 5.1.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

namespace TauCeti

/-- A localization at `S` is also a localization at the `n`-th powers of the elements of `S`, for
`n ≠ 0`. -/
theorem isLocalization_map_powMonoidHom {A : Type*} [CommSemiring A] (S : Submonoid A)
    (B : Type*) [CommSemiring B] [Algebra A B] [IsLocalization S B] {n : ℕ} (hn : n ≠ 0) :
    IsLocalization (S.map (powMonoidHom n)) B where
  map_units := by
    rintro ⟨_, s, hs, rfl⟩
    simpa using (IsLocalization.map_units B (⟨s, hs⟩ : S)).pow n
  surj z := by
    obtain ⟨⟨a, s, hs⟩, h⟩ := IsLocalization.surj S z
    refine ⟨⟨a * s ^ (n - 1), _, s, hs, rfl⟩, ?_⟩
    change z * algebraMap A B (s ^ n) = algebraMap A B (a * s ^ (n - 1))
    rw [map_mul, ← h, ← mul_pow_sub_one hn, map_mul, mul_assoc]
  exists_of_eq {x y} h := by
    obtain ⟨⟨s, hsS⟩, hs⟩ := IsLocalization.exists_of_eq (M := S) h
    refine ⟨⟨_, s, hsS, rfl⟩, ?_⟩
    simp only [powMonoidHom_apply]
    rw [← pow_sub_one_mul hn, mul_assoc, hs, mul_assoc]

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B] [Algebra R A]
  [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- An element `b` of a localization of `A` at `S` lies in the Frobenius image if and only if
`b = a / s ^ p` with `a` in the Frobenius image of `A` and `s ∈ S`. -/
theorem mem_frobeniusImage_iff_of_isLocalization (S : Submonoid A) [IsLocalization S B] {p : ℕ}
    {b : B} : b ∈ frobeniusImage R B p ↔
      ∃ a ∈ frobeniusImage R A p, ∃ s ∈ S, algebraMap A B s ^ p * b = algebraMap A B a := by
  constructor
  · intro hb
    rw [frobeniusImage_def] at hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      obtain ⟨⟨a, s, hs⟩, h⟩ := IsLocalization.surj S y
      exact ⟨a ^ p, pow_mem_frobeniusImage R A p a, s, hs, by
        rw [map_pow, ← h, mul_pow, mul_comm]⟩
    | algebraMap r =>
      exact ⟨algebraMap R A r, Subalgebra.algebraMap_mem _ r, 1, S.one_mem, by
        rw [map_one, one_pow, one_mul, IsScalarTower.algebraMap_apply R A B]⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨a, ha, s, hs, h⟩, a', ha', t, ht, h'⟩ := hx, hy
      have hpow := pow_mem_frobeniusImage R A p
      refine ⟨t ^ p * a + s ^ p * a', add_mem (mul_mem (hpow t) ha) (mul_mem (hpow s) ha'),
        s * t, S.mul_mem hs ht, ?_⟩
      simp only [map_add, map_mul, map_pow, ← h, ← h']
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨⟨a, ha, s, hs, h⟩, a', ha', t, ht, h'⟩ := hx, hy
      refine ⟨a * a', mul_mem ha ha', s * t, S.mul_mem hs ht, ?_⟩
      rw [map_mul, map_mul, ← h, ← h']
      ring
  · rintro ⟨a, ha, s, hs, h⟩
    have hle : frobeniusImage R A p ≤ (frobeniusImage R B p).comap (IsScalarTower.toAlgHom R A B) :=
      (frobeniusImage_le_iff R A p).mpr fun a ↦ by simp
    obtain ⟨u, hu⟩ := IsLocalization.map_units B (⟨s, hs⟩ : S)
    have hb : b = (↑u⁻¹ : B) ^ p * algebraMap A B a := by
      rw [← h, ← mul_assoc, ← mul_pow, ← hu, Units.inv_mul, one_pow, one_mul]
    exact hb ▸ mul_mem (pow_mem_frobeniusImage R B p _) (hle ha)

end TauCeti
