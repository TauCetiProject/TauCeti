/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps

/-!
# Images of products of left ideals

For a surjective semiring homomorphism, the image of a product of left ideals
is the product of their images. As in Mathlib's `Ideal.map_mul`, one inclusion
follows by adjunction. For the other, surjectivity makes every element of
each mapped ideal an actual image, so no commutativity is needed.
-/

public section

/-- A surjective homomorphism of possibly noncommutative semirings preserves
products of left ideals. This complements `Ideal.map_mul` for commutative targets. -/
theorem Ideal.map_mul_of_surjective {A B : Type*} [Semiring A] [Semiring B]
    {f : A →+* B} (hf : Function.Surjective f) (I J : Ideal A) :
    (I * J).map f = I.map f * J.map f := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, Ideal.mul_le]
    intro x hx y hy
    rw [Ideal.mem_comap, map_mul]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem f hx) (Ideal.mem_map_of_mem f hy)
  · rw [Ideal.mul_le]
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hx
    obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hy
    rw [← map_mul]
    exact Ideal.mem_map_of_mem f (Ideal.mul_mem_mul ha hb)
