/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Surjective images of semiprimary rings

Let `f : R → S` be a surjective ring homomorphism and suppose that the quotient of `R` by its
Jacobson radical is semisimple. Then the Jacobson radical of `S` is the image of the Jacobson
radical of `R`. Consequently `S` is semiprimary whenever `R` is.

## Main results

* `RingHom.exists_mem_jacobson_apply_eq_of_surjective`: elements of the Jacobson radical lift along
  a surjection from a ring with semisimple radical quotient.
* `RingHom.isSemiprimaryRing_of_surjective`: a surjective image of a semiprimary ring is
  semiprimary.
-/

public section

/-- Every element of the Jacobson radical of a surjective image of a semilocal ring lifts to the
Jacobson radical. -/
theorem RingHom.exists_mem_jacobson_apply_eq_of_surjective {R S : Type*} [Ring R] [Ring S]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] {f : R →+* S} (hf : Function.Surjective f) {y : S}
    (hy : y ∈ Ring.jacobson S) : ∃ x ∈ Ring.jacobson R, f x = y := by
  have : RingHomSurjective f := ⟨hf⟩
  let g := Ideal.quotientMap (Ideal.map f (Ring.jacobson R)) f Ideal.le_comap_map
  have := g.isSemisimpleRing_of_surjective (Ideal.quotientMap_surjective hf)
  exact (Ideal.mem_map_iff_of_surjective f hf).mp
    (Ring.jacobson_le_of_eq_bot (IsSemisimpleRing.jacobson_eq_bot _) hy)

/-- **Semiprimarity passes to surjective images.** -/
theorem RingHom.isSemiprimaryRing_of_surjective {R S : Type*} [Ring R] [Ring S]
    [IsSemiprimaryRing R] (f : R →+* S) (hf : Function.Surjective f) : IsSemiprimaryRing S where
  isSemisimpleRing := by
    have : RingHomSurjective f := ⟨hf⟩
    exact (Ideal.quotientMap (Ring.jacobson S) f
      (Ring.le_comap_jacobson f)).isSemisimpleRing_of_surjective (Ideal.quotientMap_surjective hf)
  isNilpotent := by
    -- Each power of the radical of `S` is the image of the same power of that of `R`.
    have key (n : ℕ) (y : S) (hy : y ∈ Ring.jacobson S ^ n) :
        ∃ x ∈ Ring.jacobson R ^ n, f x = y := by
      induction n generalizing y with
      | zero =>
        obtain ⟨x, rfl⟩ := hf y
        exact ⟨x, by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, rfl⟩
      | succ n ih =>
        rw [Submodule.pow_succ] at hy
        refine Submodule.mul_induction_on hy (fun a ha b hb ↦ ?_) ?_
        · obtain ⟨a', ha', rfl⟩ := ih a ha
          obtain ⟨b', hb', rfl⟩ := exists_mem_jacobson_apply_eq_of_surjective hf hb
          exact ⟨a' * b', Ideal.mul_mem_mul ha' hb', map_mul f a' b'⟩
        · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, add_mem ha hb, map_add f a b⟩
    obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := R)
    refine ⟨n, eq_bot_iff.mpr fun y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := key n y hy
    rw [hn, Submodule.zero_eq_bot, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _
