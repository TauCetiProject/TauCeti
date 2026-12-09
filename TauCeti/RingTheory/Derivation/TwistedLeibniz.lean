/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Uniqueness of twisted Leibniz maps

For two algebra maps φ and ψ, linear maps satisfying D(ab) = φ(a)D(b) + D(a)ψ(b)
vanish on the unit and are determined by their values on any algebra-generating set.
The coefficient ring may be a commutative semiring and the source a semiring.
-/

public section

namespace TauCeti
variable {K A B : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  [Ring B] [Algebra K B]

/-- A linear map satisfying a two-map Leibniz rule vanishes on the unit. -/
theorem map_one_eq_zero_of_twistedLeibniz (φ ψ : A →ₐ[K] B) (D : A →ₗ[K] B)
    (hl : ∀ a c, D (a * c) = φ a * D c + D a * ψ c) : D 1 = 0 := by
  have h : D 1 + 0 = D 1 + D 1 := by simpa using hl 1 1
  exact (add_left_cancel h).symm

/-- Two linear maps satisfying the same two-map Leibniz rule agree if they agree on
algebra generators. -/
theorem eq_of_twistedLeibniz_of_adjoin_eq_top (φ ψ : A →ₐ[K] B) {D E : A →ₗ[K] B}
    (hD : ∀ a c, D (a * c) = φ a * D c + D a * ψ c)
    (hE : ∀ a c, E (a * c) = φ a * E c + E a * ψ c)
    {S : Set A} (hS : Algebra.adjoin K S = ⊤) (hgen : ∀ a ∈ S, D a = E a) : D = E := by
  apply LinearMap.ext
  intro a
  suffices ∀ a ∈ Algebra.adjoin K S, D a = E a from this a (hS ▸ Algebra.mem_top)
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact hgen a ha
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      map_one_eq_zero_of_twistedLeibniz φ ψ D hD, map_one_eq_zero_of_twistedLeibniz φ ψ E hE]
  | add a c _ _ ha hc => rw [map_add, map_add, ha, hc]
  | mul a c _ _ ha hc => rw [hD, hE, ha, hc]

end TauCeti
