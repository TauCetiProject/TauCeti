/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Uniqueness of twisted Leibniz maps

For two algebra maps φ and ψ, linear maps satisfying D(ab) = φ(a)D(b) + D(a)ψ(b)
vanish on the unit and are determined by their values on any algebra-generating set.
The coefficient ring may be a commutative semiring and the source and target may be semirings,
provided addition in the target is left cancellative.
-/

public section

namespace TauCeti
variable {K A B : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  [Semiring B] [IsLeftCancelAdd B] [Algebra K B]

omit [IsLeftCancelAdd B] in
/-- The upper-right entry of a two-by-two matrix-valued algebra homomorphism satisfies the
twisted Leibniz rule determined by its two diagonal algebra maps. The source and target algebras
may differ, as may the two diagonal maps. -/
theorem matrixEntry_twistedLeibniz (F : A →ₐ[K] Matrix (Fin 2) (Fin 2) B)
    (φ ψ : A →ₐ[K] B) (hφ : ∀ a, F a 0 0 = φ a) (hψ : ∀ a, F a 1 1 = ψ a) (a c : A) :
    ((Matrix.entryLinearMap K B 0 1) ∘ₗ F.toLinearMap) (a * c) =
      φ a * ((Matrix.entryLinearMap K B 0 1) ∘ₗ F.toLinearMap) c +
        ((Matrix.entryLinearMap K B 0 1) ∘ₗ F.toLinearMap) a * ψ c := by
  simp only [LinearMap.comp_apply, Matrix.entryLinearMap_apply, AlgHom.toLinearMap_apply, map_mul,
    Matrix.mul_apply, Fin.sum_univ_two]
  rw [hφ, hψ]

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
