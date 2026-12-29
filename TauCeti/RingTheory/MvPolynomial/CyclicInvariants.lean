/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RingTheory.MvPolynomial.Rescale
import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Cyclic invariants of the plane with opposite weights

For a primitive unit `ζ` of order `d`, the generator acts by `(u, v) ↦ (ζu, ζ⁻¹v)`.
The fixed monomials have exponents congruent modulo `d`. Factoring out the common
remainder gives the generators `u^d`, `v^d` and `uv` of the invariant algebra.
Their relation `u^d * v^d = (uv)^d` follows from `mul_pow`. This is the invariant
calculation for the cyclic quotient surface singularity of type `A_(d-1)`.

See P. Hacking and Y. Prokhorov, *Smoothable del Pezzo surfaces with quotient
singularities*, arXiv:0808.1550v2, p. 5.
-/

public section

open MvPolynomial

namespace IsPrimitiveRoot

variable {R : Type*} [CommSemiring R] [IsCancelMulZero R] {ζ : Rˣ} {d : ℕ}

/-- A polynomial fixed by the opposite scalings has congruent exponents on its support. -/
theorem modEq_of_rescale_inv_eq_self (hζ : IsPrimitiveRoot ζ d)
    {p : MvPolynomial (Fin 2) R} (hp : rescale ![(ζ : R), ↑ζ⁻¹] p = p)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ p.support) : m 0 ≡ m 1 [MOD d] := by
  have h := congrArg (fun q : MvPolynomial (Fin 2) R ↦ q.coeff m) hp
  rw [coeff_rescale, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two] at h
  rw [hζ.eq_orderOf, ← pow_eq_pow_iff_modEq, ← mul_inv_eq_one, ← inv_pow]
  apply Units.ext
  simpa using (mul_eq_right₀ (mem_support_iff.mp hm)).mp h

/-- The invariant algebra for the cyclic action with weights `(1, -1)` is generated
by the two pure powers and the product of the coordinates. -/
theorem equalizer_rescale_inv_eq_adjoin (hζ : IsPrimitiveRoot ζ d) :
    (rescale ![(ζ : R), ↑ζ⁻¹]).equalizer (AlgHom.id R _) =
      Algebra.adjoin R ({X 0 ^ d, X 1 ^ d, X 0 * X 1} : Set (MvPolynomial (Fin 2) R)) := by
  apply le_antisymm
  · intro p hp
    rw [AlgHom.mem_equalizer, AlgHom.id_apply] at hp
    rw [p.as_sum]
    apply Subalgebra.sum_mem
    intro m hm
    have he : m 0 % d = m 1 % d := hζ.modEq_of_rescale_inv_eq_self hp hm
    rw [monomial_fin_two, mul_assoc, ← algebraMap_eq]
    apply Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    have split (x : MvPolynomial (Fin 2) R) (i : ℕ) :
        x ^ i = x ^ (i % d) * (x ^ d) ^ (i / d) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [split (X 0) (m 0), split (X 1) (m 1), he, mul_mul_mul_comm, ← mul_pow]
    exact mul_mem (pow_mem (Algebra.subset_adjoin (by simp)) _)
      (mul_mem (pow_mem (Algebra.subset_adjoin (by simp)) _)
        (pow_mem (Algebra.subset_adjoin (by simp)) _))
  · apply Algebra.adjoin_le
    intro p hp
    rw [SetLike.mem_coe, AlgHom.mem_equalizer, AlgHom.id_apply]
    rcases hp with rfl | rfl | rfl
    · rw [map_pow, rescale_X, mul_pow, ← map_pow]
      simp [← Units.val_pow_eq_pow_val, hζ.pow_eq_one]
    · rw [map_pow, rescale_X, mul_pow, ← map_pow]
      simp [← Units.val_pow_eq_pow_val, inv_pow, hζ.pow_eq_one]
    · simp only [map_mul, rescale_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_mul_mul_comm, ← map_mul, Units.mul_inv, map_one, one_mul]

end IsPrimitiveRoot
