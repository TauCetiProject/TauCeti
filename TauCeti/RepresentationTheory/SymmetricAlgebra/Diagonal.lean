/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.Diagonal

/-!
# Invariants of diagonal actions in the symmetric algebra

Let a monoid `G` act on a module `M` diagonally in a basis `b`, so that `g • b i = χ i g • b i`. In
the coordinates of `b` the symmetric algebra `Sym M` is a polynomial ring, on which `g` rescales the
variables (`SymmetricAlgebra.equivMvPolynomial_map_of_apply_eq_smul`): it multiplies the monomial
with exponent vector `e` by `∏ᵢ χ i g ^ e i`. So, if nonzero scalars can be cancelled, the
invariants are the linear combinations of the invariant monomials. Without cancellation this fails:
over `ℤ/4` the sign `x ↦ -x` fixes `2x` but not `x`.

## Main results

* `Representation.ι_pow_mem_symmetricAlgebraInvariants`: a power of an eigenvector is invariant when
  the same power of its eigenvalues is `1`.
* `Representation.mem_symmetricAlgebraInvariants_iff_of_apply_eq_smul`: an element of `Sym M` is
  invariant exactly when each of its monomials is.
-/

public section

open MvPolynomial

namespace Representation

variable {R G M σ : Type*} [CommSemiring R] [Monoid G] [AddCommMonoid M] [Module R M]
  {ρ : Representation R G M} {b : Module.Basis σ R M} {χ : σ → G → R}

/-- If each `g` multiplies `v` by a scalar `c g` with `c g ^ n = 1`, the power `v ^ n` is an
invariant of the symmetric algebra. -/
theorem ι_pow_mem_symmetricAlgebraInvariants {v : M} {c : G → R} (h : ∀ g, ρ g v = c g • v) {n : ℕ}
    (hc : ∀ g, c g ^ n = 1) : SymmetricAlgebra.ι R M v ^ n ∈ ρ.symmetricAlgebraInvariants :=
  (ρ.mem_symmetricAlgebraInvariants _).2 fun g ↦ by
    rw [symmetricAlgebra_apply, map_pow, SymmetricAlgebra.map_apply_ι, h, map_smul, smul_pow, hc,
      one_smul]

/-- **The invariants of a diagonal action.** If each `g` multiplies the vectors `b i` of a basis by
`χ i g`, an element of the symmetric algebra is invariant exactly when each of its monomials is: the
exponents `e` of the monomials occurring in it satisfy `∏ᵢ χ i g ^ e i = 1` for all `g`. -/
theorem mem_symmetricAlgebraInvariants_iff_of_apply_eq_smul [IsCancelMulZero R]
    (h : ∀ g i, ρ g (b i) = χ i g • b i) {p : SymmetricAlgebra R M} :
    p ∈ ρ.symmetricAlgebraInvariants ↔
      ∀ e ∈ (SymmetricAlgebra.equivMvPolynomial b p).support, ∀ g,
        (e.prod fun i k ↦ χ i g ^ k) = 1 := by
  simp only [mem_symmetricAlgebraInvariants, symmetricAlgebra_apply,
    ← (SymmetricAlgebra.equivMvPolynomial b).injective.eq_iff,
    SymmetricAlgebra.equivMvPolynomial_map_of_apply_eq_smul b _ _ (h _), MvPolynomial.ext_iff,
    coeff_rescale, mem_support_iff]
  refine ⟨fun H e he g ↦ (mul_eq_right₀ he).1 (H g e), fun H g e ↦ ?_⟩
  by_cases he : (SymmetricAlgebra.equivMvPolynomial b p).coeff e = 0
  · rw [he, mul_zero]
  · rw [H e he g, one_mul]

end Representation
