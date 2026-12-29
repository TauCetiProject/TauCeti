/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.RingTheory.DifferentialPolynomial.LambdaBracket.Jacobi

/-!
# The classical Heisenberg λ-bracket

Let `c` be a matrix over `k` with rows and columns indexed by `ι`. The *Heisenberg λ-bracket* on the
differential polynomials in the indeterminates `yᵢ`, `i : ι`, is the λ-bracket with
`{yᵢ_λ yⱼ} = c i j λ`. If `c` is symmetric, it satisfies skew-symmetry and the Jacobi identity. So
together with sesquilinearity and the Leibniz rules, which hold for the λ-bracket of any matrix, the
differential polynomials form a Poisson vertex algebra.

The example to have in mind is a Cartan subalgebra of a semisimple Lie algebra with basis `yᵢ` and
the matrix `c` of an invariant bilinear form on it.

## Main definitions

* `TauCeti.DifferentialPolynomial.heisenbergMatrix c`: the matrix of the Heisenberg λ-bracket. The
  bracket itself is `lambdaBracket (heisenbergMatrix c)`.

## Main results

* `TauCeti.DifferentialPolynomial.formalAdjoint_lambdaBracket_heisenbergMatrix`: skew-symmetry.
* `TauCeti.DifferentialPolynomial.lie_lambdaBracketAt_heisenbergMatrix`,
  `TauCeti.DifferentialPolynomial.coeff_lambdaBracket_heisenbergMatrix_jacobi`: the Jacobi identity.

## References

* A. Barakat, A. De Sole and V. G. Kac, *Poisson vertex algebras in the theory of Hamiltonian
  equations*, Jpn. J. Math. **4** (2009), 141–252.
-/

public section

noncomputable section

namespace TauCeti.DifferentialPolynomial

open Derivation.OperatorRing
open MvPolynomial (C C_mul X)
open OreExtension (coeff)

section Matrix

variable {k ι : Type*} [CommSemiring k]

/-- **The matrix of the Heisenberg λ-bracket**, with the entries `{yᵢ_λ yⱼ} = c i j λ`. The bracket
itself is `lambdaBracket (heisenbergMatrix c)`. -/
def heisenbergMatrix (c : Matrix ι ι k) : Matrix ι ι (deriv k ι).OperatorRing :=
  c.map (· • OreExtension.X)

@[simp]
theorem heisenbergMatrix_apply (c : Matrix ι ι k) (i j : ι) :
    heisenbergMatrix c i j = c i j • OreExtension.X :=
  (rfl)

/-- The matrix of the Heisenberg λ-bracket has constant coefficients. -/
theorem heisenbergMatrix_mem_adjoin (c : Matrix ι ι k) (i j : ι) :
    heisenbergMatrix c i j ∈ Algebra.adjoin k {OreExtension.X} :=
  Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _

end Matrix

variable {k ι : Type*} [CommRing k]

/-- The Heisenberg λ-bracket of two derivatives of indeterminates at a constant `l`:
`{yᵢ⁽ᵐ⁾_l yⱼ⁽ⁿ⁾} = c i j (-l)ᵐ lⁿ⁺¹`. -/
@[simp]
theorem lambdaBracketAt_heisenbergMatrix_X_X (c : Matrix ι ι k) (l : k) (p q : ι × ℕ) :
    lambdaBracketAt (heisenbergMatrix c) l (X p) (X q) =
      C (c p.1 q.1 * (-l) ^ p.2 * l ^ (q.2 + 1)) := by
  have h (n : ℕ) (r : k) : (fun f ↦ deriv k ι f + l • f)^[n] (C r) = C (l ^ n * r) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [MvPolynomial.smul_eq_C_mul, pow_succ', mul_assoc]
  have h0 : lambdaBracketAt (heisenbergMatrix c) l (X (p.1, 0)) (X (q.1, 0)) =
      C (c p.1 q.1 * l) := by
    simp [lambdaBracketAt_apply, MvPolynomial.smul_eq_C_mul]
  rw [lambdaBracketAt_X_X, ← lambdaBracketAt_X_zero_X_zero, h0, h, MvPolynomial.smul_eq_C_mul,
    ← C_mul]
  congr 1
  ring

/-- The matrix of the Heisenberg λ-bracket is skew-adjoint if and only if `c` is symmetric. -/
theorem formalAdjoint_heisenbergMatrix_iff {c : Matrix ι ι k} :
    (∀ i j, formalAdjoint (heisenbergMatrix c i j) = -heisenbergMatrix c j i) ↔ c.IsSymm := by
  refine ⟨fun h ↦ Matrix.IsSymm.ext fun i j ↦ ?_, fun hc i j ↦ by simp [hc.apply i j]⟩
  have h1 := congr(coeff $(h j i) 1)
  exact MvPolynomial.C_injective _ _ (by simpa [MvPolynomial.C_eq_smul_one] using h1)

/-- **Skew-symmetry of the Heisenberg λ-bracket**: `{b_λ a} = -{a_{-λ-∂} b}`. -/
theorem formalAdjoint_lambdaBracket_heisenbergMatrix {c : Matrix ι ι k} (hc : c.IsSymm)
    (a b : DifferentialPolynomial k ι) :
    formalAdjoint (lambdaBracket (heisenbergMatrix c) a b) =
      -lambdaBracket (heisenbergMatrix c) b a :=
  formalAdjoint_lambdaBracket (formalAdjoint_heisenbergMatrix_iff.2 hc) a b

/-- **The Jacobi identity for the Heisenberg λ-bracket** at constants `l` and `m`. -/
theorem lie_lambdaBracketAt_heisenbergMatrix {c : Matrix ι ι k} (hc : c.IsSymm) (l m : k)
    (a b : DifferentialPolynomial k ι) :
    ⁅lambdaBracketAt (heisenbergMatrix c) l a, lambdaBracketAt (heisenbergMatrix c) m b⁆ =
      lambdaBracketAt (heisenbergMatrix c) (l + m) (lambdaBracketAt (heisenbergMatrix c) l a b) :=
  lie_lambdaBracketAt (heisenbergMatrix_mem_adjoin c) (formalAdjoint_heisenbergMatrix_iff.2 hc)
    l m a b

/-- **The Jacobi identity for the coefficients of the Heisenberg λ-bracket.** -/
theorem coeff_lambdaBracket_heisenbergMatrix_jacobi {c : Matrix ι ι k} (hc : c.IsSymm) (m n : ℕ)
    (a b f : DifferentialPolynomial k ι) :
    coeff (lambdaBracket (heisenbergMatrix c) a
          (coeff (lambdaBracket (heisenbergMatrix c) b f) n)) m -
        coeff (lambdaBracket (heisenbergMatrix c) b
          (coeff (lambdaBracket (heisenbergMatrix c) a f) m)) n =
      ∑ p ∈ Finset.antidiagonal (m + n), p.2.choose n •
        coeff (lambdaBracket (heisenbergMatrix c)
          (coeff (lambdaBracket (heisenbergMatrix c) a b) p.1) f) p.2 :=
  coeff_lambdaBracket_jacobi (heisenbergMatrix_mem_adjoin c)
    (formalAdjoint_heisenbergMatrix_iff.2 hc) m n a b f

end TauCeti.DifferentialPolynomial
