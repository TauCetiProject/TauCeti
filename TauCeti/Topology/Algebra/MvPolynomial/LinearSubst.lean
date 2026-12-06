/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Continuity of linear changes of variables

For a polynomial `p` in the variables `σ` over a topological commutative semiring `R`, each
coefficient of the linear change of variables `MvPolynomial.linearSubst M p` is a polynomial
function of the entries of the matrix `M`, hence continuous in `M`. Applied to the monomial basis
of the forms of a fixed degree, this says that the matrix coefficients of the representations of
the general linear group on forms, and so on symmetric powers of the standard representation, are
continuous; over a compact ring such as `ℤ_p` these are the continuous representations to which
the universal property of a completed group algebra applies.

## Main results

* `MvPolynomial.continuous_coeff_linearSubst`: `M ↦ (linearSubst M p).coeff s` is continuous.
-/

public section

open Matrix

namespace MvPolynomial

variable {σ R : Type*} [Fintype σ] [CommSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R]

/-- **The coefficients of a linear change of variables are continuous in the matrix.** Each
coefficient of `linearSubst M p` is the value at the entries of `M` of the corresponding
coefficient of the substitution by the generic matrix, whose entries are the variables of
`MvPolynomial (σ × σ) R`. -/
theorem continuous_coeff_linearSubst (p : MvPolynomial σ R) (s : σ →₀ ℕ) :
    Continuous fun M : Matrix σ σ R ↦ (linearSubst M p).coeff s := by
  -- The substitution by the generic matrix, over the polynomial ring in the matrix entries.
  let P := linearSubst (mvPolynomialX σ σ R) (map C p)
  have h (M : Matrix σ σ R) :
      (linearSubst M p).coeff s = eval (fun ij ↦ M ij.1 ij.2) (P.coeff s) := by
    let e : MvPolynomial (σ × σ) R →+* R := eval fun ij ↦ M ij.1 ij.2
    have hA : (mvPolynomialX σ σ R).map e = M := mvPolynomialX_map_eval₂ (RingHom.id R) M
    have hp : map e (map C p) = p := by
      rw [map_map]
      convert map_id p
      ext a
      simp [e]
    rw [← coeff_map e, map_linearSubst, hA, hp]
  simp_rw [h]
  exact (continuous_eval _).comp (continuous_pi fun ij ↦ continuous_id.matrix_elem ij.1 ij.2)

end MvPolynomial
