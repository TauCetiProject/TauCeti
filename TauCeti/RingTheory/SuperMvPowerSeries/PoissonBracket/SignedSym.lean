/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Contraction
public import TauCeti.RingTheory.SuperMvPowerSeries.PoissonBracket.Basic

/-!
# The Poisson bracket with polynomial coefficients in the variables `q`

Let `G` be a parity grading of an `R`-module `V`, with bases `b p` of its pieces indexed by `α p`.
The basis vectors `q_i = b i.1 i.2`, for `i : Σ p, α p`, are variables of parity `i.1`, and the
free supercommutative algebra `TauCeti.SignedSym G` is the algebra of polynomials in them. Take
power series in variables `p_i` of the same parities `i.1`, with coefficients in `SignedSym G`
passed through its grade involution, and let the coefficient derivation in the label `i` be the
partial derivative `TauCeti.SignedSym.pderiv b i = ∂/∂q_i`.

This file checks that these partial derivatives meet the hypotheses of the Poisson bracket
`TauCeti.SuperMvPowerSeries.poissonBracket`: every polynomial has only finitely many nonzero
partial derivatives (`TauCeti.SignedSym.finite_setOf_pderiv_ne_zero`) and `∂/∂q_i`
has the parity `i.1` of `p_i` (`TauCeti.SignedSym.isHomogeneous_pderiv_fst`); the
Koszul-signed Leibniz rule is `TauCeti.SignedSym.pderiv_mul` and the supercommutativity of the
coefficients is `TauCeti.SignedSym.mul_eq_uzpow_smul_mul`. With weights `κ`, the bracket satisfies
the canonical relation `{p_i, q_j} = δ_ij κ_i`
(`TauCeti.SuperMvPowerSeries.poissonBracket_X_C_generator_basis`, split into the simp lemmas
`TauCeti.SuperMvPowerSeries.poissonBracket_X_C_generator_basis_self` and
`TauCeti.SuperMvPowerSeries.poissonBracket_X_C_generator_basis_of_ne`).

With the good Reeb orbits as labels and their covering multiplicities as weights, this is the
graded Poisson bracket of rational symplectic field theory (Eliashberg–Givental–Hofer, §2.2;
Latschev, §2.1).

## References

* Y. Eliashberg, A. Givental and H. Hofer, *Introduction to symplectic field theory*, Geom. Funct.
  Anal. (2000), Special Volume, Part II, 560–673, §2.2.
* J. Latschev, *Remarks on the rational SFT formalism*, arXiv:2212.01814, §2.1.
-/

public section

noncomputable section

namespace TauCeti

namespace SuperMvPowerSeries

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {G : InternalGrading R V (ZMod 2)}
  {α : ZMod 2 → Type*} (b : (p : ZMod 2) → Module.Basis (α p) R (G.piece p))

variable [LinearOrder (Σ p, α p)] (κ : (Σ p, α p) → R)

/-- The canonical relation `{p_i, q_i} = κ_i` for matching labels. -/
@[simp]
theorem poissonBracket_X_C_generator_basis_self (i : Σ p, α p) :
    poissonBracket Sigma.fst (signedSymPiece G) κ (SignedSym.pderiv b)
        (SignedSym.finite_setOf_pderiv_ne_zero b) (X _ _ i)
        (C _ _ (SignedSym.generator G (b i.1 i.2))) =
      algebraMap R _ (κ i) := by
  refine (poissonBracket_X_C _ (SignedSym.pderiv_one b) i _).trans ?_
  rw [SignedSym.pderiv_generator_basis_self, map_one, Algebra.algebraMap_eq_smul_one]

/-- The canonical relation `{p_i, q_j} = 0` for different labels `j ≠ i`. -/
@[simp]
theorem poissonBracket_X_C_generator_basis_of_ne {i j : Σ p, α p} (h : j ≠ i) :
    poissonBracket Sigma.fst (signedSymPiece G) κ (SignedSym.pderiv b)
        (SignedSym.finite_setOf_pderiv_ne_zero b) (X _ _ i)
        (C _ _ (SignedSym.generator G (b j.1 j.2))) =
      0 := by
  refine (poissonBracket_X_C _ (SignedSym.pderiv_one b) i _).trans ?_
  rw [SignedSym.pderiv_generator_basis_of_ne b h, map_zero, smul_zero]

/-- **The canonical relation** `{p_i, q_j} = δ_ij κ_i` of the Poisson bracket whose coefficient
derivations are the partial derivatives `∂/∂q_i` of the polynomials in the variables `q_j`. -/
theorem poissonBracket_X_C_generator_basis [DecidableEq (Σ p, α p)] (i j : Σ p, α p) :
    poissonBracket Sigma.fst (signedSymPiece G) κ (SignedSym.pderiv b)
        (SignedSym.finite_setOf_pderiv_ne_zero b) (X _ _ i)
        (C _ _ (SignedSym.generator G (b j.1 j.2))) =
      if j = i then algebraMap R _ (κ i) else 0 := by
  split_ifs with h
  · subst h
    exact poissonBracket_X_C_generator_basis_self b κ j
  · exact poissonBracket_X_C_generator_basis_of_ne b κ h

end SuperMvPowerSeries

end TauCeti
