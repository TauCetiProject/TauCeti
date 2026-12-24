/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Graded.Dimension
public import Mathlib.Algebra.Polynomial.Laurent
import TauCeti.Algebra.Polynomial.Laurent.Basic

/-!
# The graded rank of a fixed-content quiver Hecke algebra over its centre

Let the colour set be finite and let `ν` be a content of height `n`. The fixed-content quiver
Hecke algebra `R(ν)` is free over the invariant fixed-content polynomial families
`Z(ν) = TauCeti.KLR.contentPolynomialInvariants ν k`, which form its centre
(`TauCeti.KLR.QuiverHeckeAlgebra.instIsCentralContentPolynomialInvariants`). This file computes
the graded rank: `R(ν)` has a basis over `Z(ν)` of homogeneous elements whose degrees have the
generating function
`∑_(w ∈ Sₙ, i ∈ Seq ν) q ^ deg(ψ_w e(i)) * ∏_j [ν j]_(q ^ (2 d_j))!`,
with `[m]_t! = ∏_(r < m) (1 + t + ⋯ + t ^ r)` the q-factorial
(`TauCeti.qFactorial`). As `[m]_(q ^ (2 d))! = q ^ (d m (m - 1) / 2) [m]_d!`, with `[m]_d!` the
symmetric quantum factorial at `q ^ d`, this equals
`∑_(i, w) q ^ deg(ψ_w e(i)) ∏_j q_j ^ (ν_j (ν_j - 1) / 2) [ν_j]_j!` in terms of symmetric
quantum factorials.

The basis consists of the normal forms `ψ_w y ^ a e(i)`, where for each sequence `i` the dot
monomials `y ^ a` run through a monomial basis of the polynomials over the invariants of the
Young subgroup of `i`
(`TauCeti.KLR.exists_basis_contentPolynomialInvariants_eq_single_prod_X_pow`). The statement
holds for all parameters; for homogeneous parameters, when the homogeneous pieces form a
decomposition of `R(ν)` and `Z(ν)` is graded with the dots in degree `2 d`, the generating
function is, over a nonzero ring, the graded rank of `R(ν)` over its centre.

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.exists_basis_contentPolynomialInvariants_mem_contentGradedPiece`:
  a homogeneous basis of `R(ν)` over `Z(ν)` with the generating function above.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Represent. Theory 13 (2009), 309–347, §2.3 (Theorem 2.9 and Corollary 2.10: the centre and the
  freeness of rank `(n!)²`, in the simply laced case).
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open LaurentPolynomial

universe u

variable {I : Type u} {k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (ν : I →₀ ℕ)

/-- **Graded rank of the fixed-content quiver Hecke algebra over its centre.** `R(ν)` has a
basis over the invariant fixed-content polynomial families `Z(ν)`, its centre, consisting of
homogeneous normal forms `ψ_w y ^ a e(i)`, whose degrees have the generating function
`∑_(w, i) q ^ deg(ψ_w e(i)) * ∏_j [ν j]_(q ^ (2 d_j))!`: the sum over permutations `w` and
sequences `i` of content `ν` of `q` raised to the degree of the crossing `ψ_w e(i)`, times the
q-factorials of the colour multiplicities in `q ^ (2 d_j)`. It holds for all parameters, over
every commutative ring, for any choice `ω` of reduced expressions. -/
theorem exists_basis_contentPolynomialInvariants_mem_contentGradedPiece
    (ω : Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (hω : ∀ w, (permCoxeterSystem ν.degree).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem ν.degree).wordProd (ω w) = w) :
    ∃ (κ : Type u) (_ : Fintype κ)
      (b : Module.Basis κ (contentPolynomialInvariants ν k)
        (isIdempotentElem_contentIdempotent (P := P) (n := ν.degree) ν).Corner)
      (d : κ → ℤ),
      (∀ x, ∃ (w : Equiv.Perm (Fin ν.degree)) (a : Fin ν.degree →₀ ℕ) (i : Seq ν),
        b x = contentBasisOfReducedWords P ν.degree ν
          ω hω hprod
          (w, a, Seq.equivSubtypeContent i)) ∧
      (∀ x, b x ∈ contentGradedPiece P ν (d x)) ∧
      ∑ x, (T (d x) : ℤ[T;T⁻¹]) =
        (∑ w : Equiv.Perm (Fin ν.degree), ∑ i : Seq ν, T (A.permutationDegree w i)) *
          ν.prod fun j m => qFactorial (T (2 * A.symmetrizer j : ℤ)) m := by
  obtain ⟨κ, _, bP, e, hbP, hgen⟩ :=
    exists_basis_contentPolynomialInvariants_eq_single_prod_X_pow.{0} k ν
  let a (x : Seq ν × κ) : Fin ν.degree →₀ ℕ := Finsupp.equivFunOnFinite.symm (e x)
  -- Expand `R(ν)` along crossings and compare it with the corner `e(ν) Rₙ e(ν)`.
  let E := (ContentQuiverHeckeAlgebra.crossingPolynomialFamilyEquiv P ω hω hprod).trans
    (ContentQuiverHeckeAlgebra.linearEquivCorner P ν)
  -- The basis vectors are fixed-content normal forms.
  have hb (x : Σ _ : Equiv.Perm (Fin ν.degree), Seq ν × κ) :
      (Pi.basis fun _ => bP).map E x =
        contentBasisOfReducedWords P ν.degree ν ω hω hprod
          (x.1, a x.2, Seq.equivSubtypeContent x.2.1) := by
    have hm : Finsupp.indicator Finset.univ (fun r _ => e x.2 r) = a x.2 := by
      ext r
      simp [a]
    rw [Module.Basis.map_apply, Pi.basis_apply, hbP, MvPolynomial.prod_X_pow, hm,
      LinearEquiv.trans_apply,
      ContentQuiverHeckeAlgebra.crossingPolynomialFamilyEquiv_single_single_monomial,
      ContentQuiverHeckeAlgebra.linearEquivCorner_apply,
      ContentQuiverHeckeAlgebra.algEquivCorner_basisOfReducedWords]
  refine ⟨_, inferInstance, (Pi.basis fun _ => bP).map E,
    fun x => A.permutationDegree x.1 x.2.1 +
      Finsupp.weight (fun r => 2 * A.symmetrizer (x.2.1 r)) (a x.2),
    fun x => ⟨x.1, a x.2, x.2.1, hb x⟩, fun x => ?_, ?_⟩
  · rw [hb]
    simpa only [Seq.coe_equivSubtypeContent_apply] using
      contentBasisOfReducedWords_mem_contentGradedPiece P ν.degree ν _ _ _
        (x.1, a x.2, Seq.equivSubtypeContent x.2.1)
  · simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← hgen _ (fun j => T (2 * A.symmetrizer j : ℤ)) i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [T_add, Finsupp.weight_eq_sum]
    push_cast
    rw [T_sum]
    refine congrArg _ (Finset.prod_congr rfl fun r _ => ?_)
    rw [T_pow]
    simp [a]

end TauCeti.KLR.QuiverHeckeAlgebra
