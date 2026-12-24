/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.GraverBasis
public import TauCeti.RingTheory.MvPolynomial.Binomial.Move
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced
public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.IntegerProgramming
import TauCeti.Algebra.Order.Sub.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.LinearCombination
import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Reduced

/-!
# Reduced Gröbner bases of toric ideals consist of Graver binomials

Over a commutative ring, every element `g` of a reduced monic Gröbner basis of a toric ideal is a
binomial `X^u - X^w`, where `u` is the leading exponent of `g` and `w` is a standard monomial in the
fibre of `u` (`MonomialOrder.IsReducedGroebnerBasis.exists_eq_monomial_sub_monomial_toricIdeal`).

For the columns of an integer matrix `A`, the two exponents of `g` have disjoint supports, so
`g = X^(v⁺) - X^(v⁻)` is the binomial `TauCeti.moveBinomial R v` of the move `v = u - w`, and `v`
lies in the Graver basis of `A`. This is Sturmfels' theorem that the universal Gröbner basis of a
toric ideal, the union of its reduced Gröbner bases over all monomial orders, is contained in its
Graver basis.

Over the zero ring a reduced Gröbner basis is empty, as its elements are nonzero, so the
statements hold over every commutative ring.

## Main statements

* `MonomialOrder.IsReducedGroebnerBasis.exists_mem_graverBasis_eq_moveBinomial`: for an integer
  matrix `A`, every element of a reduced Gröbner basis of the toric ideal of the columns of `A` is
  the binomial `X^(v⁺) - X^(v⁻)` of a Graver element `v` of `A`, with leading exponent `v⁺`.

## References

* B. Sturmfels, *Gröbner Bases and Convex Polytopes*, University Lecture Series **8**, American
  Mathematical Society, 1996, Chapter 4: the universal Gröbner basis of a toric ideal is contained
  in its Graver basis.
* B. Sturmfels, *Algebraic recipes for integer programming*, Trends in Optimization, Proc. Sympos.
  Appl. Math. 61, Amer. Math. Soc., 2004, Proposition 3.2.
* M. Drton, B. Sturmfels and S. Sullivant, *Lectures on Algebraic Statistics*, Oberwolfach
  Seminars **39**, Birkhäuser, 2009, Section 1.3.
-/

public section

open MvPolynomial TauCeti Matrix

namespace MonomialOrder

variable {ι R : Type*} [CommRing R] {m : MonomialOrder ι}
  {G : Set (MvPolynomial ι R)} {g : MvPolynomial ι R}

section Matrix

variable [Fintype ι] {κ : Type*} {A : Matrix κ ι ℤ}

/-- A move `v` of `A` whose positive part is the leading exponent of an element of a reduced
Gröbner basis of the toric ideal of the columns of `A`, and whose negative part is a standard
monomial, is a Graver element of `A`. -/
private theorem IsReducedGroebnerBasis.mem_graverBasis
    (hG : m.IsReducedGroebnerBasis G (toricIdeal R fun j i => A i j)) (hg : g ∈ G) {v : ι → ℤ}
    (hv : A *ᵥ v = 0) (hpos : posExponent v = m.degree g)
    (hneg : posExponent (-v) ∈ m.standardMonomials (toricIdeal R fun j i => A i j)) :
    v ∈ A.graverBasis := by
  have : Nontrivial R := nontrivial_of_ne _ _ (m.leadingCoeff_ne_zero_iff.2 (hG.ne_zero g hg))
  have hv0 : v ≠ 0 := fun h0 ↦ ne_degree_of_mem_standardMonomials hneg
    (hG.isGroebnerBasis.subset hg) (hG.ne_zero g hg) (by simp [← hpos, h0])
  refine Matrix.mem_graverBasis.2 ⟨hv0, hv, fun h h0 hA hhv ↦ ?_⟩
  have hle := isConformal_iff_toNat_le.1 hhv
  have hpu : posExponent h ≤ m.degree g := hpos ▸ fun j ↦ by simpa using (hle j).1
  have hnv : posExponent (-h) ≤ posExponent (-v) := fun j ↦ by simpa using (hle j).2
  have hnstd := isLowerSet_standardMonomials m _ hnv hneg
  have hfib := Matrix.linearCombination_posExponent_eq_iff_mulVec_eq_zero.2 hA
  -- The positive part of `h` is the leading exponent: otherwise it is a standard monomial in the
  -- fibre of the standard monomial `h⁻`, so `h⁺ = h⁻` and `h = 0`.
  obtain hpe | hpne := eq_or_ne (posExponent h) (m.degree g)
  · have hvfib := Matrix.linearCombination_posExponent_eq_iff_mulVec_eq_zero.2 hv
    rw [hpos] at hvfib
    have hne := m.eq_of_mem_standardMonomials_toricIdeal hnstd hneg
      (hfib.symm.trans (hpe ▸ hvfib))
    rw [← hpos] at hpe
    exact hhv.antisymm (isConformal_iff_toNat_le.2 fun j ↦ by
      simpa using And.intro (hpe.ge j) (hne.ge j))
  · have hpn := m.eq_of_mem_standardMonomials_toricIdeal
      (hG.mem_standardMonomials_of_lt_degree hg (hpu.lt_of_ne hpne)) hnstd hfib
    exact (h0 (posExponent_neg_eq_posExponent_iff.1 hpn.symm)).elim

/-- **Reduced Gröbner bases of toric ideals consist of Graver binomials** (Sturmfels). Over a
commutative ring, every element `g` of a reduced monic Gröbner basis of the toric ideal
of the columns of an integer matrix `A` is the binomial `X^(v⁺) - X^(v⁻)` of a Graver element `v`
of `A`, and its leading exponent is the positive part `v⁺` of `v`. -/
theorem IsReducedGroebnerBasis.exists_mem_graverBasis_eq_moveBinomial
    (hG : m.IsReducedGroebnerBasis G (toricIdeal R fun j i => A i j)) (hg : g ∈ G) :
    ∃ v ∈ A.graverBasis, g = moveBinomial R v ∧ m.degree g = posExponent v := by
  obtain ⟨w, hw, -, hfib, hgw⟩ := hG.exists_eq_monomial_sub_monomial_toricIdeal hg
  have hd := hG.degree_inf_eq_zero_toricIdeal hg hw hfib
  set u := m.degree g
  set v : ι → ℤ := fun j => (u j : ℤ) - w j
  have hvp : posExponent v = u :=
    Finsupp.ext fun j ↦ by
      simpa only [posExponent_apply, v, Int.toNat_sub, Finsupp.tsub_apply]
        using DFunLike.congr_fun (tsub_eq_left_of_inf_eq_zero hd) j
  have hvn : posExponent (-v) = w :=
    Finsupp.ext fun j ↦ by
      simpa only [posExponent_apply, Pi.neg_apply, v, neg_sub, Int.toNat_sub,
        Finsupp.tsub_apply]
        using DFunLike.congr_fun (tsub_eq_left_of_inf_eq_zero ((inf_comm _ _).trans hd)) j
  have hv : A *ᵥ v = 0 :=
    Matrix.linearCombination_posExponent_eq_iff_mulVec_eq_zero.1 (by rw [hvp, hvn, hfib])
  refine ⟨v, hG.mem_graverBasis hg hv hvp (hvn ▸ hw), ?_, hvp.symm⟩
  rw [moveBinomial_def, hvp, hvn, hgw]

end Matrix

end MonomialOrder
