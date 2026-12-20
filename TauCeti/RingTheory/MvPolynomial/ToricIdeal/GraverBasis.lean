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

/-!
# Reduced Gröbner bases of toric ideals consist of Graver binomials

Let `a : ι → M` be a family in an additive commutative monoid and write
`A u = ∑ i, u i • a i` (`Finsupp.linearCombination ℕ a u`) for the value of an exponent
`u : ι →₀ ℕ`. Over a commutative ring, every element `g` of a reduced monic Gröbner basis
of the toric ideal `TauCeti.toricIdeal R a` is a binomial `X^u - X^w`, where `u` is the leading
exponent of `g` and `w` is a standard monomial in the fibre of `u`. Indeed, `u` is not standard,
so it differs from `w`, and `g - (X^u - X^w)` lies in the toric ideal and is supported on the
standard monomials, as every exponent of `g` other than `u` is standard; such a polynomial is `0`.

For the columns of an integer matrix `A`, the two exponents of `g` have disjoint supports, so
`g = X^(v⁺) - X^(v⁻)` is the binomial `TauCeti.moveBinomial R v` of the move `v = u - w`, and `v`
lies in the Graver basis of `A`. This is Sturmfels' theorem that the universal Gröbner basis of a
toric ideal, the union of its reduced Gröbner bases over all monomial orders, is contained in its
Graver basis.

Over the zero ring a reduced Gröbner basis is empty, as its elements are nonzero, so the
statements hold over every commutative ring.

## Main statements

* `MonomialOrder.IsReducedGroebnerBasis.exists_eq_monomial_sub_monomial_toricIdeal`: an element
  `g` of a reduced Gröbner basis of the toric ideal is `X^u - X^w` for
  its leading exponent `u` and a standard monomial `w ≠ u` of the fibre of `u`.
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

section Monoid

variable {M : Type*} [AddCommMonoid M] {a : ι → M}

/-- **Reduced Gröbner bases of toric ideals consist of binomials.** Over a commutative ring, an
element `g` of a reduced monic Gröbner basis of the toric ideal of `a` is `X^u - X^w`,
where `u` is the leading exponent of `g` and `w ≠ u` is a standard monomial of the toric ideal with
`A w = A u`, for `A v = ∑ i, v i • a i`. -/
theorem IsReducedGroebnerBasis.exists_eq_monomial_sub_monomial_toricIdeal
    (hG : m.IsReducedGroebnerBasis G (toricIdeal R a)) (hg : g ∈ G) :
    ∃ w ∈ m.standardMonomials (toricIdeal R a), w ≠ m.degree g ∧
      Finsupp.linearCombination ℕ a w = Finsupp.linearCombination ℕ a (m.degree g) ∧
      g = monomial (m.degree g) 1 - monomial w 1 := by
  classical
  have hgI := hG.isGroebnerBasis.subset hg
  obtain ⟨w, hw, hwu⟩ := m.exists_mem_standardMonomials_toricIdeal R a (m.degree g)
  -- The leading exponent of `g` is not standard, so it differs from `w`.
  have hne : m.degree g ≠ w := fun h ↦
    mem_standardMonomials_iff.1 (h ▸ hw) g hgI (hG.ne_zero g hg) le_rfl
  -- `g - (X^u - X^w)` lies in the toric ideal and is supported on standard monomials, so it is `0`.
  refine ⟨w, hw, hne.symm, hwu, sub_eq_zero.1 <| Submodule.disjoint_def.1
    (disjoint_restrictSupport_standardMonomials m (toricIdeal R a)) _ ?_
    ((Submodule.restrictScalars_mem _ _ _).2
      (sub_mem hgI (monomial_sub_monomial_mem_toricIdeal hwu.symm)))⟩
  refine (mem_restrictSupport_iff R).2 fun c hc ↦ ?_
  rcases Finset.mem_union.1 (support_sub_monomial_sub_monomial_subset g _ w 1 hne
    (hG.monic g hg).coeff_degree hc) with hc | hc
  · exact hG.mem_standardMonomials_of_mem_support hg (Finset.mem_erase.1 hc).2
      (Finset.mem_erase.1 hc).1
  · exact Finset.mem_singleton.1 hc ▸ hw

end Monoid

/-- Over a cancellative monoid, the two exponents of an element `X^u - X^w` of a reduced Gröbner
basis of the toric ideal have disjoint supports: a common divisor `d ≠ 0` would make `u - d` and
`w - d` two distinct standard monomials of one fibre. -/
private theorem IsReducedGroebnerBasis.degree_inf_eq_zero_toricIdeal [Nontrivial R] {M : Type*}
    [AddCancelCommMonoid M] {a : ι → M} (hG : m.IsReducedGroebnerBasis G (toricIdeal R a))
    (hg : g ∈ G) {w : ι →₀ ℕ} (hw : w ∈ m.standardMonomials (toricIdeal R a))
    (hwu : w ≠ m.degree g)
    (hfib : Finsupp.linearCombination ℕ a w = Finsupp.linearCombination ℕ a (m.degree g)) :
    m.degree g ⊓ w = 0 := by
  set u := m.degree g
  set d := u ⊓ w
  by_contra hd
  have hdu : d ≤ u := inf_le_left
  have hdw : d ≤ w := inf_le_right
  have hlt : u - d < u := by
    simpa only [tsub_zero] using tsub_lt_tsub_left_of_le hdu (pos_of_ne_zero hd)
  have hfib' : Finsupp.linearCombination ℕ a (w - d) =
      Finsupp.linearCombination ℕ a (u - d) := by
    refine add_right_cancel (b := Finsupp.linearCombination ℕ a d) ?_
    rw [← map_add, ← map_add, tsub_add_cancel_of_le hdu, tsub_add_cancel_of_le hdw, hfib]
  have heq := m.eq_of_mem_standardMonomials_toricIdeal
    (isLowerSet_standardMonomials m _ tsub_le_self hw)
    (hG.mem_standardMonomials_of_lt_degree hg hlt) hfib'
  exact hwu ((tsub_left_inj hdw hdu).1 heq)

section Matrix

variable [Fintype ι] {κ : Type*} {A : Matrix κ ι ℤ}

/-- A move `v` of `A` whose positive part is the leading exponent of an element of a reduced
Gröbner basis of the toric ideal of the columns of `A`, and whose negative part is a standard
monomial, is a Graver element of `A`. -/
private theorem IsReducedGroebnerBasis.mem_graverBasis [Nontrivial R]
    (hG : m.IsReducedGroebnerBasis G (toricIdeal R fun j i => A i j)) (hg : g ∈ G) {v : ι → ℤ}
    (hv0 : v ≠ 0) (hv : A *ᵥ v = 0)
    (hpos : Finsupp.equivFunOnFinite.symm (fun j => (v j).toNat) = m.degree g)
    (hneg : Finsupp.equivFunOnFinite.symm (fun j => (-v j).toNat) ∈
      m.standardMonomials (toricIdeal R fun j i => A i j)) :
    v ∈ A.graverBasis := by
  refine Matrix.mem_graverBasis.2 ⟨hv0, hv, fun h h0 hA hhv ↦ ?_⟩
  set pp : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (h j).toNat
  set pn : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (-h j).toNat with pn_def
  have hle := isConformal_iff_toNat_le.1 hhv
  have hpu : pp ≤ m.degree g := hpos ▸ fun j ↦ by simpa [pp] using (hle j).1
  have hnv : pn ≤ Finsupp.equivFunOnFinite.symm fun j => (-v j).toNat := fun j ↦ by
    simp only [pn, Finsupp.coe_equivFunOnFinite_symm]
    exact (hle j).2
  have hnstd := isLowerSet_standardMonomials m _ hnv hneg
  have hfib : Finsupp.linearCombination ℕ (fun j i => A i j) pp =
      Finsupp.linearCombination ℕ (fun j i => A i j) pn :=
    Matrix.linearCombination_toNat_eq_iff_mulVec_eq_zero.2 hA
  -- The positive part of `h` is the leading exponent: otherwise it is a standard monomial in the
  -- fibre of the standard monomial `h⁻`, so `h⁺ = h⁻` and `h = 0`.
  obtain hpe | hpne := eq_or_ne pp (m.degree g)
  · have hvfib := Matrix.linearCombination_toNat_eq_iff_mulVec_eq_zero.2 hv
    rw [hpos] at hvfib
    have hne := m.eq_of_mem_standardMonomials_toricIdeal hnstd hneg
      (hfib.symm.trans (hpe ▸ hvfib))
    rw [← hpos] at hpe
    exact funext fun j ↦ by
      have h₁ := DFunLike.congr_fun hpe j
      have h₂ := DFunLike.congr_fun hne j
      simp only [pp, pn_def, Finsupp.coe_equivFunOnFinite_symm] at h₁ h₂
      omega
  · have hpn := m.eq_of_mem_standardMonomials_toricIdeal
      (hG.mem_standardMonomials_of_lt_degree hg (hpu.lt_of_ne hpne)) hnstd hfib
    exact (h0 (funext fun j ↦ by
      have h₁ := DFunLike.congr_fun hpn j
      simp only [pp, pn_def, Finsupp.coe_equivFunOnFinite_symm] at h₁
      simp only [Pi.zero_apply]
      omega)).elim

/-- **Reduced Gröbner bases of toric ideals consist of Graver binomials** (Sturmfels). Over a
commutative ring, every element `g` of a reduced monic Gröbner basis of the toric ideal
of the columns of an integer matrix `A` is the binomial `X^(v⁺) - X^(v⁻)` of a Graver element `v`
of `A`, and its leading exponent is the positive part `v⁺` of `v`. -/
theorem IsReducedGroebnerBasis.exists_mem_graverBasis_eq_moveBinomial
    (hG : m.IsReducedGroebnerBasis G (toricIdeal R fun j i => A i j)) (hg : g ∈ G) :
    ∃ v ∈ A.graverBasis, g = moveBinomial R v ∧
      m.degree g = Finsupp.equivFunOnFinite.symm fun j => (v j).toNat := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact (hG.ne_zero g hg (Subsingleton.elim _ _)).elim
  obtain ⟨w, hw, hwu, hfib, hgw⟩ := hG.exists_eq_monomial_sub_monomial_toricIdeal hg
  have hd := hG.degree_inf_eq_zero_toricIdeal hg hw hwu hfib
  set u := m.degree g
  set v : ι → ℤ := fun j => (u j : ℤ) - w j
  have hvp : Finsupp.equivFunOnFinite.symm (fun j => (v j).toNat) = u :=
    Finsupp.ext fun j ↦ by
      simpa only [Finsupp.coe_equivFunOnFinite_symm, v, Int.toNat_sub, Finsupp.tsub_apply]
        using DFunLike.congr_fun (tsub_eq_left_of_inf_eq_zero hd) j
  have hvn : Finsupp.equivFunOnFinite.symm (fun j => (-v j).toNat) = w :=
    Finsupp.ext fun j ↦ by
      simpa only [Finsupp.coe_equivFunOnFinite_symm, v, neg_sub, Int.toNat_sub,
        Finsupp.tsub_apply]
        using DFunLike.congr_fun (tsub_eq_left_of_inf_eq_zero ((inf_comm _ _).trans hd)) j
  have hv : A *ᵥ v = 0 :=
    Matrix.linearCombination_toNat_eq_iff_mulVec_eq_zero.1 (by rw [hvp, hvn, hfib])
  have hv0 : v ≠ 0 := fun h0 ↦ hwu (by rw [← hvn, ← hvp, h0]; simp)
  refine ⟨v, hG.mem_graverBasis hg hv0 hv hvp (hvn ▸ hw), ?_, hvp.symm⟩
  rw [moveBinomial_def, hvp, hvn, hgw]

end Matrix

end MonomialOrder
