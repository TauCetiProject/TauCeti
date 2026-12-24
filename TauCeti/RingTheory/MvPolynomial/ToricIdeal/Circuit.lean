/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Graver.Basic
import TauCeti.Data.Finsupp.MonomialOrder.Basic
import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Reduced

/-!
# Circuits in reduced Gröbner bases

Over a nontrivial commutative ring, every circuit `c` of an integer matrix with finitely many
columns occurs, up to sign, in some reduced Gröbner basis of the toric ideal of the columns. It
suffices that every exponent below `c⁺` or `c⁻` in the order is supported in the support of `c`.

## Main statements

* `MonomialOrder.IsReducedGroebnerBasis.moveBinomial_mem_or_neg_mem_of_mem_circuits`: for such an
  order, the reduced Gröbner basis contains the binomial of `c` or of `-c`, and that of `c` if
  `c⁻ ≺ c⁺` (`MonomialOrder.IsReducedGroebnerBasis.moveBinomial_mem_of_mem_circuits`).
* `Matrix.exists_isReducedGroebnerBasis_of_mem_circuits`: for every circuit `c` there is a monomial
  order whose reduced Gröbner basis contains the binomial of `c` or of `-c`.

## References

* B. Sturmfels, *Gröbner Bases and Convex Polytopes*, University Lecture Series **8**, American
  Mathematical Society, 1996, Proposition 4.11: circuits lie in the union of the reduced bases.
* A. Conca, *A universal tale of determinants and Gröbner bases*, arXiv:2403.07098, (7), p. 5.
-/

public section

open MvPolynomial TauCeti Matrix Function
open scoped MonomialOrder

namespace MonomialOrder

variable {ι κ R : Type*} [Fintype ι] [CommRing R] [Nontrivial R] {m : MonomialOrder ι}
  {A : Matrix κ ι ℤ} {G : Set (MvPolynomial ι R)} {c : ι → ℤ}

/-- Let `c` be a circuit of `A` with `c⁻ ≺ c⁺`, and let every exponent below `c⁺` in the monomial
order be supported in the support of `c`. Then, over a nontrivial commutative ring, the binomial
`X^(c⁺) - X^(c⁻)` lies in the reduced Gröbner basis of the toric ideal of the columns of `A`. -/
theorem IsReducedGroebnerBasis.moveBinomial_mem_of_mem_circuits
    (hG : m.IsReducedGroebnerBasis G (toricIdeal R fun j i => A i j)) (hc : c ∈ A.circuits)
    (helim : ∀ a, a ≼[m] posExponent c → (a.support : Set ι) ⊆ support c)
    (hlt : posExponent (-c) ≺[m] posExponent c) : moveBinomial R c ∈ G := by
  -- `c⁺` is not a standard monomial, so some leading exponent of `G` divides it.
  have hnstd := mt hG.isGroebnerBasis.mem_standardMonomials_iff.2 <|
    m.notMem_standardMonomials_toricIdeal_of_mulVec_eq_zero (mulVec_eq_zero_of_mem_circuits hc) hlt
  push Not at hnstd
  obtain ⟨g, hg, -, hle⟩ := hnstd
  obtain ⟨w, hw, rfl, hdeg⟩ := hG.exists_mem_graverBasis_eq_moveBinomial hg
  -- The other exponent `w⁻` of this element is below `w⁺`.
  have hneg := m.le_degree <| posExponent_neg_mem_support_moveBinomial (R := R)
    (Matrix.ne_zero_of_mem_graverBasis hw)
  -- Both exponents are below `c⁺`, so they are supported in the support of `c`, and so is `w`.
  have hsupp : support w ⊆ support c := fun j hj ↦ by
    rcases lt_or_gt_of_ne (mem_support.1 hj) with hj | hj
    · exact helim _ (hneg.trans (m.toSyn_monotone hle)) (by simpa using hj)
    · exact helim _ (m.toSyn_monotone hle) (by simpa [hdeg] using hj)
  obtain ⟨t, rfl⟩ := Matrix.exists_eq_smul_of_mem_circuits hc
    (Matrix.mulVec_eq_zero_of_mem_graverBasis hw) hsupp
  -- The Graver element `t • c` is primitive, so `t = ± 1`; the sign `-1` contradicts `c⁻ ≺ c⁺`.
  rcases Int.isUnit_iff.1 (Matrix.isUnit_of_smul_mem_graverBasis hw) with rfl | rfl
  · rwa [one_smul] at hg
  · rw [hdeg, neg_smul, one_smul, neg_neg] at hneg
    exact (hlt.not_ge hneg).elim

/-- **Circuits in reduced Gröbner bases.** Let `c` be a circuit of `A` and let every exponent below
`c⁺` or below `c⁻` in the monomial order be supported in the support of `c`. Then, over a nontrivial
commutative ring, the reduced Gröbner basis of the toric ideal of the columns of `A` contains the
binomial of `c` or that of `-c`. -/
theorem IsReducedGroebnerBasis.moveBinomial_mem_or_neg_mem_of_mem_circuits
    (hG : m.IsReducedGroebnerBasis G (toricIdeal R fun j i => A i j)) (hc : c ∈ A.circuits)
    (helim : ∀ a, (a ≼[m] posExponent c ∨ a ≼[m] posExponent (-c)) →
      (a.support : Set ι) ⊆ support c) : moveBinomial R c ∈ G ∨ moveBinomial R (-c) ∈ G := by
  rcases lt_trichotomy (m.toSyn (posExponent (-c))) (m.toSyn (posExponent c)) with hlt | heq | hlt
  · exact .inl (hG.moveBinomial_mem_of_mem_circuits hc (fun a ha ↦ helim a (.inl ha)) hlt)
  · exact (Matrix.ne_zero_of_mem_circuits hc <|
      posExponent_neg_eq_posExponent_iff.1 (m.toSyn.injective heq)).elim
  · refine .inr (hG.moveBinomial_mem_of_mem_circuits (neg_mem_circuits_iff.2 hc) ?_ (by simpa))
    simpa only [Function.support_neg] using fun a ha ↦ helim a (.inr ha)

end MonomialOrder

namespace Matrix

variable {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ}

/-- **Every circuit lies in a reduced Gröbner basis, up to sign** (Sturmfels). Over a nontrivial
commutative ring `R`, for every circuit `c` of `A` there are a monomial order and a reduced Gröbner
basis for it of the toric ideal of the columns of `A` that contains the binomial of `c` or that of
`-c`. The ordered type of the monomial order can be taken in any universe `v`. -/
theorem exists_isReducedGroebnerBasis_of_mem_circuits.{v} (R : Type*) [CommRing R] [Nontrivial R]
    {c : ι → ℤ} (hc : c ∈ A.circuits) :
    ∃ (m : MonomialOrder.{_, v} ι) (G : Set (MvPolynomial ι R)),
      m.IsReducedGroebnerBasis G (toricIdeal R fun j i => A i j) ∧
        (moveBinomial R c ∈ G ∨ moveBinomial R (-c) ∈ G) := by
  obtain ⟨m⟩ : Nonempty (MonomialOrder.{_, v} ι) := MonomialOrder.nonempty_of_small
  -- Compare first the total degree in the variables outside the support of `c`.
  let w : ι → ℕ := fun i ↦ if c i = 0 then 1 else 0
  have ⟨G, hG⟩ := (m.weightRefinement w).exists_isReducedGroebnerBasis_toricIdeal R fun j i ↦ A i j
  refine ⟨_, G, hG, hG.moveBinomial_mem_or_neg_mem_of_mem_circuits hc fun a ha i hi ↦ ?_⟩
  have hwa : Finsupp.weight w a ≤ 0 := by
    rcases ha with ha | ha <;> refine (m.weight_le_of_weightRefinement_le w ha).trans_eq ?_ <;>
      simp +contextual [Finsupp.weight_eq_sum, w]
  exact mem_support.2 fun hci ↦ Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hi)
    (Nat.le_zero.1 ((Finsupp.le_weight w (by simp [w, hci]) a).trans hwa))

end Matrix
