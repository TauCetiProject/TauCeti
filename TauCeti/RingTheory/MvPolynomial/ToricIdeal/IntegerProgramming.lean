/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.PosExponent
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.LinearCombination

/-!
# Standard monomials of toric ideals and integer programming

Let `a : ι → M` be a family in an additive commutative monoid and write `A u = ∑ i, u i • a i`
(`Finsupp.linearCombination ℕ a u`) for the exponent map. The *fibre* of an exponent
`u : ι →₀ ℕ` is the set of exponents `v` with `A v = A u`; for the columns `a j` of an integer
matrix, it is the set of nonnegative integer solutions `v` of the linear system `A v = A u`.

For every monomial order `m` and every nontrivial commutative ring `R`, an exponent is a standard
monomial of the toric ideal `TauCeti.toricIdeal R a` exactly when it is the `m`-least point of
its fibre. So every fibre contains exactly one standard monomial, and modulo the toric ideal the
normal form of `X^u` is the monomial `X^w` of the `m`-least point `w` of the fibre of `u`. If `m`
refines a cost function on exponents, for instance `u ↦ ∑ j, c j * u j` for a cost vector `c`,
then `w` is also a point of least cost in the fibre of `u`: reducing `X^u` to normal form solves
the integer program of minimising the cost over the fibre of `u`. This is the method of Conti and
Traverso.

## Main results

* `MonomialOrder.mem_standardMonomials_toricIdeal_iff`: over a nontrivial ring, the standard
  monomials of the toric ideal are the least points of their fibres.
* `MonomialOrder.notMem_standardMonomials_toricIdeal_of_mulVec_eq_zero`: over a nontrivial ring, if
  `A v = 0` and `v⁻ ≺ v⁺`, then `v⁺` is not standard for the columns of the integer matrix `A`.
* `MonomialOrder.exists_mem_standardMonomials_toricIdeal` and
  `MonomialOrder.eq_of_mem_standardMonomials_toricIdeal`: every fibre contains a standard
  monomial, and over a nontrivial ring at most one.
* `MonomialOrder.IsGroebnerBasis.normalForm_monomial_toricIdeal`: the normal form of `c X^u` is
  `c X^w` for the standard monomial `w` of the fibre of `u`.
* `MonomialOrder.IsGroebnerBasis.exists_normalForm_monomial_toricIdeal`: **the Conti–Traverso
  theorem**. If `m` refines a cost function, the normal form of `X^u` is `X^w` for a point `w` of
  the fibre of `u` that is `m`-least there and of least cost.

## References

* P. Conti and C. Traverso, *Buchberger algorithm and integer programming*, Applied Algebra,
  Algebraic Algorithms and Error-Correcting Codes (AAECC-9), Lecture Notes in Comput. Sci. 539,
  Springer, 1991, 130–139.
* B. Sturmfels, *Algebraic recipes for integer programming*, Trends in Optimization, Proc.
  Sympos. Appl. Math. 61, Amer. Math. Soc., 2004, Lemma 2.1 and Theorem 2.3.
-/

public section

open MvPolynomial TauCeti
open scoped Matrix MonomialOrder

namespace MonomialOrder

variable {ι M R : Type*} [AddCommMonoid M] [CommRing R] (m : MonomialOrder ι) {a : ι → M}

/-- **Standard monomials of a toric ideal are the least points of their fibres.** Over a
nontrivial commutative ring, an exponent `u` is a standard monomial of the toric ideal of `a` for
the monomial order `m` exactly when `m.toSyn u ≤ m.toSyn v` for every exponent `v` with
`A v = A u`, where `A v = ∑ i, v i • a i`. -/
theorem mem_standardMonomials_toricIdeal_iff [Nontrivial R] {u : ι →₀ ℕ} :
    u ∈ m.standardMonomials (toricIdeal R a) ↔
      ∀ v, Finsupp.linearCombination ℕ a v = Finsupp.linearCombination ℕ a u →
        m.toSyn u ≤ m.toSyn v := by
  classical
  rw [mem_standardMonomials_iff]
  refine ⟨fun hu v hv ↦ not_lt.1 fun hlt ↦ ?_, fun hu p hp hp0 hle ↦ ?_⟩
  · -- A point `v` of the fibre below `u` gives the element `X^u - X^v` of leading exponent `u`.
    have hne : monomial u (1 : R) ≠ monomial v 1 :=
      (monomial_left_injective one_ne_zero).ne fun huv ↦ hlt.ne' (congrArg m.toSyn huv)
    refine hu _ (monomial_sub_monomial_mem_toricIdeal hv.symm) (sub_ne_zero.2 hne) ?_
    exact (m.degree_monomial_sub_monomial_of_lt one_ne_zero 1 hlt).le
  · -- The leading exponent `d` of `p` has a smaller exponent `w` of `p` in its fibre, and then
    -- `u - d + w` is a point of the fibre of `u` below `u`.
    set d := m.degree p
    obtain ⟨w, hw, hwd, hA⟩ : ∃ w ∈ p.support, w ≠ d ∧
        Finsupp.linearCombination ℕ a w = Finsupp.linearCombination ℕ a d := by
      by_contra! H
      have hsum := mem_toricIdeal_iff_sum_coeff_eq_zero.1 hp d
      rw [Finset.sum_eq_single_of_mem d ?_ fun w hw hwd ↦ ?_] at hsum
      · exact m.coeff_degree_ne_zero_iff.2 hp0 hsum
      · exact Finset.mem_filter.2 ⟨m.degree_mem_support hp0, rfl⟩
      · rw [Finset.mem_filter] at hw
        exact (H w hw.1 hwd hw.2).elim
    have hlt : m.toSyn w < m.toSyn d := (m.le_degree hw).lt_of_ne (m.toSyn.injective.ne hwd)
    have hfib := hu (u - d + w) (by
      rw [map_add, hA, ← map_add, tsub_add_cancel_of_le hle])
    have hu' : m.toSyn u = m.toSyn (u - d) + m.toSyn d := by
      rw [← map_add, tsub_add_cancel_of_le hle]
    rw [hu', map_add] at hfib
    exact (not_le.2 hlt) (le_of_add_le_add_left hfib)

/-- Over a nontrivial commutative ring, if `A v = 0` and `v⁻ ≺ v⁺`, then the positive part `v⁺` is
not a standard monomial of the toric ideal of the columns of `A`. -/
theorem notMem_standardMonomials_toricIdeal_of_mulVec_eq_zero [Nontrivial R] [Fintype ι]
    {κ : Type*} {A : Matrix κ ι ℤ} {v : ι → ℤ} (hv : A *ᵥ v = 0)
    (hlt : posExponent (-v) ≺[m] posExponent v) :
    posExponent v ∉ m.standardMonomials (toricIdeal R fun j i => A i j) := fun h ↦
  hlt.not_ge <| m.mem_standardMonomials_toricIdeal_iff.1 h _
    (Matrix.linearCombination_posExponent_eq_iff_mulVec_eq_zero.2 hv).symm

/-- Over a nontrivial commutative ring, a fibre contains at most one standard monomial of the
toric ideal: two standard monomials `u`, `v` with `A u = A v` are equal. -/
theorem eq_of_mem_standardMonomials_toricIdeal [Nontrivial R] {u v : ι →₀ ℕ}
    (hu : u ∈ m.standardMonomials (toricIdeal R a)) (hv : v ∈ m.standardMonomials (toricIdeal R a))
    (h : Finsupp.linearCombination ℕ a u = Finsupp.linearCombination ℕ a v) : u = v :=
  m.toSyn.injective <| le_antisymm ((m.mem_standardMonomials_toricIdeal_iff).1 hu v h.symm)
    ((m.mem_standardMonomials_toricIdeal_iff).1 hv u h)

variable (R a) in
/-- Every fibre contains a standard monomial of the toric ideal: for every exponent `u` there is a
standard monomial `w` with `A w = A u`. -/
theorem exists_mem_standardMonomials_toricIdeal (u : ι →₀ ℕ) :
    ∃ w ∈ m.standardMonomials (toricIdeal R a),
      Finsupp.linearCombination ℕ a w = Finsupp.linearCombination ℕ a u := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨u, mem_standardMonomials_iff.2 fun _ _ hp0 ↦ (hp0 (Subsingleton.elim _ _)).elim, rfl⟩
  obtain ⟨w, hw, hmin⟩ := (InvImage.wf m.toSyn wellFounded_lt).has_min
    {v | Finsupp.linearCombination ℕ a v = Finsupp.linearCombination ℕ a u} ⟨u, rfl⟩
  exact ⟨w, (m.mem_standardMonomials_toricIdeal_iff).2 fun v hv ↦
    not_lt.1 (hmin v (hv.trans hw)), hw⟩

variable {m} {G : Set (MvPolynomial ι R)} (h : m.IsGroebnerBasis G (toricIdeal R a))
  (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))

include h hG

/-- Modulo the toric ideal, the normal form of `c X^u` is `c X^w` for the standard monomial `w` of
the fibre of `u`. -/
theorem IsGroebnerBasis.normalForm_monomial_toricIdeal {u w : ι →₀ ℕ}
    (hw : w ∈ m.standardMonomials (toricIdeal R a))
    (hwu : Finsupp.linearCombination ℕ a w = Finsupp.linearCombination ℕ a u) (c : R) :
    h.normalForm hG (monomial u c) = monomial w c := by
  refine (h.normalForm_eq_iff hG).2 ⟨(monomial_mem_restrictSupport R).2 (.inl hw), ?_⟩
  simpa [mul_sub, C_mul_monomial] using
    (toricIdeal R a).mul_mem_left (C c) (monomial_sub_monomial_mem_toricIdeal hwu.symm)

/-- **The Conti–Traverso theorem.** Let the monomial order `m` refine a cost function `cost` on
exponents, in the sense that `cost v < cost w` implies `m.toSyn v < m.toSyn w`; for instance
`cost u = ∑ j, c j * u j` for a cost vector `c` and an order `m` that compares this cost first.
Then modulo the toric ideal the normal form of `X^u` is `X^w` for an
exponent `w` of the fibre of `u` that is `m`-least in that fibre and has the least cost there. -/
theorem IsGroebnerBasis.exists_normalForm_monomial_toricIdeal {α : Type*} [LinearOrder α]
    {cost : (ι →₀ ℕ) → α} (hcost : ∀ v w, cost v < cost w → m.toSyn v < m.toSyn w)
    (u : ι →₀ ℕ) :
    ∃ w, Finsupp.linearCombination ℕ a w = Finsupp.linearCombination ℕ a u ∧
      (∀ v, Finsupp.linearCombination ℕ a v = Finsupp.linearCombination ℕ a u →
        m.toSyn w ≤ m.toSyn v) ∧
      (∀ v, Finsupp.linearCombination ℕ a v = Finsupp.linearCombination ℕ a u →
        cost w ≤ cost v) ∧
      h.normalForm hG (monomial u 1) = monomial w 1 := by
  obtain ⟨w, hw, hmin⟩ := (InvImage.wf m.toSyn wellFounded_lt).has_min
    {v | Finsupp.linearCombination ℕ a v = Finsupp.linearCombination ℕ a u} ⟨u, rfl⟩
  have hle (v) (hv : Finsupp.linearCombination ℕ a v = Finsupp.linearCombination ℕ a u) :
      m.toSyn w ≤ m.toSyn v :=
    not_lt.1 (hmin v hv)
  refine ⟨w, hw, hle, fun v hv ↦ not_lt.1 fun hlt ↦ (not_le.2 (hcost v w hlt)) (hle v hv), ?_⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  exact h.normalForm_monomial_toricIdeal hG
    ((m.mem_standardMonomials_toricIdeal_iff).2 fun v hv ↦ hle v (hv.trans hw)) hw 1

end MonomialOrder
