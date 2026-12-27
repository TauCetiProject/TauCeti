/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.ZeroDimensional
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Finsupp

/-!
# Standard monomials in a finite exponent box

For each variable, find a pure power among the leading monomials of a Gröbner basis
and use its exponent as a strict upper bound. Filter the resulting box by divisibility
by *all* the leading monomials. A leading monomial of `1` makes the result empty,
even in zero variables.

* `MonomialOrder.IsGroebnerBasis.finite_quotient_iff_forall_exists_degree_eq_single`
  tests finiteness on the basis itself, using positive powers when no leading monomial
  is the unit.
* `MonomialOrder.IsGroebnerBasis.coe_standardMonomialsInBox_eq_iff` characterizes the
  bounds for which this search is exhaustive. The bounds may exceed the least powers.
* `MonomialOrder.IsGroebnerBasis.basisQuotientLex` numbers the resulting basis in
  increasing lexicographic order, independently of the order used for division.
  The coordinates of a test polynomial are the coefficients of its normal form.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed.,
  Propositions 12.5 and 12.7, pp. 450–451.
-/

public section

open MvPolynomial

namespace MonomialOrder

variable {σ R : Type*} {m : MonomialOrder σ}

section PurePowers

variable [CommSemiring R] {I : Ideal (MvPolynomial σ R)} {G : Set (MvPolynomial σ R)}
  (h : m.IsGroebnerBasis G I)

include h

/-- The standard monomials are empty exactly when a nonzero basis element has leading
monomial `1`. -/
theorem IsGroebnerBasis.standardMonomials_eq_empty_iff :
    m.standardMonomials I = ∅ ↔ ∃ g ∈ G, g ≠ 0 ∧ m.degree g = 0 := by
  constructor
  · intro he
    have hn : (0 : σ →₀ ℕ) ∉ m.standardMonomials I := by simp [he]
    rw [h.mem_standardMonomials_iff] at hn
    push Not at hn
    simpa using hn
  · rintro ⟨g, hg, hg₀, hd⟩
    exact Set.eq_empty_of_forall_notMem fun _ hc ↦
      h.mem_standardMonomials_iff.mp hc g hg hg₀ (by simp [hd])

/-- A power of `X i` is nonstandard precisely when a nonzero basis element has a
pure leading power of `X i` with no larger exponent. The exponent may be zero. -/
theorem IsGroebnerBasis.single_notMem_standardMonomials_iff {i : σ} {n : ℕ} :
    Finsupp.single i n ∉ m.standardMonomials I ↔
      ∃ k ≤ n, ∃ g ∈ G, g ≠ 0 ∧ m.degree g = Finsupp.single i k := by
  rw [h.mem_standardMonomials_iff]
  push Not
  constructor
  · rintro ⟨g, hg, hg₀, hle⟩
    obtain ⟨k, hk⟩ := Finsupp.support_subset_singleton'.mp
      ((Finsupp.support_mono hle).trans Finsupp.support_single_subset)
    rw [hk, Finsupp.single_le_single] at hle
    exact ⟨k, hle, g, hg, hg₀, hk⟩
  · rintro ⟨k, hkn, g, hg, hg₀, hk⟩
    exact ⟨g, hg, hg₀, hk.trans_le (Finsupp.single_le_single.mpr hkn)⟩

/-- All powers of a variable are standard exactly when the basis supplies no pure
leading power in that variable, including the zeroth power. -/
theorem IsGroebnerBasis.forall_single_mem_standardMonomials_iff (i : σ) :
    (∀ n, Finsupp.single i n ∈ m.standardMonomials I) ↔
      ¬ ∃ n, ∃ g ∈ G, g ≠ 0 ∧ m.degree g = Finsupp.single i n := by
  constructor
  · rintro hall ⟨n, g, hg, hg₀, hd⟩
    exact h.mem_standardMonomials_iff.mp (hall n) g hg hg₀ hd.le
  · intro hn n
    by_contra hns
    obtain ⟨k, _, hk⟩ := h.single_notMem_standardMonomials_iff.mp hns
    exact hn ⟨k, hk⟩

/-- In finitely many variables, it suffices to look for pure leading powers in a
Gröbner basis instead of the whole ideal. -/
theorem IsGroebnerBasis.finite_standardMonomials_iff_forall_exists_degree_eq_single [Finite σ] :
    (m.standardMonomials I).Finite ↔
      ∀ i, ∃ n, ∃ g ∈ G, g ≠ 0 ∧ m.degree g = Finsupp.single i n := by
  constructor
  · intro hf i
    by_contra hn
    exact (Set.infinite_range_of_injective (Finsupp.single_injective i)).not_finite
      (hf.subset (Set.range_subset_iff.mpr ((h.forall_single_mem_standardMonomials_iff i).mpr hn)))
  · intro hall
    apply m.finite_standardMonomials_of_forall_exists_degree_eq_single
    intro i
    obtain ⟨n, g, hg, hdeg⟩ := hall i
    exact ⟨n, g, h.subset hg, hdeg⟩

end PurePowers

/-- **Pure-power criterion for finite quotients.** In the absence of a unit leading
monomial, each variable must occur to a positive pure power as a leading monomial of
the given Gröbner basis, and this condition suffices. -/
theorem IsGroebnerBasis.finite_quotient_iff_forall_exists_degree_eq_single
    [Finite σ] [CommRing R] [Nontrivial R] {I : Ideal (MvPolynomial σ R)}
    {G : Set (MvPolynomial σ R)} (h : m.IsGroebnerBasis G I)
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (h₀ : ∀ g ∈ G, g ≠ 0 → m.degree g ≠ 0) :
    Module.Finite R (MvPolynomial σ R ⧸ I) ↔
      ∀ i, ∃ n > 0, ∃ g ∈ G, g ≠ 0 ∧ m.degree g = Finsupp.single i n := by
  rw [h.finite_quotient_iff hG, h.finite_standardMonomials_iff_forall_exists_degree_eq_single]
  refine forall_congr' fun i ↦ ⟨?_, ?_⟩
  · rintro ⟨n, g, hg, hg₀, hd⟩
    refine ⟨n, Nat.pos_of_ne_zero ?_, g, hg, hg₀, hd⟩
    rintro rfl
    exact h₀ g hg hg₀ (by simpa using hd)
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩

section Box

variable [Fintype σ] [CommSemiring R] {I : Ideal (MvPolynomial σ R)}
  {G : Finset (MvPolynomial σ R)} {d : σ → ℕ}

/-- Exponents in the box `c i < d i` divisible by none of the leading monomials
of the nonzero elements of `G`. The search only uses the supplied polynomials. -/
noncomputable def standardMonomialsInBox (m : MonomialOrder σ)
    (G : Finset (MvPolynomial σ R)) (d : σ → ℕ) : Finset (σ →₀ ℕ) := by
  classical
  exact (Finset.univ.finsupp fun i ↦ Finset.range (d i)).filter fun c ↦
    ∀ g ∈ G, g ≠ 0 → ¬ m.degree g ≤ c

@[simp]
theorem mem_standardMonomialsInBox {c : σ →₀ ℕ} :
    c ∈ m.standardMonomialsInBox G d ↔
      (∀ i, c i < d i) ∧ ∀ g ∈ G, g ≠ 0 → ¬ m.degree g ≤ c := by
  simp [standardMonomialsInBox, Finset.mem_finsupp_iff]

/-- With no variables and no divisors the unique empty exponent tuple survives. -/
@[simp]
theorem standardMonomialsInBox_empty_of_isEmpty [IsEmpty σ] (m : MonomialOrder σ)
    (d : σ → ℕ) :
    m.standardMonomialsInBox (∅ : Finset (MvPolynomial σ R)) d = {0} := by
  ext c
  simp [Subsingleton.elim c 0]

/-- A box captures the whole standard set iff each excluded axis point `X i ^ d i`
is divisible by a pure leading power from the basis. -/
theorem IsGroebnerBasis.coe_standardMonomialsInBox_eq_iff (h : m.IsGroebnerBasis ↑G I) :
    ↑(m.standardMonomialsInBox G d) = m.standardMonomials I ↔
      ∀ i, ∃ k ≤ d i, ∃ g ∈ G, g ≠ 0 ∧ m.degree g = Finsupp.single i k := by
  constructor
  · intro he i
    apply h.single_notMem_standardMonomials_iff.mp
    rw [← he, Finset.mem_coe, mem_standardMonomialsInBox]
    intro hm
    simpa using hm.1 i
  · intro hd
    ext c
    rw [Finset.mem_coe, mem_standardMonomialsInBox]
    refine ⟨fun hc ↦ h.mem_standardMonomials_iff.mpr hc.2, fun hc ↦
      ⟨fun i ↦ ?_, h.mem_standardMonomials_iff.mp hc⟩⟩
    exact lt_of_not_ge fun hle ↦ h.single_notMem_standardMonomials_iff.mpr (hd i)
      (m.isLowerSet_standardMonomials I (Finsupp.single_le_iff.mpr hle) hc)

/-- Standard monomials are finite iff filtering some exponent box recovers them all. -/
theorem IsGroebnerBasis.finite_standardMonomials_iff_exists_box (h : m.IsGroebnerBasis ↑G I) :
    (m.standardMonomials I).Finite ↔
      ∃ d, ↑(m.standardMonomialsInBox G d) = m.standardMonomials I := by
  constructor
  · intro hf
    choose d hd using h.finite_standardMonomials_iff_forall_exists_degree_eq_single.mp hf
    exact ⟨d, h.coe_standardMonomialsInBox_eq_iff.mpr fun i ↦ ⟨d i, le_rfl, hd i⟩⟩
  · rintro ⟨d, hd⟩
    rw [← hd]
    exact Finset.finite_toSet _

end Box

section Lex

variable [Fintype σ] [LinearOrder σ] {d : σ → ℕ}

section Enumeration

variable [CommSemiring R] {I : Ideal (MvPolynomial σ R)} {G : Finset (MvPolynomial σ R)}
  (m : MonomialOrder σ)

/-- Number the standard monomials in increasing lexicographic order by sorting the
filtered box. The monomial order `m` determining standardness need not be lexicographic. -/
noncomputable def standardMonomialEquivFin (hd :
    ↑(m.standardMonomialsInBox G d) = m.standardMonomials I) :
    m.standardMonomials I ≃ Fin (m.standardMonomialsInBox G d).card :=
  let s := m.standardMonomialsInBox G d
  (toLex.subtypeEquiv (p := fun c ↦ c ∈ m.standardMonomials I)
    (q := fun c ↦ c ∈ s.map toLex.toEmbedding) (by simp [s, ← hd])).trans
    ((s.map toLex.toEmbedding).orderIsoOfFin (Finset.card_map _)).symm.toEquiv

variable (hd : ↑(m.standardMonomialsInBox G d) = m.standardMonomials I)

/-- The exponent at index `j` is the `j`-th entry of the lexicographically sorted box
after filtering. -/
theorem toLex_standardMonomialEquivFin_symm_apply
    (j : Fin (m.standardMonomialsInBox G d).card) :
    toLex ((m.standardMonomialEquivFin hd).symm j : σ →₀ ℕ) =
      ((m.standardMonomialsInBox G d).map toLex.toEmbedding).orderEmbOfFin
        (Finset.card_map _) j := by
  simp [standardMonomialEquivFin]

/-- Increasing indices give lexicographically increasing exponent tuples. -/
theorem strictMono_toLex_standardMonomialEquivFin_symm :
    StrictMono fun j ↦ toLex ((m.standardMonomialEquivFin hd).symm j : σ →₀ ℕ) := by
  simp only [toLex_standardMonomialEquivFin_symm_apply]
  exact (Finset.orderEmbOfFin _ _).strictMono

end Enumeration

namespace IsGroebnerBasis

variable [CommRing R] {I : Ideal (MvPolynomial σ R)} {G : Finset (MvPolynomial σ R)}

/-- The standard monomial basis in increasing lexicographic order, indexed by the
size of the filtered box. -/
noncomputable def basisQuotientLex (h : m.IsGroebnerBasis ↑G I)
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hd : ↑(m.standardMonomialsInBox G d) = m.standardMonomials I) :
    Module.Basis (Fin (m.standardMonomialsInBox G d).card) R (MvPolynomial σ R ⧸ I) :=
  (h.basisQuotient hG).reindex (m.standardMonomialEquivFin hd)

variable (h : m.IsGroebnerBasis ↑G I) (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
  (hd : ↑(m.standardMonomialsInBox G d) = m.standardMonomials I)

@[simp]
theorem basisQuotientLex_apply (j : Fin (m.standardMonomialsInBox G d).card) :
    h.basisQuotientLex hG hd j =
      Ideal.Quotient.mk I (monomial ((m.standardMonomialEquivFin hd).symm j) 1) := by
  simp [basisQuotientLex]

/-- The coordinates of a residue class are the normal-form coefficients read in
increasing lexicographic order. -/
@[simp]
theorem basisQuotientLex_repr_mk (f : MvPolynomial σ R)
    (j : Fin (m.standardMonomialsInBox G d).card) :
    (h.basisQuotientLex hG hd).repr (Ideal.Quotient.mk I f) j =
      (h.normalForm hG f).coeff ((m.standardMonomialEquivFin hd).symm j) := by
  simp [basisQuotientLex]

end IsGroebnerBasis

end Lex

end MonomialOrder
