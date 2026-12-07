/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced
import Mathlib.FieldTheory.Minpoly.Field
import TauCeti.Algebra.Polynomial.Coeff.ToMvPolynomial
import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.MonomialOrder

/-!
# Ideals in shape position for the lexicographic order

Let `I` be an ideal of `k[X_0, …, X_n]` over a field `k` whose quotient `A` is finite-dimensional,
and write `x_n` for the class of the last variable `X_n` in `A`. Order the monomials
lexicographically with `X_0 > X_1 > ⋯ > X_n`, so that `X_n` is the smallest variable.

`Ideal.exists_isReducedGroebnerBasis_lex_shape_iff_surjective_aeval`: if `I` is proper, then
`x_n` generates `A` as a `k`-algebra exactly when the reduced lexicographic Gröbner basis of `I`
has the *shape*
`{X_i - q_i(X_n) | i < n} ∪ {r(X_n)}`, with `r` monic of degree `dim A` and every `q_i` of degree
less than that of `r`.

Given that `x_n` generates `A`, take `r` the minimal polynomial of `x_n` and `q_i` the remainder
on division by `r` of a polynomial `p_i` with `p_i(x_n) = x_i`. The leading monomials of the shape
set are the `X_i` and `X_n ^ deg r`. A member of `I` whose leading monomial is divisible by none
of them is a polynomial in `X_n` alone of degree less than `deg r`, so it is zero; hence the shape
set is a Gröbner basis, and it is visibly reduced. Its standard monomials are the `X_n ^ e` with
`e < deg r`, so `deg r = dim A`.

This is the shape lemma of Sturmfels, *Solving Systems of Polynomial Equations*, Proposition 2.3,
once one knows that `x_n` generates `A`. That holds, for instance, when `I` has `dim A` points
over some field extension of `k`, with pairwise distinct last coordinates.

## References

* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, Proposition 2.3 and the paragraph before it.
-/

public section

open MvPolynomial MonomialOrder

namespace Ideal

variable {k : Type*} [Field k] {n : ℕ}

/-- For the lexicographic order on `Fin (n + 1)`, every power of the last variable lies below
every other variable. -/
private theorem single_last_lex_lt_single_castSucc (i : Fin n) (e : ℕ) :
    Finsupp.single (Fin.last n) e ≺[lex] Finsupp.single i.castSucc 1 := by
  rw [lex_lt_iff, Finsupp.Lex.lt_iff]
  refine ⟨i.castSucc, fun j hj ↦ ?_, ?_⟩
  · simp [hj.ne', (hj.trans (Fin.castSucc_lt_last i)).ne']
  · simp

/-- For the lexicographic order on `Fin (n + 1)`, the exponents below a power `X_n ^ e` of the
last variable are the powers `X_n ^ e'` with `e' ≤ e`. -/
private theorem eq_single_last_of_lex_le {c : Fin (n + 1) →₀ ℕ} {e : ℕ}
    (h : c ≼[lex] Finsupp.single (Fin.last n) e) :
    c = Finsupp.single (Fin.last n) (c (Fin.last n)) ∧ c (Fin.last n) ≤ e := by
  have hsupp : c.support ⊆ {Fin.last n} := by
    have := coe_support_subset_of_lex_le (IsUpperSet.Ici (Fin.last n)) h fun j hj ↦ by
      simpa using Finsupp.support_single_subset hj
    exact fun j hj ↦ by simpa [Fin.last_le_iff] using this hj
  have hc := Finsupp.support_subset_singleton.1 hsupp
  refine ⟨hc, not_lt.1 fun hlt ↦ ?_⟩
  rw [hc] at h
  refine not_lt.2 h ?_
  rw [lex_lt_iff, Finsupp.Lex.lt_iff]
  refine ⟨Fin.last n, fun j hj ↦ ?_, by simpa using hlt⟩
  simp [hj.ne]

/-- A polynomial in `X_0, …, X_n` whose lexicographic leading exponent is a power `X_n ^ e` of
the last variable is a polynomial of degree at most `e` in `X_n` alone. -/
private theorem exists_toMvPolynomial_eq_of_degree_eq {p : MvPolynomial (Fin (n + 1)) k} {e : ℕ}
    (hp : lex.degree p = Finsupp.single (Fin.last n) e) :
    ∃ s : Polynomial k, s.natDegree ≤ e ∧ s.toMvPolynomial (Fin.last n) = p := by
  classical
  have hle (c) (hc : c ∈ p.support) := eq_single_last_of_lex_le (hp ▸ lex.le_degree hc)
  refine ⟨∑ c ∈ p.support, Polynomial.monomial (c (Fin.last n)) (p.coeff c),
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun c hc ↦
      (Polynomial.natDegree_monomial_le _).trans (hle c hc).2, ?_⟩
  rw [map_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Polynomial.toMvPolynomial, Polynomial.aeval_monomial, algebraMap_eq,
    C_mul_X_pow_eq_monomial, ← (hle c hc).1]

/-- The polynomial `X_i - q(X_n)` has lexicographic leading monomial `X_i` with coefficient one. -/
private theorem degree_X_castSucc_sub_toMvPolynomial (i : Fin n) (q : Polynomial k) :
    lex.degree (X i.castSucc - q.toMvPolynomial (Fin.last n)) = Finsupp.single i.castSucc 1 ∧
      lex.Monic (X i.castSucc - q.toMvPolynomial (Fin.last n)) := by
  have hlt : lex.degree (q.toMvPolynomial (Fin.last n)) ≺[lex]
      lex.degree (X i.castSucc : MvPolynomial (Fin (n + 1)) k) := by
    rw [degree_toMvPolynomial, degree_X]
    exact single_last_lex_lt_single_castSucc i _
  exact ⟨(degree_sub_of_lt hlt).trans degree_X,
    (leadingCoeff_sub_of_lt hlt).trans leadingCoeff_X⟩

/-- The exponents of `X_i - q(X_n)`: the exponent of `X_i` and the exponents `X_n ^ e` with `e` an
exponent of `q`. -/
private theorem mem_support_X_castSucc_sub_toMvPolynomial {i : Fin n} {q : Polynomial k}
    {c : Fin (n + 1) →₀ ℕ} (hc : c ∈ (X i.castSucc - q.toMvPolynomial (Fin.last n)).support) :
    c = Finsupp.single i.castSucc 1 ∨ ∃ e ∈ q.support, c = Finsupp.single (Fin.last n) e := by
  classical
  rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc | hc
  · exact .inl (by simpa [support_X] using hc)
  · rw [Polynomial.support_toMvPolynomial, Finset.mem_map] at hc
    obtain ⟨e, he, rfl⟩ := hc
    exact .inr ⟨e, he, rfl⟩

/-- An exponent in `X_0, …, X_n` not involving `X_0, …, X_(n-1)` is a power of the last
variable. -/
private theorem eq_single_last_of_forall_castSucc {c : Fin (n + 1) →₀ ℕ}
    (h : ∀ i : Fin n, c i.castSucc = 0) : c = Finsupp.single (Fin.last n) (c (Fin.last n)) := by
  refine Finsupp.support_subset_singleton.1 fun j hj ↦ ?_
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · exact absurd (h i) (Finsupp.mem_support_iff.1 hj)
  · exact Finset.mem_singleton_self _

/-- The shape set `{r(X_n)} ∪ {X_i - q_i(X_n) | i < n}` is a reduced lexicographic Gröbner basis
of an ideal `I` containing it, when `r` is monic, every `q_i` has smaller degree, and every
nonzero polynomial in `X_n` alone lying in `I` has degree at least that of `r`. -/
private theorem isReducedGroebnerBasis_lex_shape_of_le_natDegree
    {I : Ideal (MvPolynomial (Fin (n + 1)) k)} {r : Polynomial k} {q : Fin n → Polynomial k}
    (hr : r.Monic) (hq : ∀ i, (q i).natDegree < r.natDegree)
    (hrI : r.toMvPolynomial (Fin.last n) ∈ I)
    (hqI : ∀ i, X i.castSucc - (q i).toMvPolynomial (Fin.last n) ∈ I)
    (hmin : ∀ s : Polynomial k, s ≠ 0 → s.toMvPolynomial (Fin.last n) ∈ I →
      r.natDegree ≤ s.natDegree) :
    lex.IsReducedGroebnerBasis (insert (r.toMvPolynomial (Fin.last n))
      (Set.range fun i ↦ X i.castSucc - (q i).toMvPolynomial (Fin.last n))) I := by
  have hdr := degree_toMvPolynomial lex r (Fin.last n)
  have hmonic : ∀ g ∈ insert (r.toMvPolynomial (Fin.last n))
      (Set.range fun i ↦ X i.castSucc - (q i).toMvPolynomial (Fin.last n)), lex.Monic g := by
    rintro g (rfl | ⟨i, rfl⟩)
    · exact monic_toMvPolynomial _ hr _
    · exact (degree_X_castSucc_sub_toMvPolynomial i (q i)).2
  refine ⟨(isGroebnerBasis_iff_forall_exists_degree_le_degree fun g hg _ ↦ ?_).2
    ⟨Set.insert_subset hrI (Set.range_subset_iff.2 hqI), fun p hp hp0 ↦ ?_⟩,
    fun g hg ↦ (hmonic g hg).ne_zero, hmonic, ?_⟩
  · exact (hmonic g hg).leadingCoeff_eq_one ▸ isUnit_one
  · -- A leading exponent involving some `X_i` with `i < n` is divisible by `X_i`; otherwise it is
    -- a power of `X_n`, and the polynomial is one in `X_n` alone, so `r(X_n)` divides it.
    by_cases h : ∃ i : Fin n, lex.degree p i.castSucc ≠ 0
    · obtain ⟨i, hi⟩ := h
      refine ⟨_, Set.mem_insert_of_mem _ ⟨i, rfl⟩,
        (hmonic _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)).ne_zero, ?_⟩
      rw [(degree_X_castSucc_sub_toMvPolynomial i (q i)).1, Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.2 hi
    · push Not at h
      have hc := eq_single_last_of_forall_castSucc h
      obtain ⟨s, hs, rfl⟩ := exists_toMvPolynomial_eq_of_degree_eq hc
      have hs0 : s ≠ 0 := by
        rintro rfl
        exact hp0 (map_zero _)
      refine ⟨_, Set.mem_insert _ _, (hmonic _ (Set.mem_insert _ _)).ne_zero, ?_⟩
      rw [hdr, hc, Finsupp.single_le_iff, Finsupp.single_eq_same]
      exact (hmin s hs0 hp).trans hs
  · -- The leading exponents are `X_i` and `X_n ^ deg r`; the other exponents of `X_i - q_i(X_n)`
    -- are powers of `X_n` below `deg r`, and those of `r(X_n)` are powers of `X_n`.
    rintro g hg c hc h hh hne hle
    rcases hh with rfl | ⟨j, rfl⟩
    · rcases hg with rfl | ⟨i, rfl⟩
      · exact hne rfl
      rw [hdr, Finsupp.single_le_iff] at hle
      rcases mem_support_X_castSucc_sub_toMvPolynomial hc with rfl | ⟨e, he, rfl⟩
      · have h0 : Finsupp.single i.castSucc 1 (Fin.last n) = 0 := by
          simp [(Fin.castSucc_lt_last i).ne']
        exact ((Nat.zero_le _).trans_lt (hq i)).not_ge (h0 ▸ hle)
      · rw [Finsupp.single_eq_same] at hle
        exact (hle.trans (Polynomial.le_natDegree_of_mem_supp e he)).not_gt (hq i)
    · rw [(degree_X_castSucc_sub_toMvPolynomial j (q j)).1, Finsupp.single_le_iff] at hle
      rcases hg with rfl | ⟨i, rfl⟩
      · rw [Polynomial.support_toMvPolynomial, Finset.mem_map] at hc
        obtain ⟨e, -, rfl⟩ := hc
        simp at hle
      · rcases mem_support_X_castSucc_sub_toMvPolynomial hc with rfl | ⟨e, -, rfl⟩
        · rcases eq_or_ne i j with rfl | hij
          · exact hne rfl
          · simp [Fin.castSucc_inj, hij] at hle
        · simp at hle

/-- If the shape set is a reduced lexicographic Gröbner basis of `I`, the quotient by `I` has
dimension `deg r`: its standard monomials are the `X_n ^ e` with `e < deg r`. -/
private theorem finrank_quotient_eq_natDegree_of_isReducedGroebnerBasis_lex_shape
    {I : Ideal (MvPolynomial (Fin (n + 1)) k)} {r : Polynomial k} {q : Fin n → Polynomial k}
    (hG : lex.IsReducedGroebnerBasis (insert (r.toMvPolynomial (Fin.last n))
      (Set.range fun i ↦ X i.castSucc - (q i).toMvPolynomial (Fin.last n))) I) :
    Module.finrank k (MvPolynomial (Fin (n + 1)) k ⧸ I) = r.natDegree := by
  have hdr := degree_toMvPolynomial lex r (Fin.last n)
  have hstd : lex.standardMonomials I = ↑((Finset.range r.natDegree).map
      ⟨Finsupp.single (Fin.last n), Finsupp.single_injective _⟩) := by
    ext c
    simp only [hG.isGroebnerBasis.mem_standardMonomials_iff, Finset.coe_map,
      Function.Embedding.coeFn_mk, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    constructor
    · intro hc
      have hci (i : Fin n) : c i.castSucc = 0 := by
        have hi : X i.castSucc - (q i).toMvPolynomial (Fin.last n) ∈
            insert (r.toMvPolynomial (Fin.last n))
              (Set.range fun i ↦ X i.castSucc - (q i).toMvPolynomial (Fin.last n)) :=
          Set.mem_insert_of_mem _ (Set.mem_range_self i)
        have := hc _ hi (hG.ne_zero _ hi)
        rw [(degree_X_castSucc_sub_toMvPolynomial i (q i)).1, Finsupp.single_le_iff] at this
        omega
      have hN := hc _ (Set.mem_insert _ _) (hG.ne_zero _ (Set.mem_insert _ _))
      rw [hdr, Finsupp.single_le_iff, not_le] at hN
      exact ⟨c (Fin.last n), hN, (eq_single_last_of_forall_castSucc hci).symm⟩
    · rintro ⟨e, he, rfl⟩ g hg -
      rcases hg with rfl | ⟨i, rfl⟩
      · rw [hdr, Finsupp.single_le_iff, Finsupp.single_eq_same]
        exact not_le.2 he
      · rw [(degree_X_castSucc_sub_toMvPolynomial i (q i)).1, Finsupp.single_le_iff]
        simp
  rw [Module.finrank_eq_nat_card_basis (hG.isGroebnerBasis.basisQuotient fun g hg _ ↦
    (hG.monic g hg).leadingCoeff_eq_one ▸ isUnit_one), hstd, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, Finset.card_map, Finset.card_range]

/-- In the quotient by `I`, a polynomial `s(X_i)` in one variable becomes `s(x_i)`. -/
private theorem mk_toMvPolynomial {σ : Type*} (I : Ideal (MvPolynomial σ k)) (s : Polynomial k)
    (i : σ) :
    Ideal.Quotient.mk I (s.toMvPolynomial i) = Polynomial.aeval (Ideal.Quotient.mk I (X i)) s := by
  rw [← Ideal.Quotient.mkₐ_eq_mk k, Polynomial.aeval_algHom_apply, Polynomial.toMvPolynomial]

/-- If the class of the last variable generates the finite-dimensional quotient by a proper ideal
`I`, then `I` has a reduced lexicographic Gröbner basis in shape position. -/
private theorem exists_isReducedGroebnerBasis_lex_shape_of_surjective
    {I : Ideal (MvPolynomial (Fin (n + 1)) k)} [Module.Finite k (MvPolynomial (Fin (n + 1)) k ⧸ I)]
    (hI : I ≠ ⊤)
    (hsurj :
      Function.Surjective (Polynomial.aeval (R := k) (Ideal.Quotient.mk I (X (Fin.last n))))) :
    ∃ (r : Polynomial k) (q : Fin n → Polynomial k),
      r.Monic ∧ (∀ i, (q i).natDegree < r.natDegree) ∧
      lex.IsReducedGroebnerBasis (insert (r.toMvPolynomial (Fin.last n))
        (Set.range fun i ↦ X i.castSucc - (q i).toMvPolynomial (Fin.last n))) I := by
  have : Nontrivial (MvPolynomial (Fin (n + 1)) k ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have hint : IsIntegral k (Ideal.Quotient.mk I (X (Fin.last n))) := .of_finite k _
  have hr0 := minpoly.natDegree_pos hint
  have hr1 : minpoly k (Ideal.Quotient.mk I (X (Fin.last n))) ≠ 1 := fun h ↦ by simp [h] at hr0
  -- Take `r` the minimal polynomial of `x_n`, and `q_i` the remainder of a preimage of `x_i`.
  choose p hp using fun i : Fin n ↦ hsurj (Ideal.Quotient.mk I (X i.castSucc))
  refine ⟨_, fun i ↦ p i %ₘ minpoly k (Ideal.Quotient.mk I (X (Fin.last n))), minpoly.monic hint,
    fun i ↦ Polynomial.natDegree_modByMonic_lt _ (minpoly.monic hint) hr1,
    isReducedGroebnerBasis_lex_shape_of_le_natDegree (minpoly.monic hint)
      (fun i ↦ Polynomial.natDegree_modByMonic_lt _ (minpoly.monic hint) hr1) ?_ (fun i ↦ ?_)
      fun s hs0 hs ↦ ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, mk_toMvPolynomial, minpoly.aeval]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, mk_toMvPolynomial,
      Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval k _), hp, sub_self]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, mk_toMvPolynomial] at hs
    exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero k _ hs0 hs)

/-- **Ideals in shape position.** Let `I` be a proper ideal of `k[X_0, …, X_n]` with
finite-dimensional quotient `A`, and `x_n` the class of the last variable in `A`. Then `x_n`
generates `A` as a `k`-algebra if and only if the reduced Gröbner basis of `I` for the
lexicographic order `X_0 > ⋯ > X_n` is `{X_i - q_i(X_n) | i < n} ∪ {r(X_n)}` for a monic `r` of
degree `dim A` and polynomials `q_i` of degree less than that of `r`. -/
theorem exists_isReducedGroebnerBasis_lex_shape_iff_surjective_aeval
    (I : Ideal (MvPolynomial (Fin (n + 1)) k)) [Module.Finite k (MvPolynomial (Fin (n + 1)) k ⧸ I)]
    (hI : I ≠ ⊤) :
    (∃ (r : Polynomial k) (q : Fin n → Polynomial k),
      r.Monic ∧ r.natDegree = Module.finrank k (MvPolynomial (Fin (n + 1)) k ⧸ I) ∧
      (∀ i, (q i).natDegree < r.natDegree) ∧
      lex.IsReducedGroebnerBasis
        (insert (Polynomial.aeval (X (Fin.last n)) r)
          (Set.range fun i : Fin n ↦ X i.castSucc - Polynomial.aeval (X (Fin.last n)) (q i)))
        I) ↔
      Function.Surjective (Polynomial.aeval (R := k) (Ideal.Quotient.mk I (X (Fin.last n)))) := by
  -- Work with `Polynomial.toMvPolynomial`, Mathlib's name for `Polynomial.aeval (X i)`.
  simp only [← Polynomial.toMvPolynomial.eq_1]
  constructor
  · rintro ⟨r, q, -, -, -, hG⟩
    rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_range_quotient_mk_X_eq_top,
      Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · -- `X_i - q_i(X_n) ∈ I` says `x_i = q_i(x_n)`.
      have hi := hG.isGroebnerBasis.subset (Set.mem_insert_of_mem _ (Set.mem_range_self i))
      rw [SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero,
        mk_toMvPolynomial] at hi
      exact ⟨q i, hi.symm⟩
    · exact ⟨Polynomial.X, Polynomial.aeval_X _⟩
  · intro hsurj
    obtain ⟨r, q, hr, hq, hG⟩ := exists_isReducedGroebnerBasis_lex_shape_of_surjective hI hsurj
    exact ⟨r, q, hr, (finrank_quotient_eq_natDegree_of_isReducedGroebnerBasis_lex_shape hG).symm,
      hq, hG⟩

end Ideal
