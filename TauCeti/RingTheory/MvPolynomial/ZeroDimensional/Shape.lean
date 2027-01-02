/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced.Basic
import Mathlib.RingTheory.Adjoin.PowerBasis
import TauCeti.Algebra.Polynomial.Coeff.ToMvPolynomial
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Monogenic
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.PointCount
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.PrimitiveElement

/-!
# Ideals in shape position for the lexicographic order

Let `I` be a proper ideal of `k[X_0, …, X_n]` over a field `k`, with quotient `A`, and write `x_n`
for the class of the last variable `X_n` in `A`. Order the monomials lexicographically with
`X_0 > X_1 > ⋯ > X_n`, so that `X_n` is the smallest variable.

`Ideal.exists_isReducedGroebnerBasis_lex_shape_iff_isIntegral_and_aeval_mk_X_last_surjective`:
`x_n` is integral over `k` and generates `A` as a `k`-algebra exactly when the reduced
lexicographic Gröbner basis of `I` has the *shape* `{X_i - q_i(X_n) | i < n} ∪ {r(X_n)}`, with `r`
monic of natural degree `dim A` and every `q_i` of natural degree less than that of `r`. Then `A`
is finite-dimensional.

Given that `x_n` is integral and generates `A`, take `r` the minimal polynomial of `x_n`, whose
degree is `dim A` because the powers of `x_n` form a power basis of `A`, and `q_i` the remainder on
division by `r` of a polynomial `p_i` with `p_i(x_n) = x_i`. The leading monomials of the shape set
are the `X_i` and `X_n ^ deg r`. Let `p` be a nonzero member of `I`. If no `X_i` divides its leading
monomial, then that monomial is a power of `X_n`, so `p` is a polynomial `s(X_n)` in `X_n` alone,
with `s(x_n) = 0`; then `deg r ≤ deg s` and `X_n ^ deg r` divides the leading monomial `X_n ^ deg s`
of `p`. Hence the shape set is a Gröbner basis, and it is visibly reduced.

Conversely, `Ideal.isReducedGroebnerBasis_lex_shape_span`: for any monic `r` and any `q_i` of
smaller natural degree, the shape set is the reduced lexicographic Gröbner basis of the ideal it
generates. A polynomial `s(X_n)` lies in that ideal only when `r` divides `s`
(`Ideal.aeval_X_mem_iff_dvd_of_shape`), which takes the place of the minimal polynomial above.

`Ideal.exists_isReducedGroebnerBasis_lex_shape_iff_injOn_zeroLocus` is the shape lemma in terms of
points. Let `A` be finite-dimensional, and `K` a field extension of `k` over which `I` has at least
`dim A` points (by `card_algHom_le_finrank`, exactly `dim A`). Then the reduced lexicographic
Gröbner basis of `I` has the shape above exactly when these points have pairwise distinct last
coordinates. The points are the `k`-algebra maps `A → K`, so distinct last coordinates say that
`x_n` has distinct values under these maps; with at least `dim A` of them, this holds exactly
when `x_n` generates `A` (`Ideal.aeval_mk_surjective_iff_injOn_zeroLocus`), and `x_n` is integral
because `A` is finite-dimensional.

This is the shape lemma of Sturmfels, *Solving Systems of Polynomial Equations*, Proposition 2.3.
Sturmfels states it for a radical ideal over `ℚ` with points counted over `ℂ`; over a perfect
field `k` and a separably closed `K`, an ideal with finite-dimensional quotient has exactly
`dim A` points over `K` if and only if it is radical
(`TauCeti.card_zeroLocus_eq_finrank_iff_isRadical`). So over a perfect field the shape lemma holds
in Sturmfels's form, for radical ideals
(`Ideal.exists_isReducedGroebnerBasis_lex_shape_iff_injOn_zeroLocus_of_isRadical`). Over an
imperfect field radicality is not enough, and this characterises perfect fields
(`TauCeti.perfectField_iff_forall_exists_isReducedGroebnerBasis_lex_shape`).
Neither the count of points nor the finite dimension can be dropped from the reverse implication.
The ideal `(X_0 ^ 2, X_1)` of `k[X_0, X_1]` has a two-dimensional quotient and the single point
`0`, but `x_1 = 0` does not generate the quotient
(`TauCeti.not_exists_isReducedGroebnerBasis_lex_shape_span_X_sq_X`). The ideal `(X_0 - X_1)` has
the points `(t, t)` with pairwise distinct last coordinates, but its quotient `k[x_1]` is
infinite-dimensional and `x_1` is not integral.

Nor can properness be dropped when `n ≠ 0`. The unit ideal has the zero quotient and no points,
so the hypotheses on the points hold vacuously, but its reduced Gröbner basis is `{1}`
(`MonomialOrder.IsReducedGroebnerBasis.eq_singleton_one_iff`), which has the shape only for
`n = 0` (`TauCeti.exists_isReducedGroebnerBasis_lex_shape_top_iff`). Hence the shape lemma holds
for every ideal of `k[X_0, …, X_n]`, proper or not, exactly when `n = 0`
(`TauCeti.forall_exists_isReducedGroebnerBasis_lex_shape_iff_injOn_zeroLocus_iff`).

## References

* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, Proposition 2.3 and the paragraph before it.
-/

public section

open MvPolynomial MonomialOrder

namespace Ideal

variable {k : Type*} [Field k] {n : ℕ}

/-- No term of a member of the shape set `{r(X_n)} ∪ {X_i - q_i(X_n) | i < n}` is divisible by the
leading monomial of another member, when every `q_i` has smaller natural degree than `r`. -/
private theorem not_degree_le_lex_shape {r : Polynomial k} {q : Fin n → Polynomial k}
    (hq : ∀ i, (q i).natDegree < r.natDegree) :
    ∀ g ∈ insert (r.toMvPolynomial (Fin.last n))
        (Set.range fun i ↦ X i.castSucc - (q i).toMvPolynomial (Fin.last n)), ∀ c ∈ g.support,
      ∀ h ∈ insert (r.toMvPolynomial (Fin.last n))
        (Set.range fun i ↦ X i.castSucc - (q i).toMvPolynomial (Fin.last n)),
      h ≠ g → ¬ lex.degree h ≤ c := by
  classical
  have hdr := degree_toMvPolynomial lex r (Fin.last n)
  have hdq (i : Fin n) := lex_degree_X_sub_toMvPolynomial (Fin.castSucc_lt_last i) (q i)
  -- The leading exponents are those of the monomials `X_i` and `X_n ^ deg r`. The other
  -- exponents of `X_i - q_i(X_n)` are those of monomials `X_n ^ e` with `e < deg r`, and those
  -- of `r(X_n)` are those of powers of `X_n`.
  have hsub (i : Fin n) {c : Fin (n + 1) →₀ ℕ}
      (hc : c ∈ (X i.castSucc - (q i).toMvPolynomial (Fin.last n)).support) :
      c = Finsupp.single i.castSucc 1 ∨
        ∃ e ∈ (q i).support, Finsupp.single (Fin.last n) e = c := by
    rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc | hc
    · rw [support_X, Finset.mem_singleton] at hc
      exact .inl hc
    · exact .inr (Polynomial.mem_support_toMvPolynomial.1 hc)
  rintro g hg c hc h hh hne hle
  rcases hh with rfl | ⟨j, rfl⟩
  · rcases hg with rfl | ⟨i, rfl⟩
    · exact hne rfl
    rw [hdr, Finsupp.single_le_iff] at hle
    rcases hsub i hc with rfl | ⟨e, he, rfl⟩
    · have h0 : Finsupp.single i.castSucc 1 (Fin.last n) = 0 := by
        simp [(Fin.castSucc_lt_last i).ne']
      exact ((Nat.zero_le _).trans_lt (hq i)).not_ge (h0 ▸ hle)
    · rw [Finsupp.single_eq_same] at hle
      exact (hle.trans (Polynomial.le_natDegree_of_mem_supp e he)).not_gt (hq i)
  · rw [hdq j, Finsupp.single_le_iff] at hle
    rcases hg with rfl | ⟨i, rfl⟩
    · obtain ⟨e, -, rfl⟩ := Polynomial.mem_support_toMvPolynomial.1 hc
      simp at hle
    · rcases hsub i hc with rfl | ⟨e, -, rfl⟩
      · rcases eq_or_ne i j with rfl | hij
        · exact hne rfl
        · simp [Fin.castSucc_inj, hij] at hle
      · simp at hle

/-- The shape set `{r(X_n)} ∪ {X_i - q_i(X_n) | i < n}` is a reduced lexicographic Gröbner basis
of an ideal `I` containing it, when `r` is monic, every `q_i` has smaller natural degree, and every
nonzero polynomial in `X_n` alone lying in `I` has natural degree at least that of `r`. -/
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
  have hdq (i : Fin n) := lex_degree_X_sub_toMvPolynomial (Fin.castSucc_lt_last i) (q i)
  have hmonic : ∀ g ∈ insert (r.toMvPolynomial (Fin.last n))
      (Set.range fun i ↦ X i.castSucc - (q i).toMvPolynomial (Fin.last n)), lex.Monic g := by
    rintro g (rfl | ⟨i, rfl⟩)
    · exact lex.monic_toMvPolynomial_iff.2 hr
    · exact lex_monic_X_sub_toMvPolynomial (Fin.castSucc_lt_last i) (q i)
  refine ⟨(isGroebnerBasis_iff_forall_exists_degree_le_degree fun g hg _ ↦ ?_).2
    ⟨Set.insert_subset hrI (Set.range_subset_iff.2 hqI), fun p hp hp0 ↦ ?_⟩,
    fun g hg ↦ (hmonic g hg).ne_zero, hmonic, not_degree_le_lex_shape hq⟩
  · exact (hmonic g hg).leadingCoeff_eq_one ▸ isUnit_one
  · -- Either some `X_i` with `i < n` divides the leading monomial of `p`, or `p` is a polynomial
    -- `s(X_n)` in `X_n` alone, and then `deg r ≤ deg s`: the monomial `X_n ^ deg r` divides the
    -- leading monomial `X_n ^ deg s` of `p`.
    by_cases h : ∃ i : Fin n, lex.degree p i.castSucc ≠ 0
    · obtain ⟨i, hi⟩ := h
      refine ⟨_, Set.mem_insert_of_mem _ ⟨i, rfl⟩,
        (hmonic _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)).ne_zero, ?_⟩
      rw [hdq i, Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.2 hi
    · push Not at h
      have hc : lex.degree p = Finsupp.single (Fin.last n) (lex.degree p (Fin.last n)) := by
        refine Finsupp.support_subset_singleton.1 fun l hl ↦ ?_
        rcases Fin.eq_castSucc_or_eq_last l with ⟨i, rfl⟩ | rfl
        · exact absurd (h i) (Finsupp.mem_support_iff.1 hl)
        · exact Finset.mem_singleton_self _
      obtain ⟨s, hs, rfl⟩ :=
        (exists_toMvPolynomial_eq_iff_lex_degree_eq_single (fun b _ ↦ Fin.le_last b)).2 hc
      have hs0 : s ≠ 0 := by
        rintro rfl
        exact hp0 (map_zero _)
      refine ⟨_, Set.mem_insert _ _, (hmonic _ (Set.mem_insert _ _)).ne_zero, ?_⟩
      rw [hdr, hc, Finsupp.single_le_iff, Finsupp.single_eq_same]
      exact (hmin s hs0 hp).trans hs.le

/-- If the class `x_n` of the last variable is integral and generates the quotient `A` by a proper
ideal `I`, then `I` has a reduced lexicographic Gröbner basis in shape position, whose polynomial
in `X_n` alone is the minimal polynomial of `x_n`, of degree `dim A`. -/
private theorem exists_isReducedGroebnerBasis_lex_shape_of_surjective
    {I : Ideal (MvPolynomial (Fin (n + 1)) k)} (hI : I ≠ ⊤)
    (hint : IsIntegral k (Ideal.Quotient.mk I (X (Fin.last n))))
    (hsurj :
      Function.Surjective (Polynomial.aeval (R := k) (Ideal.Quotient.mk I (X (Fin.last n))))) :
    ∃ (r : Polynomial k) (q : Fin n → Polynomial k),
      r.Monic ∧ r.natDegree = Module.finrank k (MvPolynomial (Fin (n + 1)) k ⧸ I) ∧
      (∀ i, (q i).natDegree < r.natDegree) ∧
      lex.IsReducedGroebnerBasis (insert (r.toMvPolynomial (Fin.last n))
        (Set.range fun i ↦ X i.castSucc - (q i).toMvPolynomial (Fin.last n))) I := by
  have : Nontrivial (MvPolynomial (Fin (n + 1)) k ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  -- The powers of `x_n` below the degree of its minimal polynomial form a basis of the quotient.
  have hdim : (minpoly k (Ideal.Quotient.mk I (X (Fin.last n)))).natDegree =
      Module.finrank k (MvPolynomial (Fin (n + 1)) k ⧸ I) := by
    have hadj : Algebra.adjoin k {Ideal.Quotient.mk I (X (Fin.last n))} = ⊤ := by
      rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top]
      exact hsurj
    rw [(PowerBasis.ofAdjoinEqTop hint hadj).finrank, PowerBasis.ofAdjoinEqTop_dim]
  have hlt (s : Polynomial k) :=
    Polynomial.natDegree_modByMonic_lt s (minpoly.monic hint) (minpoly.ne_one k _)
  -- Take `r` the minimal polynomial of `x_n`, and `q_i` the remainder of a preimage of `x_i`.
  choose p hp using fun i : Fin n ↦ hsurj (Ideal.Quotient.mk I (X i.castSucc))
  refine ⟨_, fun i ↦ p i %ₘ minpoly k (Ideal.Quotient.mk I (X (Fin.last n))), minpoly.monic hint,
    hdim, fun i ↦ hlt (p i), isReducedGroebnerBasis_lex_shape_of_le_natDegree (minpoly.monic hint)
      (fun i ↦ hlt (p i)) ?_ (fun i ↦ ?_) fun s hs0 hs ↦ ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.mk_toMvPolynomial]
    exact minpoly.aeval k _
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, Ideal.Quotient.mk_toMvPolynomial,
      Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval k _), hp]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.mk_toMvPolynomial] at hs
    exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero k _ hs0 hs)

/-- **Ideals in shape position.** Let `I` be a proper ideal of `k[X_0, …, X_n]` with quotient `A`,
and `x_n` the class of the last variable in `A`. Then `x_n` is integral over `k` and generates `A`
as a `k`-algebra if and only if the reduced Gröbner basis of `I` for the lexicographic order
`X_0 > ⋯ > X_n` is `{X_i - q_i(X_n) | i < n} ∪ {r(X_n)}` for a monic `r` of natural degree `dim A`
and polynomials `q_i` of natural degree less than that of `r`. -/
theorem exists_isReducedGroebnerBasis_lex_shape_iff_isIntegral_and_aeval_mk_X_last_surjective
    (I : Ideal (MvPolynomial (Fin (n + 1)) k)) (hI : I ≠ ⊤) :
    (∃ (r : Polynomial k) (q : Fin n → Polynomial k),
      r.Monic ∧ r.natDegree = Module.finrank k (MvPolynomial (Fin (n + 1)) k ⧸ I) ∧
      (∀ i, (q i).natDegree < r.natDegree) ∧
      lex.IsReducedGroebnerBasis
        (insert (Polynomial.aeval (X (Fin.last n)) r)
          (Set.range fun i : Fin n ↦ X i.castSucc - Polynomial.aeval (X (Fin.last n)) (q i)))
        I) ↔
      IsIntegral k (Ideal.Quotient.mk I (X (Fin.last n))) ∧
        Function.Surjective (Polynomial.aeval (R := k) (Ideal.Quotient.mk I (X (Fin.last n)))) := by
  simp only [Polynomial.aeval_X_eq_toMvPolynomial]
  constructor
  · rintro ⟨r, q, hr, -, -, hG⟩
    -- `r(X_n) ∈ I` with `r` monic makes `x_n` integral, and `X_i - q_i(X_n) ∈ I` says
    -- `x_i = q_i(x_n)`.
    refine ⟨⟨r, hr, ?_⟩, (aeval_surjective_iff_forall_quotient_mk_X_mem_range _).2 fun j ↦ ?_⟩
    · rw [← Polynomial.aeval_def, ← Ideal.Quotient.mk_toMvPolynomial,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hG.isGroebnerBasis.subset (Set.mem_insert _ _)
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      · have hi := hG.isGroebnerBasis.subset (Set.mem_insert_of_mem _ (Set.mem_range_self i))
        rw [SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero,
          Ideal.Quotient.mk_toMvPolynomial] at hi
        exact ⟨q i, hi.symm⟩
      · exact ⟨Polynomial.X, Polynomial.aeval_X _⟩
  · rintro ⟨hint, hsurj⟩
    exact exists_isReducedGroebnerBasis_lex_shape_of_surjective hI hint hsurj

/-- **Shape position from the generators.** If `r` is monic and every `q_i` has smaller natural
degree, the shape set `{X_i - q_i(X_n) | i < n} ∪ {r(X_n)}` is the reduced Gröbner basis of the
ideal it generates, for the lexicographic order `X_0 > ⋯ > X_n`. -/
theorem isReducedGroebnerBasis_lex_shape_span {r : Polynomial k} {q : Fin n → Polynomial k}
    (hr : r.Monic) (hq : ∀ i, (q i).natDegree < r.natDegree) :
    lex.IsReducedGroebnerBasis
      (insert (Polynomial.aeval (X (Fin.last n)) r)
        (Set.range fun i : Fin n ↦ X i.castSucc - Polynomial.aeval (X (Fin.last n)) (q i)))
      (Ideal.span (insert (Polynomial.aeval (X (Fin.last n)) r)
        (Set.range fun i : Fin n ↦ X i.castSucc - Polynomial.aeval (X (Fin.last n)) (q i)) :
          Set (MvPolynomial (Fin (n + 1)) k))) := by
  -- Index the members `X_i - q_i(X_n)` by the variables other than `X_n`, as
  -- `Ideal.aeval_X_mem_iff_dvd_of_shape` does.
  set e := finSuccAboveEquiv (Fin.last n)
  have hG : (Set.range fun i : Fin n ↦
        (X i.castSucc - Polynomial.aeval (X (Fin.last n)) (q i) : MvPolynomial (Fin (n + 1)) k)) =
      Set.range fun i : {i // i ≠ Fin.last n} ↦
        X (i : Fin (n + 1)) - Polynomial.aeval (X (Fin.last n)) (q (e.symm i)) := by
    rw [← e.surjective.range_comp]
    simp only [Function.comp_def, Equiv.symm_apply_apply]
    simp [e, finSuccAboveEquiv_apply]
  simp only [Polynomial.aeval_X_eq_toMvPolynomial] at hG ⊢
  refine isReducedGroebnerBasis_lex_shape_of_le_natDegree hr hq (subset_span (Set.mem_insert _ _))
    (fun i ↦ subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) fun s hs hsI ↦ ?_
  -- A nonzero member `s(X_n)` of the ideal is a multiple of `r(X_n)`.
  rw [hG] at hsI
  simp only [← Polynomial.aeval_X_eq_toMvPolynomial] at hsI
  exact Polynomial.natDegree_le_of_dvd ((aeval_X_mem_iff_dvd_of_shape rfl).1 hsI) hs

/-- **The shape lemma.** Let `I` be a proper ideal of `k[X_0, …, X_n]` whose quotient `A` is
finite-dimensional, and `K` a field extension of `k` over which `I` has at least `dim A` points.
The reduced Gröbner basis of `I` for the lexicographic order `X_0 > ⋯ > X_n` is
`{X_i - q_i(X_n) | i < n} ∪ {r(X_n)}` for a monic `r` of natural degree `dim A` and polynomials
`q_i` of natural degree less than that of `r` if and only if the points of `I` over `K` have
pairwise distinct last coordinates. -/
theorem exists_isReducedGroebnerBasis_lex_shape_iff_injOn_zeroLocus {K : Type*} [Field K]
    [Algebra k K] (I : Ideal (MvPolynomial (Fin (n + 1)) k)) (hI : I ≠ ⊤)
    [Module.Finite k (MvPolynomial (Fin (n + 1)) k ⧸ I)]
    (hcard : Module.finrank k (MvPolynomial (Fin (n + 1)) k ⧸ I) ≤ Nat.card (zeroLocus K I)) :
    (∃ (r : Polynomial k) (q : Fin n → Polynomial k),
      r.Monic ∧ r.natDegree = Module.finrank k (MvPolynomial (Fin (n + 1)) k ⧸ I) ∧
      (∀ i, (q i).natDegree < r.natDegree) ∧
      lex.IsReducedGroebnerBasis
        (insert (Polynomial.aeval (X (Fin.last n)) r)
          (Set.range fun i : Fin n ↦ X i.castSucc - Polynomial.aeval (X (Fin.last n)) (q i)))
        I) ↔
      (zeroLocus K I).InjOn fun a ↦ a (Fin.last n) := by
  rw [exists_isReducedGroebnerBasis_lex_shape_iff_isIntegral_and_aeval_mk_X_last_surjective I hI,
    and_iff_right (IsIntegral.of_finite k _), I.aeval_mk_surjective_iff_injOn_zeroLocus _ hcard]
  simp only [aeval_X]

/-- **The shape lemma for radical ideals.** Let `k` be a perfect field, `I` a proper radical ideal
of `k[X_0, …, X_n]` whose quotient `A` is finite-dimensional, and `K` a separably closed field
extension of `k`. The reduced Gröbner basis of `I` for the lexicographic order `X_0 > ⋯ > X_n` is
`{X_i - q_i(X_n) | i < n} ∪ {r(X_n)}` for a monic `r` of natural degree `dim A` and polynomials
`q_i` of natural degree less than that of `r` if and only if the points of `I` over `K` have
pairwise distinct last coordinates. -/
theorem exists_isReducedGroebnerBasis_lex_shape_iff_injOn_zeroLocus_of_isRadical [PerfectField k]
    (K : Type*) [Field K] [IsSepClosed K] [Algebra k K] (I : Ideal (MvPolynomial (Fin (n + 1)) k))
    (hI : I ≠ ⊤) [Module.Finite k (MvPolynomial (Fin (n + 1)) k ⧸ I)] (hrad : I.IsRadical) :
    (∃ (r : Polynomial k) (q : Fin n → Polynomial k),
      r.Monic ∧ r.natDegree = Module.finrank k (MvPolynomial (Fin (n + 1)) k ⧸ I) ∧
      (∀ i, (q i).natDegree < r.natDegree) ∧
      lex.IsReducedGroebnerBasis
        (insert (Polynomial.aeval (X (Fin.last n)) r)
          (Set.range fun i : Fin n ↦ X i.castSucc - Polynomial.aeval (X (Fin.last n)) (q i)))
        I) ↔
      (zeroLocus K I).InjOn fun a ↦ a (Fin.last n) :=
  exists_isReducedGroebnerBasis_lex_shape_iff_injOn_zeroLocus I hI
    ((TauCeti.card_zeroLocus_eq_finrank_iff_isRadical K I).2 hrad).ge

end Ideal

namespace TauCeti

variable {k : Type*} [Field k] {n : ℕ}

/-- The unit ideal of `k[X_0, …, X_n]` has a reduced lexicographic Gröbner basis of the shape
`{X_i - q_i(X_n) | i < n} ∪ {r(X_n)}`, with `r` monic of natural degree `dim A` and every `q_i`
of smaller natural degree, if and only if `n = 0`. The quotient by the unit ideal is zero, so `r`
would have natural degree `0`, and for `n ≠ 0` no `q_i` can have smaller natural degree. -/
theorem exists_isReducedGroebnerBasis_lex_shape_top_iff :
    (∃ (r : Polynomial k) (q : Fin n → Polynomial k),
      r.Monic ∧
        r.natDegree = Module.finrank k
          (MvPolynomial (Fin (n + 1)) k ⧸ (⊤ : Ideal (MvPolynomial (Fin (n + 1)) k))) ∧
      (∀ i, (q i).natDegree < r.natDegree) ∧
      lex.IsReducedGroebnerBasis
        (insert (Polynomial.aeval (X (Fin.last n)) r)
          (Set.range fun i : Fin n ↦ X i.castSucc - Polynomial.aeval (X (Fin.last n)) (q i)))
        (⊤ : Ideal (MvPolynomial (Fin (n + 1)) k))) ↔
      n = 0 := by
  constructor
  · rintro ⟨r, q, -, hr, hq, -⟩
    rw [Module.finrank_zero_of_subsingleton] at hr
    by_contra hn
    exact Nat.not_lt_zero _ (hr ▸ hq ⟨0, Nat.pos_of_ne_zero hn⟩)
  · rintro rfl
    refine ⟨1, finZeroElim, Polynomial.monic_one, ?_, finZeroElim, ?_⟩ <;>
      simp [Module.finrank_zero_of_subsingleton]

/-- **Properness is needed in the shape lemma.** Properness cannot be dropped from
`Ideal.exists_isReducedGroebnerBasis_lex_shape_iff_injOn_zeroLocus` unless there is a single
variable: for any field extension `K` of `k`, the shape lemma holds for every ideal of
`k[X_0, …, X_n]` with finite-dimensional quotient and at least `dim A` points over `K`, the unit
ideal included, if and only if `n = 0`. The unit ideal has no points, so they vacuously have
distinct last coordinates, but for `n ≠ 0` its reduced basis `{1}` does not have the shape. -/
theorem forall_exists_isReducedGroebnerBasis_lex_shape_iff_injOn_zeroLocus_iff (K : Type*)
    [Field K] [Algebra k K] :
    (∀ (I : Ideal (MvPolynomial (Fin (n + 1)) k))
      [Module.Finite k (MvPolynomial (Fin (n + 1)) k ⧸ I)],
      Module.finrank k (MvPolynomial (Fin (n + 1)) k ⧸ I) ≤ Nat.card (zeroLocus K I) →
      ((∃ (r : Polynomial k) (q : Fin n → Polynomial k),
        r.Monic ∧ r.natDegree = Module.finrank k (MvPolynomial (Fin (n + 1)) k ⧸ I) ∧
        (∀ i, (q i).natDegree < r.natDegree) ∧
        lex.IsReducedGroebnerBasis
          (insert (Polynomial.aeval (X (Fin.last n)) r)
            (Set.range fun i : Fin n ↦ X i.castSucc - Polynomial.aeval (X (Fin.last n)) (q i)))
          I) ↔
        (zeroLocus K I).InjOn fun a ↦ a (Fin.last n))) ↔
      n = 0 := by
  refine ⟨fun h ↦ exists_isReducedGroebnerBasis_lex_shape_top_iff.1
    ((h ⊤ (by simp [Module.finrank_zero_of_subsingleton])).2 (by simp)), ?_⟩
  rintro rfl I _ hcard
  rcases eq_or_ne I ⊤ with rfl | hI
  · exact iff_of_true (exists_isReducedGroebnerBasis_lex_shape_top_iff.2 rfl) (by simp)
  · exact I.exists_isReducedGroebnerBasis_lex_shape_iff_injOn_zeroLocus hI hcard

end TauCeti
