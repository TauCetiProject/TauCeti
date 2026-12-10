/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Shape
import Mathlib.FieldTheory.KummerPolynomial
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.PointCount

/-!
# Zero-dimensional ideals over an imperfect field

Over a perfect field `k`, a zero-dimensional radical ideal `I` of `k[X_σ]` has exactly
`dim_k (k[X_σ] ⧸ I)` points in a separably closed extension of `k`
(`TauCeti.card_zeroLocus_eq_finrank_iff_isRadical`). This file shows that perfectness cannot be
dropped, and in fact characterises perfect fields by this count. The same holds for the shape
lemma in Sturmfels's form: over a perfect field, a proper radical ideal of `k[X_0, …, X_n]` with
finite-dimensional quotient whose points have pairwise distinct last coordinates has a reduced
lexicographic Gröbner basis `{X_i - q_i(X_n) | i < n} ∪ {r(X_n)}`
(`Ideal.exists_isReducedGroebnerBasis_lex_shape_iff_injOn_zeroLocus_of_isRadical`), and for
`n ≠ 0` this characterises perfect fields as well.

The witness is the ideal `(x ^ p - t)` in one variable, where `p` is the exponential
characteristic of `k` and `t ∈ k` is not a `p`-th power. Since `p` is prime, `x ^ p - t` is
irreducible (`irreducible_X_pow_sub_C_iff_of_prime`), so the ideal is maximal, and the quotient has
dimension `p`. Its points in any extension `K` of `k` are the `p`-th roots of `t` in `K`, and
there is at most one of them because the Frobenius map of `K` is injective.

## Main results

* `TauCeti.isMaximal_span_X_pow_sub_C_iff`: for a prime `p`, `(x ^ p - t)` is a maximal ideal of
  `k[x]` exactly when `t` is not a `p`-th power.
* `TauCeti.finrank_quotient_span_X_pow_sub_C`: the quotient `k[x] ⧸ (x ^ p - t)` has dimension `p`.
* `TauCeti.zeroLocus_span_X_pow_sub_C`: the points of `(x ^ p - t)` are the `p`-th roots of `t`.
* `TauCeti.subsingleton_zeroLocus_span_X_pow_sub_C` and `TauCeti.card_zeroLocus_span_X_pow_sub_C`:
  when `p` is the exponential characteristic, there is at most one point, and exactly one over a
  perfect field.
* `TauCeti.exists_isMaximal_card_zeroLocus_lt_finrank`: over an imperfect field, some maximal
  ideal of `k[x]` with finite-dimensional quotient has fewer points than the dimension of its
  quotient, in every extension of `k`.
* `TauCeti.perfectField_iff_forall_card_zeroLocus_eq_finrank`: `k` is perfect exactly when every
  radical ideal of `k[x]` with finite-dimensional quotient has as many points in a separably
  closed extension as the dimension of its quotient.

* `TauCeti.comap_aeval_span_X_pow_sub_C`: the ideal `(X_0 ^ p - t, X_1, …, X_n)` of
  `k[X_0, …, X_n]` is the preimage of `(x ^ p - t)` under `X_0 ↦ x`, `X_i ↦ 0` for `i ≠ 0`.
* `TauCeti.isMaximal_span_insert_X_pow_sub_C_iff`,
  `TauCeti.finrank_quotient_span_insert_X_pow_sub_C` and
  `TauCeti.subsingleton_zeroLocus_span_insert_X_pow_sub_C`: the facts above for the ideal
  `(X_0 ^ p - t, X_1, …, X_n)`, whose quotient is that of `(x ^ p - t)`.
* `TauCeti.not_exists_isReducedGroebnerBasis_lex_shape_span_insert_X_pow_sub_C`: for `n ≠ 0` and
  `1 < p`, that ideal has no reduced lexicographic Gröbner basis in shape position, since the
  class of `X_n` is `0` and does not generate the `p`-dimensional quotient.
* `TauCeti.exists_isMaximal_subsingleton_zeroLocus_not_exists_isReducedGroebnerBasis_lex_shape`:
  over an imperfect field and for `n ≠ 0`, some maximal ideal of `k[X_0, …, X_n]` with
  finite-dimensional quotient has at most one point in every extension of `k`, but no reduced
  lexicographic Gröbner basis in shape position.
* `TauCeti.perfectField_iff_forall_exists_isReducedGroebnerBasis_lex_shape`: for `n ≠ 0`, `k` is
  perfect exactly when the shape lemma holds for every proper radical ideal of `k[X_0, …, X_n]`
  with finite-dimensional quotient whose points in a separably closed extension have pairwise
  distinct last coordinates.

For example, over `𝔽_p(t)` the variable `t` is not a `p`-th power (`TauCeti.ratFunc_pow_ne_X`), so
the maximal ideal `(x ^ p - t)` has a `p`-dimensional quotient and a single point over an
algebraic closure. For `p = 2`, the maximal ideal `(x ^ 2 + t, y)` of `𝔽_2(t)[x, y]` likewise has
a single point over an algebraic closure, but no reduced lexicographic Gröbner basis in shape
position.

## References

* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, Proposition 2.1 (the count of points, over `ℚ`) and Proposition 2.3
  (the shape lemma, for radical ideals over `ℚ`).
-/

public section

namespace TauCeti

open MvPolynomial Module

variable {k : Type*} [Field k]

/-- `MvPolynomial.uniqueAlgEquiv` sends `x ^ p - t` to the univariate `X ^ p - C t`. -/
private theorem uniqueAlgEquiv_X_pow_sub_C (p : ℕ) (t : k) :
    uniqueAlgEquiv k Unit (X () ^ p - C t) = Polynomial.X ^ p - Polynomial.C t := by
  simp

/-- **`(x ^ p - t)` is a maximal ideal** of the one-variable polynomial ring over a field `k`,
for a prime `p`, exactly when `t` is not a `p`-th power in `k`. -/
theorem isMaximal_span_X_pow_sub_C_iff {p : ℕ} (hp : p.Prime) {t : k} :
    (Ideal.span {(X () ^ p - C t : MvPolynomial Unit k)}).IsMaximal ↔ ∀ b : k, b ^ p ≠ t := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient,
    (quotientSpanAlgEquivAdjoinRoot _).toMulEquiv.isField_congr, uniqueAlgEquiv_X_pow_sub_C,
    AdjoinRoot.isField_iff_irreducible, irreducible_X_pow_sub_C_iff_of_prime hp]

/-- The quotient of the one-variable polynomial ring by `(x ^ p - t)`, `p ≠ 0`, is
finite-dimensional. -/
theorem moduleFinite_quotient_span_X_pow_sub_C {p : ℕ} (hp : p ≠ 0) (t : k) :
    Module.Finite k (MvPolynomial Unit k ⧸ Ideal.span {(X () ^ p - C t : MvPolynomial Unit k)}) :=
  have := (Polynomial.monic_X_pow_sub_C t hp).finite_adjoinRoot
  .equiv ((quotientSpanAlgEquivAdjoinRoot _).trans
    (AdjoinRoot.algEquivOfEq k _ _ (uniqueAlgEquiv_X_pow_sub_C p t))).symm.toLinearEquiv

/-- The quotient of the one-variable polynomial ring by `(x ^ p - t)`, `p ≠ 0`, has dimension `p`
over `k`. -/
theorem finrank_quotient_span_X_pow_sub_C {p : ℕ} (hp : p ≠ 0) (t : k) :
    finrank k (MvPolynomial Unit k ⧸ Ideal.span {(X () ^ p - C t : MvPolynomial Unit k)}) = p := by
  rw [(quotientSpanAlgEquivAdjoinRoot _).toLinearEquiv.finrank_eq, uniqueAlgEquiv_X_pow_sub_C,
    (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow_sub_C t hp)).finrank,
    AdjoinRoot.powerBasis'_dim, Polynomial.natDegree_X_pow_sub_C]

/-- The points of `(x ^ p - t)` with coordinates in an extension `K` of `k` are the `p`-th roots
of `t` in `K`. -/
@[simp]
theorem zeroLocus_span_X_pow_sub_C (K : Type*) [Field K] [Algebra k K] (p : ℕ) (t : k) :
    zeroLocus K (Ideal.span {(X () ^ p - C t : MvPolynomial Unit k)}) =
      {a | a () ^ p = algebraMap k K t} := by
  ext a
  simp [zeroLocus_span, sub_eq_zero]

/-- When `p` is the exponential characteristic of `k`, the ideal `(x ^ p - t)` has at most one
point in any extension `K` of `k`: the Frobenius map of `K` is injective. -/
theorem subsingleton_zeroLocus_span_X_pow_sub_C (K : Type*) [Field K] [Algebra k K] (p : ℕ)
    [ExpChar k p] (t : k) :
    (zeroLocus K (Ideal.span {(X () ^ p - C t : MvPolynomial Unit k)})).Subsingleton := by
  have := expChar_of_injective_algebraMap (algebraMap k K).injective p
  rw [zeroLocus_span_X_pow_sub_C]
  intro a ha b hb
  funext u
  exact frobenius_inj K p (by simpa [frobenius_def] using ha.trans hb.symm)

/-- **Over a perfect field, `(x ^ p - t)` has exactly one point** when `p` is the exponential
characteristic of `k`: the unique `p`-th root of `t`. -/
theorem card_zeroLocus_span_X_pow_sub_C (K : Type*) [Field K] [PerfectField K] [Algebra k K]
    (p : ℕ) [ExpChar k p] (t : k) :
    Nat.card (zeroLocus K (Ideal.span {(X () ^ p - C t : MvPolynomial Unit k)})) = 1 := by
  have := expChar_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨b, hb⟩ := surjective_frobenius K p (algebraMap k K t)
  refine Nat.card_eq_one_iff_unique.2
    ⟨(subsingleton_zeroLocus_span_X_pow_sub_C K p t).coe_sort, ?_⟩
  exact ⟨⟨fun _ ↦ b, by simpa [zeroLocus_span_X_pow_sub_C, frobenius_def] using hb⟩⟩

/-- Over an imperfect field `k` of exponential characteristic `p`, the Frobenius map is not
surjective, so some `t ∈ k` is not a `p`-th power; then `p ≠ 1`, so `p` is prime. -/
private theorem prime_and_exists_forall_pow_ne (hk : ¬PerfectField k) (p : ℕ) [ExpChar k p] :
    p.Prime ∧ ∃ t : k, ∀ b : k, b ^ p ≠ t := by
  obtain ⟨t, ht⟩ : ∃ t : k, ∀ b : k, b ^ p ≠ t := by
    by_contra! h
    have : PerfectRing k p := .ofSurjective k p fun t ↦ by simpa [frobenius_def] using h t
    exact hk (PerfectRing.toPerfectField k p)
  exact ⟨(expChar_is_prime_or_one k p).resolve_right fun h ↦ ht t (by simp [h]), t, ht⟩

/-- **Over an imperfect field the count of points of a zero-dimensional radical ideal fails.**
If `k` is not perfect, the one-variable polynomial ring over `k` has a maximal ideal `I` with
finite-dimensional quotient that has fewer points than `dim_k (k[x] ⧸ I)` in every extension `K`
of `k`: take `I = (x ^ p - t)` with `p` the characteristic and `t` not a `p`-th power. -/
theorem exists_isMaximal_card_zeroLocus_lt_finrank (hk : ¬PerfectField k) :
    ∃ I : Ideal (MvPolynomial Unit k), I.IsMaximal ∧ Module.Finite k (MvPolynomial Unit k ⧸ I) ∧
      ∀ (K : Type*) [Field K] [Algebra k K],
        Nat.card (zeroLocus K I) < finrank k (MvPolynomial Unit k ⧸ I) := by
  obtain ⟨p, _⟩ := ExpChar.exists k
  obtain ⟨hp, t, ht⟩ := prime_and_exists_forall_pow_ne hk p
  refine ⟨_, (isMaximal_span_X_pow_sub_C_iff hp).2 ht,
    moduleFinite_quotient_span_X_pow_sub_C hp.ne_zero t, fun K _ _ ↦ ?_⟩
  rw [finrank_quotient_span_X_pow_sub_C hp.ne_zero]
  have := (subsingleton_zeroLocus_span_X_pow_sub_C K p t).coe_sort
  exact (Finite.card_le_one_iff_subsingleton.2 this).trans_lt hp.one_lt

/-- **A field is perfect exactly when zero-dimensional radical ideals have the expected number of
points.** A field `k` is perfect if and only if every radical ideal `I` of the one-variable
polynomial ring over `k` with finite-dimensional quotient has exactly `dim_k (k[x] ⧸ I)` points in
a separably closed extension `K` of `k`. -/
theorem perfectField_iff_forall_card_zeroLocus_eq_finrank (K : Type*) [Field K] [IsSepClosed K]
    [Algebra k K] :
    PerfectField k ↔ ∀ I : Ideal (MvPolynomial Unit k),
      Module.Finite k (MvPolynomial Unit k ⧸ I) → I.IsRadical →
        Nat.card (zeroLocus K I) = finrank k (MvPolynomial Unit k ⧸ I) := by
  refine ⟨fun _ I _ hI ↦ (card_zeroLocus_eq_finrank_iff_isRadical K I).2 hI, fun h ↦ ?_⟩
  by_contra hk
  obtain ⟨I, hmax, hfin, hlt⟩ := exists_isMaximal_card_zeroLocus_lt_finrank hk
  exact (hlt K).ne (h I hfin hmax.isPrime.isRadical)

section Shape

variable {n : ℕ}

/-- The ideal `(X_0 ^ p - t, X_1, …, X_n)` of `k[X_0, …, X_n]` is the preimage of `(x ^ p - t)`
under the map `k[X_0, …, X_n] → k[x]` sending `X_0` to `x` and the other variables to `0`. -/
theorem comap_aeval_span_X_pow_sub_C (p : ℕ) (t : k) :
    (Ideal.span {(X () ^ p - C t : MvPolynomial Unit k)}).comap
        (aeval (Pi.single 0 (X ()) : Fin (n + 1) → MvPolynomial Unit k)) =
      Ideal.span (insert (X 0 ^ p - C t) (X '' {i | i ≠ 0})) := by
  set π := aeval (R := k) (Pi.single 0 (X ()) : Fin (n + 1) → MvPolynomial Unit k)
  set ι := rename (R := k) fun _ : Unit ↦ (0 : Fin (n + 1))
  set J : Ideal (MvPolynomial (Fin (n + 1)) k) :=
    Ideal.span (insert (X 0 ^ p - C t) (X '' {i | i ≠ 0}))
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.2 ?_)
  · -- Modulo the variables `X_i`, `i ≠ 0`, the polynomial `f` agrees with `ι (π f)`, a polynomial
    -- in `X_0` alone that is a multiple of `X_0 ^ p - t`.
    have hcomp : (Ideal.Quotient.mkₐ k J).comp (ι.comp π) = Ideal.Quotient.mkₐ k J := by
      refine algHom_ext fun i ↦ ?_
      rcases eq_or_ne i 0 with rfl | hi
      · simp [π, ι]
      · simp only [AlgHom.comp_apply, aeval_X, π, Pi.single_eq_of_ne hi, map_zero,
          Ideal.Quotient.mkₐ_eq_mk]
        exact (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_image_of_mem X hi)))).symm
    have h₁ : ι (π f) ∈ J := by
      have h := Ideal.mem_map_of_mem ι (Ideal.mem_comap.1 hf)
      rw [Ideal.map_span, Set.image_singleton] at h
      refine Ideal.span_le.2 ?_ h
      simpa [ι] using Ideal.subset_span (Set.mem_insert _ _)
    have h₂ : f - ι (π f) ∈ J := Ideal.Quotient.eq.1 congr($hcomp.symm f)
    simpa using J.add_mem h₂ h₁
  · rintro _ (rfl | ⟨i, hi, rfl⟩)
    · simp [π]
    · simp [π, hi.out]

/-- The map `k[X_0, …, X_n] → k[x]` sending `X_0` to `x` and the other variables to `0` is
surjective. -/
private theorem aeval_single_zero_X_surjective :
    Function.Surjective (aeval (R := k) (Pi.single 0 (X ()) : Fin (n + 1) → MvPolynomial Unit k)) :=
  fun g ↦ ⟨rename (fun _ ↦ 0) g, by
    simp only [aeval_rename, Function.comp_def, Pi.single_eq_same]
    exact aeval_X_left_apply g⟩

/-- The quotient of `k[X_0, …, X_n]` by `(X_0 ^ p - t, X_1, …, X_n)` is the quotient of `k[x]` by
`(x ^ p - t)`. -/
private noncomputable def quotientSpanInsertXPowSubCAlgEquiv (p : ℕ) (t : k) :
    (MvPolynomial (Fin (n + 1)) k ⧸
      Ideal.span (insert (X 0 ^ p - C t : MvPolynomial (Fin (n + 1)) k) (X '' {i | i ≠ 0}))) ≃ₐ[k]
      MvPolynomial Unit k ⧸ Ideal.span {(X () ^ p - C t : MvPolynomial Unit k)} :=
  (Ideal.quotientEquivAlgOfEq k (by
    rw [← comap_aeval_span_X_pow_sub_C]
    ext f
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem])).trans
  (Ideal.quotientKerAlgEquivOfSurjective
    (f := (Ideal.Quotient.mkₐ k _).comp
      (aeval (R := k) (Pi.single 0 (X ()) : Fin (n + 1) → MvPolynomial Unit k)))
    ((Ideal.Quotient.mkₐ_surjective k _).comp aeval_single_zero_X_surjective))

/-- **`(X_0 ^ p - t, X_1, …, X_n)` is a maximal ideal** of `k[X_0, …, X_n]`, for a prime `p`,
exactly when `t` is not a `p`-th power in `k`. -/
theorem isMaximal_span_insert_X_pow_sub_C_iff {p : ℕ} (hp : p.Prime) {t : k} :
    (Ideal.span (insert (X 0 ^ p - C t : MvPolynomial (Fin (n + 1)) k)
      (X '' {i | i ≠ 0}))).IsMaximal ↔ ∀ b : k, b ^ p ≠ t := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient,
    (quotientSpanInsertXPowSubCAlgEquiv p t).toMulEquiv.isField_congr,
    ← Ideal.Quotient.maximal_ideal_iff_isField_quotient, isMaximal_span_X_pow_sub_C_iff hp]

/-- The quotient of `k[X_0, …, X_n]` by `(X_0 ^ p - t, X_1, …, X_n)`, `p ≠ 0`, is
finite-dimensional. -/
theorem moduleFinite_quotient_span_insert_X_pow_sub_C {p : ℕ} (hp : p ≠ 0) (t : k) :
    Module.Finite k (MvPolynomial (Fin (n + 1)) k ⧸
      Ideal.span (insert (X 0 ^ p - C t : MvPolynomial (Fin (n + 1)) k)
        (X '' {i | i ≠ 0}))) :=
  have := moduleFinite_quotient_span_X_pow_sub_C hp t
  .equiv (quotientSpanInsertXPowSubCAlgEquiv p t).symm.toLinearEquiv

/-- The quotient of `k[X_0, …, X_n]` by `(X_0 ^ p - t, X_1, …, X_n)`, `p ≠ 0`, has dimension `p`
over `k`. -/
theorem finrank_quotient_span_insert_X_pow_sub_C {p : ℕ} (hp : p ≠ 0) (t : k) :
    finrank k (MvPolynomial (Fin (n + 1)) k ⧸
      Ideal.span (insert (X 0 ^ p - C t : MvPolynomial (Fin (n + 1)) k)
        (X '' {i | i ≠ 0}))) = p := by
  rw [(quotientSpanInsertXPowSubCAlgEquiv p t).toLinearEquiv.finrank_eq,
    finrank_quotient_span_X_pow_sub_C hp]

/-- The points of `(X_0 ^ p - t, X_1, …, X_n)` with coordinates in an extension `K` of `k` are the
points `(b, 0, …, 0)` with `b` a `p`-th root of `t` in `K`. -/
@[simp]
theorem zeroLocus_span_insert_X_pow_sub_C (K : Type*) [Field K] [Algebra k K] (p : ℕ) (t : k) :
    zeroLocus K (Ideal.span (insert (X 0 ^ p - C t : MvPolynomial (Fin (n + 1)) k)
      (X '' {i | i ≠ 0}))) =
      {a | a 0 ^ p = algebraMap k K t ∧ ∀ i ≠ 0, a i = 0} := by
  ext a
  simp [zeroLocus_span, sub_eq_zero]

/-- When `p` is the exponential characteristic of `k`, the ideal `(X_0 ^ p - t, X_1, …, X_n)` has
at most one point in any extension `K` of `k`: the Frobenius map of `K` is injective. -/
theorem subsingleton_zeroLocus_span_insert_X_pow_sub_C (K : Type*) [Field K] [Algebra k K]
    (p : ℕ) [ExpChar k p] (t : k) :
    (zeroLocus K (Ideal.span (insert (X 0 ^ p - C t : MvPolynomial (Fin (n + 1)) k)
      (X '' {i | i ≠ 0})))).Subsingleton := by
  have := expChar_of_injective_algebraMap (algebraMap k K).injective p
  rw [zeroLocus_span_insert_X_pow_sub_C]
  rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
  funext i
  rcases eq_or_ne i 0 with rfl | hi
  · exact frobenius_inj K p (by simpa [frobenius_def] using ha.trans hb.symm)
  · rw [ha' i hi, hb' i hi]

/-- For `n ≠ 0` and `1 < p`, the ideal `(X_0 ^ p - t, X_1, …, X_n)` of `k[X_0, …, X_n]` has no
reduced lexicographic Gröbner basis of the shape `{X_i - q_i(X_n) | i < n} ∪ {r(X_n)}` with `r`
monic of natural degree `p` and every `q_i` of smaller natural degree: the class of `X_n` is `0`,
so it does not generate the `p`-dimensional quotient. -/
theorem not_exists_isReducedGroebnerBasis_lex_shape_span_insert_X_pow_sub_C {p : ℕ} (hp : 1 < p)
    (t : k) (hn : n ≠ 0) :
    ¬∃ (r : Polynomial k) (q : Fin n → Polynomial k),
      r.Monic ∧ r.natDegree = finrank k (MvPolynomial (Fin (n + 1)) k ⧸
        Ideal.span (insert (X 0 ^ p - C t : MvPolynomial (Fin (n + 1)) k) (X '' {i | i ≠ 0}))) ∧
      (∀ i, (q i).natDegree < r.natDegree) ∧
      MonomialOrder.lex.IsReducedGroebnerBasis
        (insert (Polynomial.aeval (X (Fin.last n)) r)
          (Set.range fun i : Fin n ↦ X i.castSucc - Polynomial.aeval (X (Fin.last n)) (q i)))
        (Ideal.span (insert (X 0 ^ p - C t) (X '' {i | i ≠ 0}))) := by
  set J : Ideal (MvPolynomial (Fin (n + 1)) k) :=
    Ideal.span (insert (X 0 ^ p - C t) (X '' {i | i ≠ 0}))
  have hrank : finrank k (MvPolynomial (Fin (n + 1)) k ⧸ J) = p :=
    finrank_quotient_span_insert_X_pow_sub_C (by omega) t
  have : Nontrivial (MvPolynomial (Fin (n + 1)) k ⧸ J) :=
    Module.nontrivial_of_finrank_pos (R := k) (by omega)
  have hlast : (X (Fin.last n) : MvPolynomial (Fin (n + 1)) k) ∈ J :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_image_of_mem X fun h ↦
      hn (by simpa using congrArg Fin.val h)))
  rw [Ideal.exists_isReducedGroebnerBasis_lex_shape_iff_isIntegral_and_aeval_mk_X_last_surjective
    _ (Ideal.Quotient.nontrivial_iff.1 this), Ideal.Quotient.eq_zero_iff_mem.2 hlast]
  rintro ⟨-, hsurj⟩
  have htop : (⊥ : Subalgebra k (MvPolynomial (Fin (n + 1)) k ⧸ J)) = ⊤ :=
    eq_top_iff.2 fun x _ ↦ by
      obtain ⟨g, rfl⟩ := hsurj x
      rw [← Polynomial.coeff_zero_eq_aeval_zero']
      exact Subalgebra.algebraMap_mem _ _
  exact hp.ne' (hrank.symm.trans (Subalgebra.bot_eq_top_iff_finrank_eq_one.1 htop))

/-- **Over an imperfect field the shape lemma needs more than radicality.** If `k` is not perfect
and `n ≠ 0`, then `k[X_0, …, X_n]` has a maximal ideal `I` with finite-dimensional quotient that
has at most one point in every extension of `k`, so that its points have pairwise distinct last
coordinates, but whose reduced lexicographic Gröbner basis is not of the shape
`{X_i - q_i(X_n) | i < n} ∪ {r(X_n)}` with `r` monic of natural degree `dim_k (k[X] ⧸ I)` and every
`q_i` of smaller natural degree: take `I = (X_0 ^ p - t, X_1, …, X_n)` with `p` the
characteristic and `t` not a `p`-th power. -/
theorem exists_isMaximal_subsingleton_zeroLocus_not_exists_isReducedGroebnerBasis_lex_shape
    (hk : ¬PerfectField k) (hn : n ≠ 0) :
    ∃ I : Ideal (MvPolynomial (Fin (n + 1)) k), I.IsMaximal ∧
      Module.Finite k (MvPolynomial (Fin (n + 1)) k ⧸ I) ∧
      (∀ (K : Type*) [Field K] [Algebra k K], (zeroLocus K I).Subsingleton) ∧
      ¬∃ (r : Polynomial k) (q : Fin n → Polynomial k),
        r.Monic ∧ r.natDegree = finrank k (MvPolynomial (Fin (n + 1)) k ⧸ I) ∧
        (∀ i, (q i).natDegree < r.natDegree) ∧
        MonomialOrder.lex.IsReducedGroebnerBasis
          (insert (Polynomial.aeval (X (Fin.last n)) r)
            (Set.range fun i : Fin n ↦ X i.castSucc - Polynomial.aeval (X (Fin.last n)) (q i)))
          I := by
  obtain ⟨p, _⟩ := ExpChar.exists k
  obtain ⟨hp, t, ht⟩ := prime_and_exists_forall_pow_ne hk p
  exact ⟨_, (isMaximal_span_insert_X_pow_sub_C_iff hp).2 ht,
    moduleFinite_quotient_span_insert_X_pow_sub_C hp.ne_zero t,
    fun K _ _ ↦ subsingleton_zeroLocus_span_insert_X_pow_sub_C K p t,
    not_exists_isReducedGroebnerBasis_lex_shape_span_insert_X_pow_sub_C hp.one_lt t hn⟩

/-- **A field is perfect exactly when the shape lemma holds for radical ideals.** For `n ≠ 0`, a
field `k` is perfect if and only if every proper radical ideal `I` of `k[X_0, …, X_n]` with
finite-dimensional quotient, whose points in a separably closed extension `K` of `k` have pairwise
distinct last coordinates, has the reduced lexicographic Gröbner basis
`{X_i - q_i(X_n) | i < n} ∪ {r(X_n)}` for a monic `r` of natural degree `dim_k (k[X] ⧸ I)` and
polynomials `q_i` of natural degree less than that of `r`. -/
theorem perfectField_iff_forall_exists_isReducedGroebnerBasis_lex_shape (K : Type*) [Field K]
    [IsSepClosed K] [Algebra k K] (hn : n ≠ 0) :
    PerfectField k ↔ ∀ I : Ideal (MvPolynomial (Fin (n + 1)) k), I ≠ ⊤ →
      Module.Finite k (MvPolynomial (Fin (n + 1)) k ⧸ I) → I.IsRadical →
        (zeroLocus K I).InjOn (fun a ↦ a (Fin.last n)) →
          ∃ (r : Polynomial k) (q : Fin n → Polynomial k),
            r.Monic ∧ r.natDegree = finrank k (MvPolynomial (Fin (n + 1)) k ⧸ I) ∧
            (∀ i, (q i).natDegree < r.natDegree) ∧
            MonomialOrder.lex.IsReducedGroebnerBasis
              (insert (Polynomial.aeval (X (Fin.last n)) r)
                (Set.range fun i : Fin n ↦ X i.castSucc - Polynomial.aeval (X (Fin.last n)) (q i)))
              I := by
  refine ⟨fun _ I hI _ hrad hinj ↦
    (Ideal.exists_isReducedGroebnerBasis_lex_shape_iff_injOn_zeroLocus_of_isRadical K I hI
      hrad).2 hinj, fun h ↦ ?_⟩
  by_contra hk
  obtain ⟨I, hmax, hfin, hsub, hnot⟩ :=
    exists_isMaximal_subsingleton_zeroLocus_not_exists_isReducedGroebnerBasis_lex_shape hk hn
  exact hnot (h I hmax.ne_top hfin hmax.isPrime.isRadical ((hsub K).injOn _))

end Shape

end TauCeti
