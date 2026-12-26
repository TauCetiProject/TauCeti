/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Radical
public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Shape
import Mathlib.Algebra.DualNumber
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KummerPolynomial
import TauCeti.FieldTheory.Perfect
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.Quotient.OneVariable
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.PointCount
import TauCeti.RingTheory.MvPolynomial.ZeroLocus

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
`n ≠ 0` this characterises perfect fields as well. So do, with at least two variables, the radical
criterion `Ideal.isRadical_iff_squarefree_minpoly` (a zero-dimensional ideal is radical exactly
when every variable has a squarefree minimal polynomial in the quotient) and the formula
`Ideal.radical_eq_sup_span` for the radical.

The witness is the ideal `(x ^ p - t)` in one variable, where `p` is the exponential
characteristic of `k` and `t ∈ k` is not a `p`-th power. Since `p` is prime, `x ^ p - t` is
irreducible (`irreducible_X_pow_sub_C_iff_of_prime`), so the ideal is maximal, and the quotient has
dimension `p`. Its points in any extension `K` of `k` are the `p`-th roots of `t` in `K`, and
there is at most one of them because the Frobenius map of `K` is injective. For the radical
criterion the witness is `(X_i ^ p - t, X_j ^ p - t)` for two distinct variables, the other
variables being killed: the classes of `X_i` and `X_j` are roots of the irreducible `T ^ p - t`,
but in characteristic `p` their difference is a nonzero nilpotent, as a map to the dual numbers
over an algebraic closure of `k` shows.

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

* `TauCeti.comap_killCompl_span_X_pow_sub_C`: over any commutative ring `R`, the ideal
  `(X_0 ^ p - t, X_1, …, X_n)` of `R[X_0, …, X_n]` is the preimage of `(x ^ p - t)` under
  `X_0 ↦ x`, `X_i ↦ 0` for `i ≠ 0`.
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

* `TauCeti.exists_not_isRadical_forall_squarefree_minpoly`: over an imperfect field and for
  distinct variables `i` and `j`, the ideal `(X_i ^ p - t, X_j ^ p - t, X_l | l ≠ i, j)` of
  `k[X_σ]` has a finite-dimensional quotient and is not radical, since `X_i - X_j` is a nonzero
  nilpotent there, although the class of every variable has a squarefree minimal polynomial.
* `TauCeti.perfectField_iff_forall_isRadical_iff_squarefree_minpoly` and
  `TauCeti.perfectField_iff_forall_radical_eq_sup_span`: with at least two variables, `k` is
  perfect exactly when the radical criterion holds for every ideal of `k[X_σ]` with
  finite-dimensional quotient, and exactly when the formula for the radical does.

For example, over `𝔽_p(t)` the variable `t` is not a `p`-th power (`TauCeti.ratFunc_pow_ne_X`), so
the maximal ideal `(x ^ p - t)` has a `p`-dimensional quotient and a single point over an
algebraic closure. For `p = 2`, the maximal ideal `(x ^ 2 + t, y)` of `𝔽_2(t)[x, y]` likewise has
a single point over an algebraic closure, but no reduced lexicographic Gröbner basis in shape
position, and the ideal `(x ^ 2 + t, y ^ 2 + t)` of `𝔽_2(t)[x, y]` is not radical, as
`(x + y) ^ 2 = x ^ 2 + y ^ 2` lies in it, although the minimal polynomials of `x` and `y` are the
irreducible `T ^ 2 + t`.

## References

* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, Proposition 2.1 (the count of points, over `ℚ`), Theorem 2.2 (the
  radical criterion and the radical, over `ℚ`) and Proposition 2.3 (the shape lemma, for radical
  ideals over `ℚ`).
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
  (moduleFinite_quotient_span_singleton_iff _).mpr <|
    (map_ne_zero_iff _ (uniqueAlgEquiv k Unit).injective).mp <|
      (uniqueAlgEquiv_X_pow_sub_C p t).symm ▸ (Polynomial.monic_X_pow_sub_C t hp).ne_zero

/-- The quotient of the one-variable polynomial ring by `(x ^ p - t)`, `p ≠ 0`, has dimension `p`
over `k`. -/
theorem finrank_quotient_span_X_pow_sub_C {p : ℕ} (hp : p ≠ 0) (t : k) :
    finrank k (MvPolynomial Unit k ⧸ Ideal.span {(X () ^ p - C t : MvPolynomial Unit k)}) = p := by
  have hm := (uniqueAlgEquiv_X_pow_sub_C p t).symm ▸ Polynomial.monic_X_pow_sub_C t hp
  rw [finrank_quotient_span_singleton_of_monic _ hm, uniqueAlgEquiv_X_pow_sub_C,
    Polynomial.natDegree_X_pow_sub_C]

/-- The points of `(x ^ p - t)` with coordinates in an extension `K` of `k` are the `p`-th roots
of `t` in `K`. -/
@[simp]
theorem zeroLocus_span_X_pow_sub_C (K : Type*) [Field K] [Algebra k K] (p : ℕ) (t : k) :
    zeroLocus K (Ideal.span {(X () ^ p - C t : MvPolynomial Unit k)}) =
      {a | a () ^ p = algebraMap k K t} := by
  rw [zeroLocus_span_singleton _ K, uniqueAlgEquiv_X_pow_sub_C]
  ext a
  simp [sub_eq_zero]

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

/-- **Over an imperfect field the count of points of a zero-dimensional radical ideal fails.**
If `k` is not perfect, the one-variable polynomial ring over `k` has a maximal ideal `I` with
finite-dimensional quotient that has fewer points than `dim_k (k[x] ⧸ I)` in every extension `K`
of `k`: take `I = (x ^ p - t)` with `p` the characteristic and `t` not a `p`-th power. -/
theorem exists_isMaximal_card_zeroLocus_lt_finrank (hk : ¬PerfectField k) :
    ∃ I : Ideal (MvPolynomial Unit k), I.IsMaximal ∧ Module.Finite k (MvPolynomial Unit k ⧸ I) ∧
      ∀ (K : Type*) [Field K] [Algebra k K],
        Nat.card (zeroLocus K I) < finrank k (MvPolynomial Unit k ⧸ I) := by
  obtain ⟨p, _⟩ := ExpChar.exists k
  obtain ⟨hp, t, ht⟩ := prime_and_exists_forall_pow_ne_of_not_perfectField p hk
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

section CommRing

variable {R : Type*} [CommRing R]

/-- The ideal `(X_0 ^ p - t, X_1, …, X_n)` of `R[X_0, …, X_n]` is the preimage of `(x ^ p - t)`
under the map `R[X_0, …, X_n] → R[x]` sending `X_0` to `x` and the other variables to `0`, which
is `MvPolynomial.killCompl` for the renaming of the single variable `x` to `X_0`. -/
theorem comap_killCompl_span_X_pow_sub_C (p : ℕ) (t : R) :
    (Ideal.span {(X () ^ p - C t : MvPolynomial Unit R)}).comap
        (killCompl (R := R) (Function.injective_of_subsingleton fun _ : Unit ↦ (0 : Fin (n + 1))) :
          MvPolynomial (Fin (n + 1)) R →+* MvPolynomial Unit R) =
      Ideal.span (insert (X 0 ^ p - C t) (X '' {i | i ≠ 0})) := by
  set f := fun _ : Unit ↦ (0 : Fin (n + 1))
  have hf : Function.Injective f := Function.injective_of_subsingleton f
  -- `(x ^ p - t)` is the image of `(X_0 ^ p - t)`, and the kernel is spanned by `X_1, …, X_n`.
  have hmap : Ideal.span {(X () ^ p - C t : MvPolynomial Unit R)} =
      (Ideal.span {(X 0 ^ p - C t : MvPolynomial (Fin (n + 1)) R)}).map
        (killCompl (R := R) hf) := by
    rw [Ideal.map_span, Set.image_singleton, ← rename_X f (), RingHom.coe_coe, map_sub, map_pow,
      killCompl_rename_app, killCompl_C]
  rw [hmap, Ideal.comap_map_of_surjective
      (killCompl (R := R) hf : MvPolynomial (Fin (n + 1)) R →+* MvPolynomial Unit R)
      fun g ↦ ⟨_, killCompl_rename_app hf g⟩,
    ← RingHom.ker_eq_comap_bot, ker_killCompl hf, Ideal.span_insert]
  congr 3
  ext i
  simp [f]

/-- The quotient of `R[X_0, …, X_n]` by `(X_0 ^ p - t, X_1, …, X_n)` is the quotient of `R[x]` by
`(x ^ p - t)`. -/
private noncomputable def quotientSpanInsertXPowSubCAlgEquiv (p : ℕ) (t : R) :
    (MvPolynomial (Fin (n + 1)) R ⧸
      Ideal.span (insert (X 0 ^ p - C t : MvPolynomial (Fin (n + 1)) R) (X '' {i | i ≠ 0}))) ≃ₐ[R]
      MvPolynomial Unit R ⧸ Ideal.span {(X () ^ p - C t : MvPolynomial Unit R)} :=
  have hf := Function.injective_of_subsingleton fun _ : Unit ↦ (0 : Fin (n + 1))
  (Ideal.quotientEquivAlgOfEq R (by
    rw [← comap_killCompl_span_X_pow_sub_C]
    ext f
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_coe, RingHom.coe_coe, AlgHom.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem])).trans
  (Ideal.quotientKerAlgEquivOfSurjective (f := (Ideal.Quotient.mkₐ R _).comp (killCompl hf))
    ((Ideal.Quotient.mkₐ_surjective R _).comp fun g ↦ ⟨_, killCompl_rename_app hf g⟩))

end CommRing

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
  obtain ⟨hp, t, ht⟩ := prime_and_exists_forall_pow_ne_of_not_perfectField p hk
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

section Radical

variable {σ : Type*}

/-- The ideal `(X_i ^ p - t, X_j ^ p - t, X_l | l ≠ i, j)` of `k[X_σ]`: for distinct `i` and `j`,
the exponential characteristic `p` of `k` and `t` not a `p`-th power, its quotient is not reduced
although every variable has a squarefree minimal polynomial. -/
private noncomputable def spanXPowSubCPair (i j : σ) (p : ℕ) (t : k) : Ideal (MvPolynomial σ k) :=
  Ideal.span (insert (X i ^ p - C t) (insert (X j ^ p - C t) (X '' {l | l ≠ i ∧ l ≠ j})))

variable {i j : σ} {p : ℕ} {t : k}

/-- The class of every variable modulo `spanXPowSubCPair i j p t` is a root of a monic irreducible
polynomial: `X ^ p - C t` for `X_i` and `X_j`, and `X` for the other variables. -/
private theorem exists_monic_irreducible_aeval_mk_spanXPowSubCPair (hp : p.Prime)
    (ht : ∀ b : k, b ^ p ≠ t) (l : σ) :
    ∃ q : Polynomial k, q.Monic ∧ Irreducible q ∧
      Polynomial.aeval (Ideal.Quotient.mk (spanXPowSubCPair i j p t) (X l)) q = 0 := by
  by_cases hl : l = i ∨ l = j
  · refine ⟨_, Polynomial.monic_X_pow_sub_C t hp.ne_zero,
      (irreducible_X_pow_sub_C_iff_of_prime hp).2 ht, ?_⟩
    rw [← Ideal.Quotient.mkₐ_eq_mk k, Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq]
    rcases hl with rfl | rfl
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · rw [not_or] at hl
    refine ⟨_, Polynomial.monic_X, Polynomial.irreducible_X, ?_⟩
    rw [Polynomial.aeval_X, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨l, hl, rfl⟩))

/-- The quotient by `spanXPowSubCPair i j p t` is finite-dimensional: it is generated by the
classes of `X_i` and `X_j`, which are integral. -/
private theorem moduleFinite_quotient_spanXPowSubCPair (hp : p.Prime) (ht : ∀ b : k, b ^ p ≠ t) :
    Module.Finite k (MvPolynomial σ k ⧸ spanXPowSubCPair i j p t) := by
  set J := spanXPowSubCPair i j p t
  have hint (l : σ) : IsIntegral k (Ideal.Quotient.mk J (X l)) := by
    obtain ⟨q, hm, -, hq⟩ := exists_monic_irreducible_aeval_mk_spanXPowSubCPair hp ht l
    exact ⟨q, hm, by rwa [← Polynomial.aeval_def]⟩
  -- Only the classes of `X_i` and `X_j` can be nonzero.
  have hfin : (Set.range fun l ↦ Ideal.Quotient.mk J (X l)).Finite := by
    refine (Set.toFinite {Ideal.Quotient.mk J (X i), Ideal.Quotient.mk J (X j), 0}).subset ?_
    rintro _ ⟨l, rfl⟩
    by_cases hl : l = i ∨ l = j
    · rcases hl with rfl | rfl <;> simp
    · rw [not_or] at hl
      refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.2 ?_))
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨l, hl, rfl⟩))
  rw [Module.finite_def, ← Algebra.top_toSubmodule, ← J.adjoin_range_quotient_mk_X_eq_top]
  exact fg_adjoin_of_finite hfin (Set.forall_mem_range.2 hint)

open DualNumber TrivSqZeroExt in
/-- When `p` is the exponential characteristic of `k` and `i ≠ j`, the ideal
`spanXPowSubCPair i j p t` is not radical: `(X_i - X_j) ^ p = X_i ^ p - X_j ^ p` lies in it, but
`X_i - X_j` does not, as the map to the dual numbers over an algebraic closure sending `X_i` to a
`p`-th root `α` of `t`, `X_j` to `α + ε` and the other variables to `0` shows. -/
private theorem not_isRadical_spanXPowSubCPair [ExpChar k p] (hp : p.Prime) (hij : i ≠ j) :
    ¬(spanXPowSubCPair i j p t).IsRadical := by
  classical
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k (AlgebraicClosure k) t) hp.pos
  set g : σ → DualNumber (AlgebraicClosure k) :=
    fun l ↦ if l = i then inl α else if l = j then inl α + ε else 0
  have := expChar_of_injective_algebraMap
    (algebraMap k (DualNumber (AlgebraicClosure k))).injective p
  have hJ : spanXPowSubCPair i j p t ≤ RingHom.ker (aeval (R := k) g).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ (rfl | rfl | ⟨l, ⟨hi, hj⟩, rfl⟩) <;>
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, map_pow, aeval_X, aeval_C, algebraMap_eq_inl', g, ↓reduceIte]
    · rw [inl_pow, hα, sub_self]
    · simp only [hij.symm, ↓reduceIte]
      rw [add_pow_expChar,
        pow_eq_zero_of_le (a := (ε : DualNumber (AlgebraicClosure k))) hp.two_le eps_pow_two,
        add_zero, inl_pow, hα, sub_self]
    · simp [hi, hj]
  intro hrad
  have : ExpChar (MvPolynomial σ k) p :=
    expChar_of_injective_algebraMap (algebraMap k (MvPolynomial σ k)).injective p
  have hmem : X i - X j ∈ spanXPowSubCPair i j p t := hrad ⟨p, by
    rw [sub_pow_expChar, ← sub_sub_sub_cancel_right _ _ (C t)]
    exact sub_mem (Ideal.subset_span (Set.mem_insert _ _))
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))⟩
  have h0 := RingHom.mem_ker.1 (hJ hmem)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, aeval_X, g, ↓reduceIte,
    hij.symm, sub_add_cancel_left, neg_eq_zero] at h0
  -- `h0` says `ε = 0`, but the second component of `ε` is `1`.
  simpa using congrArg snd h0

/-- **Over an imperfect field the radical criterion fails.** If `k` is not perfect and `i ≠ j`
are variables, then `k[X_σ]` has an ideal `I` with finite-dimensional quotient that is not
radical, although the minimal polynomial of the class of every variable is squarefree: take
`I = (X_i ^ p - t, X_j ^ p - t, X_l | l ≠ i, j)` with `p` the characteristic and `t` not a
`p`-th power. -/
theorem exists_not_isRadical_forall_squarefree_minpoly (hk : ¬PerfectField k) (hij : i ≠ j) :
    ∃ I : Ideal (MvPolynomial σ k), Module.Finite k (MvPolynomial σ k ⧸ I) ∧ ¬I.IsRadical ∧
      ∀ l, Squarefree (minpoly k (Ideal.Quotient.mk I (X l))) := by
  obtain ⟨p, _⟩ := ExpChar.exists k
  obtain ⟨hp, t, ht⟩ := prime_and_exists_forall_pow_ne_of_not_perfectField p hk
  refine ⟨_, moduleFinite_quotient_spanXPowSubCPair hp ht, not_isRadical_spanXPowSubCPair hp hij,
    fun l ↦ ?_⟩
  obtain ⟨q, -, hirr, hq⟩ := exists_monic_irreducible_aeval_mk_spanXPowSubCPair (j := j) hp ht l
  exact hirr.squarefree.squarefree_of_dvd (minpoly.dvd k _ hq)

/-- **A field is perfect exactly when the radical criterion holds.** With at least two variables,
a field `k` is perfect if and only if every ideal of `k[X_σ]` with finite-dimensional quotient is
radical exactly when the minimal polynomial of the class of every variable is squarefree. In one
variable the criterion holds over every field
(`Ideal.isRadical_iff_squarefree_minpoly_of_subsingleton`). -/
theorem perfectField_iff_forall_isRadical_iff_squarefree_minpoly [Nontrivial σ] :
    PerfectField k ↔ ∀ I : Ideal (MvPolynomial σ k), Module.Finite k (MvPolynomial σ k ⧸ I) →
      (I.IsRadical ↔ ∀ i, Squarefree (minpoly k (Ideal.Quotient.mk I (X i)))) := by
  refine ⟨fun _ I _ ↦ I.isRadical_iff_squarefree_minpoly, fun h ↦ ?_⟩
  by_contra hk
  obtain ⟨i, j, hij⟩ := exists_pair_ne σ
  obtain ⟨I, hfin, hrad, hsq⟩ := exists_not_isRadical_forall_squarefree_minpoly hk hij
  exact hrad ((h I hfin).2 hsq)

/-- **A field is perfect exactly when the formula for the radical holds.** With at least two
variables, a field `k` is perfect if and only if the radical of every ideal `I` of `k[X_σ]` with
finite-dimensional quotient is generated by `I` and the polynomials `r(X i)`, where `r` is the
radical of the minimal polynomial over `k` of the class of `X i`. Over an imperfect field the
ideal of `TauCeti.exists_not_isRadical_forall_squarefree_minpoly` has squarefree minimal
polynomials, so the right-hand side is `I` itself, which is not radical. -/
theorem perfectField_iff_forall_radical_eq_sup_span [Nontrivial σ] [DecidableEq k] :
    PerfectField k ↔ ∀ I : Ideal (MvPolynomial σ k), Module.Finite k (MvPolynomial σ k ⧸ I) →
      I.radical = I ⊔ Ideal.span (Set.range fun i ↦ Polynomial.aeval (X i : MvPolynomial σ k)
        (UniqueFactorizationMonoid.radical (minpoly k (Ideal.Quotient.mk I (X i))))) := by
  refine ⟨fun _ I _ ↦ I.radical_eq_sup_span, fun h ↦ ?_⟩
  by_contra hk
  obtain ⟨i, j, hij⟩ := exists_pair_ne σ
  obtain ⟨I, hfin, hrad, hsq⟩ := exists_not_isRadical_forall_squarefree_minpoly hk hij
  refine hrad ((h I hfin).le.trans (sup_le le_rfl (Ideal.span_le.2 ?_)))
  rintro _ ⟨l, rfl⟩
  -- A squarefree minimal polynomial divides its radical, so `r(X l)` lies in `I`.
  have hdvd := (hsq l).isRadical.dvd_radical (minpoly.ne_zero (IsIntegral.of_finite k
    (Ideal.Quotient.mk I (X l))))
  refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
  simpa only [← Ideal.Quotient.mkₐ_eq_mk k, Polynomial.aeval_algHom_apply] using
    minpoly.dvd_iff.1 hdvd

end Radical

end TauCeti
