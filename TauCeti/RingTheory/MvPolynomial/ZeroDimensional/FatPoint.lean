/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.Groebner.PurePower
public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Multiplicity
import TauCeti.Algebra.MvPolynomial.ConstantCoeff
import TauCeti.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.InfinitelyManyVariables
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Shape
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.SquaresOfVariables

/-!
# Fat points at the origin

For nonzero exponents `n : σ → ℕ`, the ideal `I = (X i ^ n i | i ∈ σ)` of `k[X_σ]` has the origin
as its only point, over every field extension `K` of `k`, while for finite `σ` its quotient `A`
has dimension `∏ i, n i` (`TauCeti.finrank_quotient_span_range_X_pow`). So `I` has fewer points
than `dim A` as soon as some `n i ≥ 2`. These ideals show that the count of points cannot be
dropped from the results that find a single generator of `A` by separating the points.

* `TauCeti.zeroLocus_span_range_X_pow`: the only point of `I` is the origin.
* `TauCeti.pointMultiplicity_span_range_X_pow_zero` and
  `TauCeti.pointMultiplicity_span_range_X_pow_of_ne_zero`: for finite `σ` the origin has
  multiplicity `∏ i, n i = dim A`, and every other point multiplicity `0`. Every polynomial
  vanishing at the origin has a power in `I`, so `A` is local and is its own local ring at the
  origin (`MvPolynomial.pointMultiplicity_eq_finrank_of_vanishingIdeal_le_radical`). For
  `(x², y²)` the multiplicity is `4`.
* `TauCeti.pointMultiplicity_span_range_X_sq_zero_ne_rootMultiplicity_minpoly`: for at least
  two variables, all of exponent `2`, the multiplicity of the origin (`2 ^ |σ|` for finite `σ`)
  differs from its multiplicity `2` as a root of the minimal polynomial `T²` of each variable
  class, so by `Ideal.exists_shape_iff` no variable generates `A`.
* `MvPolynomial.not_surjective_aeval_mk_span_range_X_sq`: for finitely many but at least two
  variables, all of exponent `2`, no element of `A` generates `A` as a `k`-algebra. The class of
  `f` minus its constant term is a sum of `|σ|` elements of square zero, so its power `|σ| + 1`
  vanishes, and `k[f]` has dimension at most `|σ| + 1 < 2 ^ |σ| = dim A`. For two variables this
  is `k[x, y] ⧸ (x², y²)`, of dimension `4`, in which every linear form `ℓ` has `ℓ³ = 0`. So
  `Ideal.exists_surjective_aeval_linearForm`, which finds a linear form generating `A` when `I`
  has at least `dim A` points, fails without that count, even over an infinite field.
* `TauCeti.not_exists_isReducedGroebnerBasis_lex_shape_span_X_sq_X`: the ideal `(x², y)` of
  `k[x, y]` has the single point `0` (`TauCeti.zeroLocus_span_X_sq_X`), so its points have
  distinct last coordinates, and its quotient has dimension `2`
  (`TauCeti.finrank_quotient_span_X_sq_X`). Its reduced Gröbner basis is `{x², y}` for every
  monomial order (`MonomialOrder.isReducedGroebnerBasis_range_X_pow`), and for the
  lexicographic order `x > y` it is not of the shape `{x - q(y), r(y)}` with `r` monic of degree
  `2`, since the class `y = 0` does not generate the quotient. So
  `Ideal.exists_isReducedGroebnerBasis_lex_shape_iff_injOn_zeroLocus`, the shape lemma for an
  ideal with at least `dim A` points, fails without that count.

## References

* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, Proposition 2.3 and the paragraph before it (the shape lemma and the
  linear change of coordinates, for radical ideals), Proposition 2.5 (the local ring at a point).
* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, p. 1 (the multiplicity
  of a point).
* D. A. Cox and C. D'Andrea, *Subresultants and the Shape Lemma*, arXiv:2112.10306, Lemma 2.2
  (multiplicities and the shape lemma).
-/

public section

open MvPolynomial Module

namespace TauCeti

variable {σ k : Type*} [Field k]

/-- **The only point of a fat point at the origin is the origin.** For nonzero exponents `n i`,
the ideal `(X i ^ n i | i ∈ σ)` has the single point `0` over every field extension `K` of `k`. -/
@[simp]
theorem zeroLocus_span_range_X_pow (K : Type*) [Field K] [Algebra k K] {n : σ → ℕ}
    (hn : ∀ i, n i ≠ 0) :
    zeroLocus K (Ideal.span (Set.range fun i ↦ (X i ^ n i : MvPolynomial σ k))) = {0} := by
  ext a
  simp [zeroLocus_span, funext_iff, pow_eq_zero_iff (hn _)]

/-- Every polynomial vanishing at the origin has a power in the ideal `(X i ^ n i | i ∈ σ)`, as
every variable does. -/
private theorem vanishingIdeal_zero_le_radical_span_range_X_pow (n : σ → ℕ) :
    vanishingIdeal k {(0 : σ → k)} ≤
      (Ideal.span (Set.range fun i ↦ (X i ^ n i : MvPolynomial σ k))).radical := by
  intro p hp
  have hX : Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
      (Ideal.span (Set.range fun i ↦ (X i ^ n i : MvPolynomial σ k))).radical :=
    Ideal.span_le.mpr <| Set.range_subset_iff.mpr fun i ↦ ⟨n i, Ideal.subset_span ⟨i, rfl⟩⟩
  refine hX <| (Set.image_univ (f := (X : σ → MvPolynomial σ k)) ▸ mem_ideal_span_X_image).mpr ?_
  intro m hm
  by_contra! h
  obtain rfl : m = 0 := Finsupp.ext fun i ↦ h i (Set.mem_univ i)
  rw [mem_vanishingIdeal_singleton_iff] at hp
  exact mem_support_iff.mp hm (by simpa [constantCoeff_eq] using hp)

/-- **The multiplicity of a fat point.** For finitely many variables, the origin is a point of
multiplicity `∏ i, n i` of the ideal `(X i ^ n i | i ∈ σ)`: the whole quotient, of that dimension
(`TauCeti.finrank_quotient_span_range_X_pow`), is local at the origin. For `(x ^ 2, y ^ 2)` this is
`4`. When some `n i` is `0` the ideal is the unit ideal and both sides are `0`. -/
@[simp]
theorem pointMultiplicity_span_range_X_pow_zero [Fintype σ] (n : σ → ℕ) :
    pointMultiplicity (Ideal.span (Set.range fun i ↦ (X i ^ n i : MvPolynomial σ k))) 0 =
      ∏ i, n i := by
  rw [pointMultiplicity_eq_finrank_of_vanishingIdeal_le_radical
    (vanishingIdeal_zero_le_radical_span_range_X_pow n), finrank_quotient_span_range_X_pow]

/-- Away from the origin, the ideal `(X i ^ n i | i ∈ σ)` has multiplicity `0`: a point `a ≠ 0` is
not a zero of `X i ^ n i` for a coordinate with `a i ≠ 0`. -/
theorem pointMultiplicity_span_range_X_pow_of_ne_zero (n : σ → ℕ) {a : σ → k} (ha : a ≠ 0) :
    pointMultiplicity (Ideal.span (Set.range fun i ↦ (X i ^ n i : MvPolynomial σ k))) a = 0 := by
  refine pointMultiplicity_eq_zero_of_notMem fun hmem ↦ ha <| funext fun i ↦ ?_
  simp only [zeroLocus_span, Set.forall_mem_range] at hmem
  exact eq_zero_of_pow_eq_zero (by simpa using hmem i)

/-- **The squares of the variables fail the shape criterion.** For at least two variables, the
multiplicity of the origin as a point of `(X i ^ 2 | i ∈ σ)` is not its multiplicity `2` as a
root of the minimal polynomial `T ^ 2` of the class of any variable `X j`: it is `2 ^ |σ|` for
finitely many variables, and `0` for infinitely many, where the quotient is infinite-dimensional.
So, by the criterion `Ideal.exists_shape_iff`, the ideal is not generated by a polynomial in `X j`
and polynomials `X i - g i (X j)`. For `(x ^ 2, y ^ 2)` the multiplicity is `4`. -/
theorem pointMultiplicity_span_range_X_sq_zero_ne_rootMultiplicity_minpoly [Nontrivial σ]
    (j : σ) :
    pointMultiplicity (Ideal.span (Set.range fun i ↦ (X i ^ 2 : MvPolynomial σ k))) 0 ≠
      (minpoly k (Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ (X i ^ 2 : MvPolynomial σ k)))
        (X j))).rootMultiplicity 0 := by
  rw [minpoly_quotient_mk_X_span_range_X_sq, ← sub_zero Polynomial.X, ← map_zero Polynomial.C,
    Polynomial.rootMultiplicity_X_sub_C_pow]
  cases finite_or_infinite σ
  · have := Fintype.ofFinite σ
    rw [pointMultiplicity_span_range_X_pow_zero, Finset.prod_const, Finset.card_univ]
    have h2 : 2 ≤ Fintype.card σ := Fintype.one_lt_card
    have h4 : 2 ^ 2 ≤ 2 ^ Fintype.card σ := Nat.pow_le_pow_right two_pos h2
    omega
  · rw [pointMultiplicity_eq_finrank_of_vanishingIdeal_le_radical
      (vanishingIdeal_zero_le_radical_span_range_X_pow _),
      finrank_of_not_finite not_moduleFinite_quotient_span_range_X_sq]
    simp

/-- The origin is a point of multiplicity `4` of `(x², y²)`. -/
example : pointMultiplicity
    (Ideal.span (Set.range fun i ↦ (X i ^ 2 : MvPolynomial (Fin 2) k))) 0 = 4 := by
  simp

end TauCeti

namespace MvPolynomial

variable {σ k : Type*} [Field k]

/-- Modulo the squares of finitely many variables, the class of a polynomial minus its constant
term has vanishing power `|σ| + 1`. -/
private theorem sub_algebraMap_pow_eq_zero [Fintype σ] (f : MvPolynomial σ k) :
    (Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ (X i ^ 2 : MvPolynomial σ k))) f -
        algebraMap k _ (constantCoeff f)) ^ (Fintype.card σ + 1) = 0 := by
  set I := Ideal.span (Set.range fun i ↦ (X i ^ 2 : MvPolynomial σ k))
  -- `f - c = ∑ i, u i * X i`, and a sum of `|σ|` elements with square in `I` has power
  -- `|σ| + 1` in `I`.
  have hmem : f - C (constantCoeff f) ∈ Ideal.span (Set.range X) :=
    sub_C_constantCoeff_mem_span_of_mem_adjoin (by simp) (by simp [adjoin_range_X])
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hmem
  have hpow := Ideal.sum_pow_mem_span_pow Finset.univ (fun i ↦ u i * X i) 1
  rw [mul_one, Finset.card_univ] at hpow
  have hle : Ideal.span ((fun i ↦ (u i * X i) ^ (1 + 1)) '' (Finset.univ : Finset σ)) ≤ I := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, -, rfl⟩
    dsimp only
    rw [mul_pow]
    exact I.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)
  rw [← Ideal.Quotient.mk_algebraMap, algebraMap_eq, ← map_sub, ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem, ← hu]
  simpa [smul_eq_mul] using hle hpow

/-- **No element generates the quotient by the squares of at least two variables.** If `σ` is
finite with at least two elements, no class of a polynomial `f` generates
`MvPolynomial σ k ⧸ (X i ^ 2 | i ∈ σ)` as a `k`-algebra: the quotient has dimension `2 ^ |σ|`,
while the subalgebra generated by `f` has dimension at most `|σ| + 1`. -/
theorem not_surjective_aeval_mk_span_range_X_sq [Finite σ] [Nontrivial σ] (f : MvPolynomial σ k) :
    ¬ Function.Surjective (Polynomial.aeval (R := k)
      (Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ (X i ^ 2 : MvPolynomial σ k))) f)) := by
  intro hsurj
  have := Fintype.ofFinite σ
  set x := Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ (X i ^ 2 : MvPolynomial σ k))) f
  -- The minimal polynomial of `x` divides `(X - c) ^ (|σ| + 1)`, so its degree is at most
  -- `|σ| + 1`, while it is the dimension `2 ^ |σ|` of the quotient.
  have hdvd :
      minpoly k x ∣ (Polynomial.X - Polynomial.C (constantCoeff f)) ^ (Fintype.card σ + 1) :=
    minpoly.dvd k x (by simpa using sub_algebraMap_pow_eq_zero f)
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
  rw [(TauCeti.Algebra.aeval_surjective_iff_minpoly_natDegree_eq x).1 hsurj,
    TauCeti.finrank_quotient_span_range_X_pow, Polynomial.natDegree_pow,
    Polynomial.natDegree_X_sub_C] at hdeg
  have h2 : 2 ≤ Fintype.card σ := Fintype.one_lt_card
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le h2
  have hlt := s.lt_two_pow_self
  simp only [Finset.prod_const, Finset.card_univ, mul_one, hs, pow_add] at hdeg
  omega

end MvPolynomial

namespace TauCeti

variable {k : Type*} [Field k]

/-- The generators `x², y` of `(x², y)` are pure powers of the variables. -/
private theorem range_X_pow_eq :
    (Set.range fun i ↦ (X i ^ ![2, 1] i : MvPolynomial (Fin 2) k)) = {X 0 ^ 2, X 1} := by
  ext p
  simp [Fin.exists_fin_two, eq_comm]

/-- The quotient of `k[x, y]` by `(x², y)` has dimension `2`. -/
theorem finrank_quotient_span_X_sq_X :
    finrank k (MvPolynomial (Fin 2) k ⧸
      (Ideal.span {X 0 ^ 2, X 1} : Ideal (MvPolynomial (Fin 2) k))) = 2 := by
  rw [← range_X_pow_eq, finrank_quotient_span_range_X_pow]
  simp

/-- The only point of `(x², y)` in `K²` is the origin. -/
theorem zeroLocus_span_X_sq_X (K : Type*) [Field K] [Algebra k K] :
    zeroLocus K (Ideal.span {X 0 ^ 2, X 1} : Ideal (MvPolynomial (Fin 2) k)) = {0} := by
  rw [← range_X_pow_eq, zeroLocus_span_range_X_pow]
  simp [Fin.forall_fin_two]

/-- **The shape lemma needs its count of points.** The ideal `(x², y)` of `k[x, y]` has the single
point `0` (`TauCeti.zeroLocus_span_X_sq_X`), so its points have distinct last coordinates, but its
reduced Gröbner basis for the lexicographic order `x > y` is not of the form `{x - q(y), r(y)}`
with `r` monic of degree `dim A = 2` and `q` of smaller degree: the class `y = 0` does not
generate the two-dimensional quotient `A`. -/
theorem not_exists_isReducedGroebnerBasis_lex_shape_span_X_sq_X :
    ¬ ∃ (r : Polynomial k) (q : Fin 1 → Polynomial k),
      r.Monic ∧ r.natDegree = finrank k (MvPolynomial (Fin 2) k ⧸
        (Ideal.span {X 0 ^ 2, X 1} : Ideal (MvPolynomial (Fin 2) k))) ∧
      (∀ i, (q i).natDegree < r.natDegree) ∧
      MonomialOrder.lex.IsReducedGroebnerBasis
        (insert (Polynomial.aeval (X (Fin.last 1)) r)
          (Set.range fun i : Fin 1 ↦ X i.castSucc - Polynomial.aeval (X (Fin.last 1)) (q i)))
        (Ideal.span {X 0 ^ 2, X 1} : Ideal (MvPolynomial (Fin 2) k)) := by
  have hI : (Ideal.span {X 0 ^ 2, X 1} : Ideal (MvPolynomial (Fin 2) k)) ≠ ⊤ := by
    intro htop
    have h := zeroLocus_span_X_sq_X (k := k) k
    rw [htop, zeroLocus_top] at h
    exact (Set.singleton_nonempty _).ne_empty h.symm
  have : Module.Finite k
      (MvPolynomial (Fin 2) k ⧸ (Ideal.span {X 0 ^ 2, X 1} : Ideal (MvPolynomial (Fin 2) k))) := by
    rw [← range_X_pow_eq]
    infer_instance
  set I : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {X 0 ^ 2, X 1}
  have := Ideal.Quotient.nontrivial_iff.2 hI
  intro h
  obtain ⟨-, hsurj⟩ :=
    (Ideal.exists_isReducedGroebnerBasis_lex_shape_iff_isIntegral_and_aeval_mk_X_last_surjective
      I hI).1 h
  -- The class of the last variable `y` is `0`, which generates only `k`.
  have h0 : Ideal.Quotient.mk I (X (Fin.last 1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  rw [h0] at hsurj
  have hdeg := (TauCeti.Algebra.aeval_surjective_iff_minpoly_natDegree_eq _).1 hsurj
  rw [minpoly.zero, Polynomial.natDegree_X, finrank_quotient_span_X_sq_X] at hdeg
  omega

end TauCeti
