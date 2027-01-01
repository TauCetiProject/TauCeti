/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupWithZero.Fin.Tuple
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
public import TauCeti.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Ideal
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Dehomogenization and the affine gradient criterion

Setting the `i`-th coordinate to one turns a polynomial in `n + 1` variables into a
polynomial in `n` variables. The remaining coordinates are indexed by `i.succAbove`.
We compute evaluation and partial derivatives of this substitution, and prove that at
a zero of a homogeneous equation its full gradient vanishes exactly when the gradient
of the affine equation vanishes. Thus the usual nonsingularity test can be checked in
any standard affine chart of a projective hypersurface; for a plane curve, take `n = 2`.

The zeros of the dehomogenized ideal are the zeros of the ideal with `i`-th coordinate `1`
(`TauCeti.mem_zeroLocus_map_dehomogenize_iff`).

Euler's identity recovers the omitted partial derivative. No invertibility of the
degree is needed, so the criterion also applies when the characteristic divides the degree.

Conversely, a homogeneous polynomial is recovered from its degree and its equation in one chart
(`TauCeti.dehomogenize_injOn`), and every polynomial of total degree at most `N` is the equation of
some homogeneous polynomial of degree `N` (`TauCeti.exists_isHomogeneous_dehomogenize_eq`).
Together they lift a factorization in an affine chart to a factorization of the homogeneous
equation, up to a power of the omitted coordinate.

Combined with the weak Nullstellensatz, the pointwise criterion gives an identity of ideals:
if every point of a projective hypersurface over an algebraically closed extension `K` of `k`
lying in a standard affine chart is nonsingular, then in that chart the equation and its partial
derivatives generate the unit ideal of the polynomial ring over `k`
(`TauCeti.span_insert_range_pderiv_dehomogenize_eq_top`). Conversely, the unit ideal on every
chart gives a nonzero gradient at every nonzero geometric zero of the homogeneous polynomial
(`MvPolynomial.IsHomogeneous.forall_exists_aeval_pderiv_ne_zero_iff`).

## References

* W. Fulton, *Algebraic Curves*, Chapter 5, Section 1.
-/

public section

namespace TauCeti

open MvPolynomial

variable {n : ℕ}

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The substitution setting coordinate `i` to one and keeping the other coordinates,
indexed in increasing order by `i.succAbove`. -/
noncomputable def dehomogenize (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval (i.insertNth 1 X)

/-- Variables are substituted by inserting one at the chosen coordinate. -/
@[simp]
theorem dehomogenize_X (i j : Fin (n + 1)) :
    dehomogenize (R := R) i (X j) =
      Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin n) R) i 1 X j := by
  simp [dehomogenize]

/-- Dehomogenizing a monomial drops the exponent of the chosen coordinate and keeps the others,
indexed by `i.succAbove`. -/
theorem dehomogenize_monomial (i : Fin (n + 1)) (s : Fin (n + 1) →₀ ℕ) (c : R) :
    dehomogenize i (monomial s c) =
      monomial (Finsupp.equivFunOnFinite.symm (s ∘ i.succAbove)) c := by
  rw [monomial_eq, monomial_eq, map_mul, dehomogenize, algHom_C,
    Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp), map_prod,
    Fin.prod_univ_succAbove _ i]
  simp

/-- Every exponent of the dehomogenization of `p` is the restriction to the retained coordinates of
an exponent of `p`. -/
theorem exists_mem_support_of_mem_support_dehomogenize (i : Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) R} {c : Fin n →₀ ℕ} (hc : c ∈ (dehomogenize i p).support) :
    ∃ s ∈ p.support, Finsupp.equivFunOnFinite.symm (s ∘ i.succAbove) = c := by
  classical
  rw [p.as_sum, map_sum] at hc
  obtain ⟨s, hs, h⟩ := Finset.mem_biUnion.1 (support_sum hc)
  rw [dehomogenize_monomial] at h
  exact ⟨s, hs, (Finset.mem_singleton.1 (support_monomial_subset h)).symm⟩

/-- Substituting after adjoining the omitted variable recovers the original polynomial.
In particular, every affine polynomial is the dehomogenization of a polynomial. -/
@[simp]
theorem dehomogenize_rename_succAbove (i : Fin (n + 1)) (p : MvPolynomial (Fin n) R) :
    dehomogenize i (rename i.succAbove p) = p := by
  rw [dehomogenize, aeval_rename, Fin.insertNth_comp_succAbove, aeval_X_left_apply]

/-- Evaluation in an affine chart at a point of an `R`-algebra is evaluation of the homogeneous
coordinates with the chosen coordinate equal to one. -/
@[simp]
theorem aeval_dehomogenize {S : Type*} [CommSemiring S] [Algebra R S] (i : Fin (n + 1))
    (p : MvPolynomial (Fin (n + 1)) R) (a : Fin n → S) :
    aeval a (dehomogenize i p) = aeval (i.insertNth 1 a) p := by
  have h : (aeval a).comp (dehomogenize (R := R) i) = aeval (i.insertNth 1 a) := by
    ext j
    refine Fin.succAboveCases i ?_ (fun l ↦ ?_) j <;> simp
  exact AlgHom.congr_fun h p

/-- Evaluation in an affine chart is evaluation of the homogeneous coordinates with
the chosen coordinate equal to one. -/
@[simp]
theorem eval_dehomogenize (i : Fin (n + 1)) (p : MvPolynomial (Fin (n + 1)) R)
    (a : Fin n → R) :
    eval a (dehomogenize i p) = eval (i.insertNth 1 a) p :=
  aeval_dehomogenize i p a

/-- If `z * x i = 1`, evaluating the dehomogenization at the `i`-th coordinate at the products of
`z` with the other entries of `x` is evaluating the polynomial at `z • x`. -/
theorem _root_.MvPolynomial.aeval_mul_dehomogenize {S : Type*} [CommSemiring S] [Algebra R S]
    (p : MvPolynomial (Fin (n + 1)) R) (i : Fin (n + 1)) {x : Fin (n + 1) → S} {z : S}
    (hz : z * x i = 1) :
    aeval (fun j ↦ z * x (i.succAbove j)) (dehomogenize i p) = aeval (z • x) p := by
  rw [aeval_dehomogenize]
  congr 2
  ext l
  refine Fin.succAboveCases i ?_ (fun j ↦ ?_) l <;> simp [hz]

/-- Dehomogenization does not increase the total degree. -/
theorem totalDegree_dehomogenize_le (i : Fin (n + 1)) (p : MvPolynomial (Fin (n + 1)) R) :
    (dehomogenize i p).totalDegree ≤ p.totalDegree := by
  rw [dehomogenize]
  refine (totalDegree_aeval_le p fun j _ ↦ ?_).trans_eq (mul_one _)
  refine Fin.succAboveCases i ?_ (fun l ↦ ?_) j
  · simp
  · rw [Fin.insertNth_apply_succAbove]
    exact totalDegree_X_le l

/-- For a homogeneous `p` of degree `d` and an exponent `s` of total degree `d`, the coefficient
of `p` at `s` is the coefficient of the affine equation at the restriction of `s` to the retained
coordinates. The `i`-th entry of `s` is determined by the others, so no information is lost. -/
theorem coeff_dehomogenize_of_isHomogeneous {p : MvPolynomial (Fin (n + 1)) R} {d : ℕ}
    (hp : p.IsHomogeneous d) (i : Fin (n + 1)) {s : Fin (n + 1) →₀ ℕ} (hs : s.degree = d) :
    (dehomogenize i p).coeff (Finsupp.equivFunOnFinite.symm (s ∘ i.succAbove)) = p.coeff s := by
  classical
  -- The total degree of an exponent splits into its `i`-th entry and the retained entries.
  have hdeg (t : Fin (n + 1) →₀ ℕ) : t.degree = t i + ∑ m, t (i.succAbove m) := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succAbove _ i]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum]
  simp_rw [dehomogenize_monomial, coeff_monomial]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t ht hne
    refine ite_eq_right fun h ↦ hne ?_
    have hts : ∀ m, t (i.succAbove m) = s (i.succAbove m) := fun m ↦ by
      simpa using (DFunLike.congr_fun h m).symm
    -- By homogeneity `t` has total degree `d`, which fixes its `i`-th entry.
    have ht' : t.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.mp ht)
    have hti : t i = s i := by
      have h1 := hdeg t
      have h2 := hdeg s
      simp only [hts] at h1
      omega
    ext l
    exact Fin.succAboveCases i hti hts l
  · intro h
    simp [notMem_support_iff.mp h]

/-- For a homogeneous `p` of degree `d`, the coefficient of `X_j ^ d` in the affine equation is
the coefficient of the corresponding power `X_{i.succAbove j} ^ d` in `p`. -/
theorem coeff_dehomogenize_single {p : MvPolynomial (Fin (n + 1)) R} {d : ℕ}
    (hp : p.IsHomogeneous d) (i : Fin (n + 1)) (j : Fin n) :
    (dehomogenize i p).coeff (Finsupp.single j d) =
      p.coeff (Finsupp.single (i.succAbove j) d) := by
  rw [← coeff_dehomogenize_of_isHomogeneous hp i (by simp)]
  congr 1
  ext l
  simp [Finsupp.single_apply, Fin.succAbove_right_injective.eq_iff]

/-- **Dehomogenization is injective on homogeneous polynomials of a fixed degree**: a homogeneous
polynomial is determined by its degree and its equation in any standard affine chart. -/
theorem dehomogenize_injOn (i : Fin (n + 1)) (d : ℕ) :
    Set.InjOn (dehomogenize (R := R) i) {p | p.IsHomogeneous d} := by
  intro p hp q hq h
  ext s
  by_cases hs : s.degree = d
  · rw [← coeff_dehomogenize_of_isHomogeneous hp i hs,
      ← coeff_dehomogenize_of_isHomogeneous hq i hs, h]
  · rw [hp.coeff_eq_zero hs, hq.coeff_eq_zero hs]

/-- Dehomogenizing a nonzero homogeneous polynomial in any standard affine chart produces a nonzero
polynomial. -/
theorem dehomogenize_ne_zero_of_isHomogeneous {d : ℕ} (i : Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) R} (hp : p.IsHomogeneous d) (hne : p ≠ 0) :
    dehomogenize i p ≠ 0 := fun hzero ↦
  hne <| dehomogenize_injOn i d hp (isHomogeneous_zero _ _ _) (by simpa using hzero)

/-- **Homogenization**: every polynomial `p` in `n` variables of total degree at most `N` is the
equation in the `i`-th standard affine chart of a homogeneous polynomial of degree `N` in `n + 1`
variables, obtained by padding each homogeneous component of `p` with a power of `X_i`. -/
theorem exists_isHomogeneous_dehomogenize_eq (i : Fin (n + 1)) {p : MvPolynomial (Fin n) R}
    {N : ℕ} (hp : p.totalDegree ≤ N) :
    ∃ q : MvPolynomial (Fin (n + 1)) R, q.IsHomogeneous N ∧ dehomogenize i q = p := by
  set p' := rename i.succAbove p
  have hp' : p'.totalDegree ≤ N := (totalDegree_rename_le _ _).trans hp
  refine ⟨p'.homogenizeWith (X i) N, isHomogeneous_homogenizeWith (isHomogeneous_X R i), ?_⟩
  rw [apply_homogenizeWith_eq_of_map_eq_one _ (by simp) hp', dehomogenize_rename_succAbove]

/-- Changing coefficients commutes with dehomogenization. -/
@[simp]
theorem map_dehomogenize {S : Type*} [CommSemiring S] (f : R →+* S)
    (i : Fin (n + 1)) (p : MvPolynomial (Fin (n + 1)) R) :
    map f (dehomogenize i p) = dehomogenize i (map f p) := by
  simp only [dehomogenize, aeval_def, algebraMap_eq]
  rw [map_eval₂]
  congr 1
  ext l
  refine Fin.succAboveCases i ?_ (fun j ↦ ?_) l <;> simp

/-- Partial differentiation in a retained coordinate commutes with dehomogenization. -/
@[simp]
theorem pderiv_dehomogenize (i : Fin (n + 1)) (j : Fin n)
    (p : MvPolynomial (Fin (n + 1)) R) :
    pderiv j (dehomogenize i p) = dehomogenize i (pderiv (i.succAbove j) p) := by
  -- Follow the polynomial induction of Mathlib's `MvPolynomial.aeval_sumElim_pderiv_inl`,
  -- here over a commutative semiring and with the omitted coordinate indexed by `i`.
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [dehomogenize]
  | add p q hp hq => simp [hp, hq]
  | mul_X p l h =>
    refine Fin.succAboveCases i ?_ (fun k ↦ ?_) l
    · simp [h, dehomogenize_X]
    · simp [h, dehomogenize_X, Pi.single_apply, apply_ite,
        Fin.succAbove_right_injective.eq_iff]

/-- Euler's identity at a zero in an affine chart: the omitted partial derivative plus
the coordinate-weighted sum of the retained partial derivatives is zero. -/
theorem eval_pderiv_add_sum_dehomogenize (i : Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) R} {d : ℕ} (hp : p.IsHomogeneous d)
    (a : Fin n → R) (ha : eval a (dehomogenize i p) = 0) :
    eval (i.insertNth 1 a) (pderiv i p) +
      ∑ j : Fin n, a j * eval a (pderiv j (dehomogenize i p)) = 0 := by
  have he := congrArg (eval (i.insertNth 1 a)) hp.sum_X_mul_pderiv
  rw [map_sum, Fin.sum_univ_succAbove _ i] at he
  simp only [map_mul, eval_X, Fin.insertNth_apply_same, one_mul,
    Fin.insertNth_apply_succAbove, map_nsmul] at he
  rw [← eval_dehomogenize i p a, ha, nsmul_zero] at he
  simpa only [pderiv_dehomogenize, eval_dehomogenize] using he

/-- At a zero of a homogeneous equation, the homogeneous gradient vanishes if and only
if the gradient of the equation in any chosen affine chart vanishes. -/
theorem forall_eval_pderiv_eq_zero_iff_dehomogenize (i : Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) R} {d : ℕ} (hp : p.IsHomogeneous d)
    (a : Fin n → R) (ha : eval a (dehomogenize i p) = 0) :
    (∀ l, eval (i.insertNth 1 a) (pderiv l p) = 0) ↔
      ∀ j, eval a (pderiv j (dehomogenize i p)) = 0 := by
  constructor
  · intro h j
    rw [pderiv_dehomogenize, eval_dehomogenize]
    exact h _
  · intro h l
    refine Fin.succAboveCases i ?_ (fun j ↦ ?_) l
    · simpa only [h, mul_zero, Finset.sum_const_zero, add_zero] using
        eval_pderiv_add_sum_dehomogenize i hp a ha
    · rw [← eval_dehomogenize, ← pderiv_dehomogenize]
      exact h j

/-- A homogeneous gradient is nonzero at a zero of the equation exactly when the
affine gradient is nonzero. Over a field, this is the nonsingularity criterion. -/
theorem exists_eval_pderiv_ne_zero_iff_dehomogenize (i : Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) R} {d : ℕ} (hp : p.IsHomogeneous d)
    (a : Fin n → R) (ha : eval a (dehomogenize i p) = 0) :
    (∃ l, eval (i.insertNth 1 a) (pderiv l p) ≠ 0) ↔
      ∃ j, eval a (pderiv j (dehomogenize i p)) ≠ 0 := by
  simpa only [not_forall] using not_congr
    (forall_eval_pderiv_eq_zero_iff_dehomogenize i hp a ha)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Normalizing the images of the variables by the `i`-th coordinate gives a zero of the
dehomogenized ideal whenever the original algebra map kills the homogeneous ideal. -/
theorem _root_.Ideal.IsHomogeneous.map_dehomogenize_le_ker_aeval
    {A : Type*} [CommSemiring A] [Algebra R A] {I : Ideal (MvPolynomial (Fin (n + 1)) R)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) R))
    (ψ : MvPolynomial (Fin (n + 1)) R →ₐ[R] A) (hψ : ∀ f ∈ I, ψ f = 0)
    {i : Fin (n + 1)} {z : A} (hz : ψ (X i) * z = 1) :
    I.map (RingHomClass.toRingHom (dehomogenize (R := R) i)) ≤
      RingHom.ker (aeval (R := R) (fun j ↦ z * ψ (X (i.succAbove j))) :
        MvPolynomial (Fin n) R →+* A) :=
  Ideal.map_le_iff_le_comap.mpr fun f hf ↦ by
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_coe, RingHom.coe_coe,
      f.aeval_mul_dehomogenize i (x := fun j ↦ ψ (X j)) ((mul_comm _ _).trans hz)]
    exact hI.aeval_smul_comp_X_eq_zero ψ hψ z hf

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- At a zero of a homogeneous equation, the omitted partial derivative is determined
by the retained partial derivatives. -/
theorem eval_pderiv_eq_neg_sum_dehomogenize (i : Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) R} {d : ℕ} (hp : p.IsHomogeneous d)
    (a : Fin n → R) (ha : eval a (dehomogenize i p) = 0) :
    eval (i.insertNth 1 a) (pderiv i p) =
      -∑ j : Fin n, a j * eval a (pderiv j (dehomogenize i p)) := by
  exact eq_neg_of_add_eq_zero_left (eval_pderiv_add_sum_dehomogenize i hp a ha)

end CommRing

section Semifield

variable {k : Type*} [Semifield k]

/-- At a homogeneous point whose `i`-th coordinate is nonzero, evaluation in the
standard affine chart differs by the inverse `d`-th power of that coordinate. -/
theorem eval_dehomogenize_div (i : Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) k} {d : ℕ} (hp : p.IsHomogeneous d)
    (b : Fin (n + 1) → k) (hi : b i ≠ 0) :
    eval (fun j ↦ b (i.succAbove j) / b i) (dehomogenize i p) =
      (b i)⁻¹ ^ d * eval b p := by
  rw [eval_dehomogenize, Fin.insertNth_one_div_eq_inv_smul i b hi, hp.eval_smul]

/-- Over a semifield, a nonzero homogeneous coordinate can be normalized to one without
changing whether the gradient vanishes. The derivatives of the affine equation are
evaluated at the coordinate ratios. -/
theorem forall_eval_pderiv_eq_zero_iff_dehomogenize_div (i : Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) k} {d : ℕ} (hp : p.IsHomogeneous d)
    (b : Fin (n + 1) → k) (hi : b i ≠ 0) (hb : eval b p = 0) :
    (∀ l, eval b (pderiv l p) = 0) ↔
      ∀ j, eval (fun j ↦ b (i.succAbove j) / b i) (pderiv j (dehomogenize i p)) = 0 := by
  let a : Fin n → k := fun j ↦ b (i.succAbove j) / b i
  have ha : eval a (dehomogenize i p) = 0 := by
    rw [eval_dehomogenize_div i hp b hi, hb, mul_zero]
  rw [← forall_eval_pderiv_eq_zero_iff_dehomogenize i hp a ha]
  refine forall_congr' fun l ↦ ?_
  rw [← eval_dehomogenize, eval_dehomogenize_div i hp.pderiv b hi]
  simp [hi]

/-- Over a field, nonsingularity of a point of a homogeneous hypersurface is equivalent
to a nonzero partial derivative of the equation in any affine chart containing it.
For a plane equation this applies uniformly to all three standard charts. -/
theorem exists_eval_pderiv_ne_zero_iff_dehomogenize_div (i : Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) k} {d : ℕ} (hp : p.IsHomogeneous d)
    (b : Fin (n + 1) → k) (hi : b i ≠ 0) (hb : eval b p = 0) :
    (∃ l, eval b (pderiv l p) ≠ 0) ↔
      ∃ j, eval (fun j ↦ b (i.succAbove j) / b i) (pderiv j (dehomogenize i p)) ≠ 0 := by
  simpa only [not_forall] using not_congr
    (forall_eval_pderiv_eq_zero_iff_dehomogenize_div i hp b hi hb)

end Semifield

section Field

/-- A point is a zero of the dehomogenization of an ideal at the `i`-th coordinate exactly when the
point with the `i`-th coordinate `1` inserted is a zero of the ideal. -/
theorem mem_zeroLocus_map_dehomogenize_iff {k K : Type*} [Field k] [Field K] [Algebra k K]
    {I : Ideal (MvPolynomial (Fin (n + 1)) k)} {i : Fin (n + 1)} {a : Fin n → K} :
    a ∈ zeroLocus K (I.map (RingHomClass.toRingHom (dehomogenize (R := k) i))) ↔
      i.insertNth 1 a ∈ zeroLocus K I := by
  refine ⟨fun h f hf ↦ by simpa using h _ (Ideal.mem_map_of_mem _ hf), fun h f hf ↦ ?_⟩
  have hle : I.map (RingHomClass.toRingHom (dehomogenize (R := k) i)) ≤
      RingHom.ker (aeval (R := k) a : _ →+* K) :=
    Ideal.map_le_iff_le_comap.mpr fun g hg ↦ by simpa using h g hg
  exact RingHom.mem_ker.mp (hle hf)

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]

/-- **Nonsingularity of a projective hypersurface, chart by chart**: let `p` be homogeneous over
`k`, and suppose that at every zero of `p` in `K^(n + 1)` with `i`-th coordinate `1`, for an
algebraically closed extension `K` of `k`, some partial derivative of `p` is nonzero. Then in the
`i`-th standard affine chart the equation and its partial derivatives generate the unit ideal of
`k[X₁, …, Xₙ]`. -/
theorem span_insert_range_pderiv_dehomogenize_eq_top {p : MvPolynomial (Fin (n + 1)) k} {d : ℕ}
    (hp : p.IsHomogeneous d) (i : Fin (n + 1))
    (hsm : ∀ a : Fin n → K, aeval (i.insertNth 1 a) p = 0 →
      ∃ l, aeval (i.insertNth 1 a) (pderiv l p) ≠ 0) :
    Ideal.span (insert (dehomogenize i p) (Set.range fun j ↦ pderiv j (dehomogenize i p))) =
      ⊤ := by
  refine (span_eq_top_iff_forall_exists_aeval_ne_zero (K := K)).mpr fun a ↦ ?_
  by_cases ha : aeval a (dehomogenize i p) = 0
  · obtain ⟨l, hl⟩ := hsm a (by rwa [← aeval_dehomogenize])
    -- Transport the affine gradient criterion to the coefficients `K`.
    obtain ⟨j, hj⟩ := (exists_eval_pderiv_ne_zero_iff_dehomogenize i (hp.map (algebraMap k K)) a
      (by rwa [← map_dehomogenize, ← aeval_eq_eval, aeval_map_algebraMap K])).mp
      ⟨l, by rwa [pderiv_map, ← aeval_eq_eval, aeval_map_algebraMap K]⟩
    refine ⟨_, Set.mem_insert_of_mem _ ⟨j, rfl⟩, ?_⟩
    rwa [← map_dehomogenize, pderiv_map, ← aeval_eq_eval, aeval_map_algebraMap K] at hj
  · exact ⟨_, Set.mem_insert _ _, ha⟩

/-- The gradient is nonzero at every nonzero geometric zero of a homogeneous polynomial
if and only if each dehomogenization generates the unit ideal together with its partials. -/
theorem _root_.MvPolynomial.IsHomogeneous.forall_exists_aeval_pderiv_ne_zero_iff
    {P : MvPolynomial (Fin (n + 1)) k} {d : ℕ} (hP : P.IsHomogeneous d) :
    (∀ x : Fin (n + 1) → K, x ≠ 0 → MvPolynomial.aeval x P = 0 →
      ∃ j, MvPolynomial.aeval x (MvPolynomial.pderiv j P) ≠ 0) ↔
      ∀ i, Ideal.span (insert (dehomogenize i P)
        (Set.range fun j ↦ MvPolynomial.pderiv j (dehomogenize i P))) = ⊤ := by
  constructor
  · intro h i
    apply TauCeti.span_insert_range_pderiv_dehomogenize_eq_top (K := K) hP
    exact fun a ↦ h _ (fun he ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun he i))
  · intro h x hx hxQ
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    let a := fun j ↦ x (i.succAbove j) / x i
    let f := algebraMap k K
    have hm := hP.map f
    have hzero : eval x (map f P) = 0 := by
      rwa [← aeval_eq_eval, aeval_map_algebraMap K]
    have ha : MvPolynomial.aeval a (dehomogenize i P) = 0 := by
      rw [← aeval_map_algebraMap K, aeval_eq_eval, map_dehomogenize,
        eval_dehomogenize_div i hm x hi, hzero, mul_zero]
    obtain ⟨g, hg, hg₀⟩ := (span_eq_top_iff_forall_exists_aeval_ne_zero (K := K)).mp (h i) a
    rcases hg with rfl | ⟨j, rfl⟩
    · exact (hg₀ ha).elim
    · have hj : MvPolynomial.eval a
          (MvPolynomial.pderiv j (dehomogenize i (MvPolynomial.map f P))) ≠ 0 := by
        rwa [← map_dehomogenize, pderiv_map, ← aeval_eq_eval, aeval_map_algebraMap K]
      obtain ⟨l, hl⟩ :=
        (exists_eval_pderiv_ne_zero_iff_dehomogenize_div i hm x hi hzero).mpr ⟨j, hj⟩
      exact ⟨l, by rwa [pderiv_map, ← aeval_eq_eval, aeval_map_algebraMap K] at hl⟩

end Field

end TauCeti
