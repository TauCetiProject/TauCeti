/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.TraceForm
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Algebraic.MvPolynomial
import TauCeti.Data.Finsupp.MonomialOrder.Basic
import TauCeti.LinearAlgebra.Eigenspace.Lmul
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.RingTheory.MvPolynomial.ZeroLocus

/-!
# Ideals with infinite-dimensional quotient

The theory of an ideal `I` of `k[X_σ]` with finite-dimensional quotient `A = k[X_σ] ⧸ I` relates
the points of `I` to the linear algebra of `A`: the point count
`TauCeti.card_zeroLocus_eq_finrank_iff_isRadical`, the eigenvalue theorem
`MvPolynomial.hasEigenvalue_lmul_iff`, the joint eigenvectors
`MvPolynomial.zeroLocus_eq_setOf_exists_eigenvector`, the type of the real trace form
`TauCeti.sigPos_sigNeg_traceForm` and the count of real solutions `Ideal.signature_traceFormOf`.
This file shows on three examples that none of them survives without finite dimension. In the
last two, Mathlib's conventions are what break the statements: `Module.finrank`, `sigPos` and
`sigNeg` are `0` in infinite dimension, as are `Nat.card` and `Set.ncard` of an infinite set.

* The zero ideal of `K[X_σ]`, `σ` nonempty: the quotient is a domain, so multiplication by the
  class of `X i` has no eigenvalue (`TauCeti.not_hasEigenvalue_lmul_mk_X_bot`) and the variables
  have no joint eigenvector (`TauCeti.setOf_exists_eigenvector_bot_eq_empty`), although every
  `a : σ → K` is a point (`MvPolynomial.zeroLocus_bot`).
* The ideal `(X i ^ 2)`, with a second variable `j ≠ i`, is not radical
  (`TauCeti.not_isRadical_span_X_sq`), but over an infinite field `K` its points, the `a` with
  `a i = 0`, are infinitely many, so their number `0` is the dimension `0` of its
  infinite-dimensional quotient (`TauCeti.card_zeroLocus_span_X_sq_eq_finrank`).
* The ideal `(X 0 ^ 2 + X 1 ^ 2)` of `ℝ[X 0, X 1]` has the single real point `0`
  (`TauCeti.zeroLocus_span_X_sq_add_X_sq`) and an infinite-dimensional quotient
  (`TauCeti.not_moduleFinite_quotient_span_X_sq_add_X_sq`). So it has more real points than the
  dimension of its quotient (`TauCeti.finrank_quotient_span_X_sq_add_X_sq_lt_card_zeroLocus`),
  whereas `card_algHom_le_finrank` bounds the number of points by that dimension in finite
  dimension. The positive index of inertia of the trace form vanishes, although the maximal ideal
  of the point `0` has residue field `ℝ`
  (`TauCeti.sigPos_traceForm_quotient_span_X_sq_add_X_sq_lt`), and the signature `0` of the
  trace form of `1` is not the number `1` of real points
  (`TauCeti.signature_traceFormOf_one_span_X_sq_add_X_sq_lt`). Its finite zero locus and
  infinite-dimensional quotient also show that finitely many real points do not force a
  finite-dimensional quotient over `ℝ`, so algebraic closure cannot be dropped from the
  implication from finitely many points to finite dimension.
  For the lexicographic order with `x > y`, the standard monomials of `(x² + y²)` are
  `yᵇ` and `x yᵇ` for all `b` (`TauCeti.standardMonomials_lex_span_X_sq_add_X_sq`).

The quotients are infinite-dimensional because an algebra map out of them takes a transcendental
value: `X i ^ 2` is killed by the evaluation `X i ↦ 0`, `X j ↦ T` into `k[T]`, and
`X 0 ^ 2 + X 1 ^ 2` by the evaluation `X 0 ↦ i T`, `X 1 ↦ T` into `ℂ[T]`.

## References

* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, Theorems 1.1, 5.1 and
  5.3.
* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, Proposition 2.1, Theorems 2.6 and 2.8.
-/

public section

namespace TauCeti

open MvPolynomial Module

/-! ### The zero ideal -/

section Bot

variable {σ K : Type*} [Field K]

/-- Multiplication by the class of a variable on the quotient of `MvPolynomial σ K` by the zero
ideal, which is infinite-dimensional, has no eigenvalue, although every `a : σ → K` is a point of
the zero ideal. -/
theorem not_hasEigenvalue_lmul_mk_X_bot (i : σ) (μ : K) :
    ¬(Algebra.lmul K (MvPolynomial σ K ⧸ (⊥ : Ideal (MvPolynomial σ K)))
      (Ideal.Quotient.mk ⊥ (X i))).HasEigenvalue μ := by
  rw [Algebra.hasEigenvalue_lmul_iff_eq_algebraMap, ← Ideal.Quotient.mk_algebraMap,
    Ideal.Quotient.eq, Ideal.mem_bot, sub_eq_zero]
  exact fun h ↦ transcendental_X K i (h ▸ isAlgebraic_algebraMap μ)

/-- For a nonempty `σ`, the multiplications by the classes of the variables on the quotient of
`MvPolynomial σ K` by the zero ideal have no joint eigenvector, although every `a : σ → K` is a
point of the zero ideal. -/
theorem setOf_exists_eigenvector_bot_eq_empty [Nonempty σ] :
    {a : σ → K | ∃ v : MvPolynomial σ K ⧸ (⊥ : Ideal (MvPolynomial σ K)), v ≠ 0 ∧
      ∀ i, Ideal.Quotient.mk ⊥ (X i) * v =
        algebraMap K (MvPolynomial σ K ⧸ (⊥ : Ideal (MvPolynomial σ K))) (a i) * v} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun a ⟨v, hv, h⟩ ↦ ?_
  let i := Classical.arbitrary σ
  exact not_hasEigenvalue_lmul_mk_X_bot i (a i) <| Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 (by simpa [Algebra.smul_def] using h i), hv⟩

end Bot

/-! ### The ideal `(X i ^ 2)` -/

section XSq

variable {σ k : Type*} [Field k]

/-- Over a domain `R`, the ideal `(X i ^ 2)` of `MvPolynomial σ R` is not radical: it contains
`X i ^ 2` but not `X i`. -/
theorem not_isRadical_span_X_sq {R : Type*} [CommRing R] [IsDomain R] (i : σ) :
    ¬(Ideal.span {(X i ^ 2 : MvPolynomial σ R)}).IsRadical := by
  intro h
  have hmem := (Ideal.isRadical_iff_pow_one_lt 2 one_lt_two).1 h (X i) (Ideal.subset_span rfl)
  rw [Ideal.mem_span_singleton] at hmem
  -- `X i` is not a unit, since the units of `MvPolynomial σ R` have total degree `0`.
  have hX : ¬IsUnit (X i : MvPolynomial σ R) := fun hu ↦ by
    simpa using (isUnit_iff_totalDegree_of_isReduced.1 hu).2
  have := (pow_dvd_pow_iff (X_ne_zero i) hX (n := 2) (m := 1)).1 (by simpa using hmem)
  omega

/-- The points of `(X i ^ 2)` in an extension `K` of `k` are the `a` with `a i = 0`. -/
@[simp]
theorem zeroLocus_span_X_sq (K : Type*) [Field K] [Algebra k K] (i : σ) :
    zeroLocus K (Ideal.span {(X i ^ 2 : MvPolynomial σ k)}) = {a | a i = 0} := by
  ext a
  simp [zeroLocus_span]

/-- If `σ` has a variable `j` besides `i`, the quotient of `MvPolynomial σ k` by `(X i ^ 2)` is
infinite-dimensional: the class of `X j` is transcendental. -/
theorem not_moduleFinite_quotient_span_X_sq {i j : σ} (hij : i ≠ j) :
    ¬Module.Finite k (MvPolynomial σ k ⧸ Ideal.span {(X i ^ 2 : MvPolynomial σ k)}) := by
  classical
  intro _
  -- The evaluation `X i ↦ 0`, `X l ↦ T` for `l ≠ i` kills `X i ^ 2` and sends `X j` to `T`.
  let ψ : MvPolynomial σ k →ₐ[k] Polynomial k := aeval (Function.update (fun _ ↦ .X) i 0)
  have hψ : Ideal.span {(X i ^ 2 : MvPolynomial σ k)} ≤
      RingHom.ker (ψ : MvPolynomial σ k →+* Polynomial k) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    simp [ψ]
  have hj : ψ (X j) = .X := by simp [ψ, hij.symm]
  have := (Algebra.IsAlgebraic.isAlgebraic (R := k)
    (Ideal.Quotient.mkₐ k (Ideal.span {(X i ^ 2 : MvPolynomial σ k)}) (X j))).algHom
      (Ideal.Quotient.liftₐ _ ψ fun _ ha ↦ RingHom.mem_ker.1 (hψ ha))
  rw [← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp, hj] at this
  exact Polynomial.transcendental_X k this

/-- If `σ` has a variable `j` besides `i` and `K` is an infinite field containing `k`, the
non-radical ideal `(X i ^ 2)` has as many points in `K` as the dimension of its quotient: both are
`0` by convention, the points being infinitely many and the quotient infinite-dimensional. -/
theorem card_zeroLocus_span_X_sq_eq_finrank (K : Type*) [Field K] [Infinite K] [Algebra k K]
    {i j : σ} (hij : i ≠ j) :
    Nat.card (zeroLocus K (Ideal.span {(X i ^ 2 : MvPolynomial σ k)})) =
      finrank k (MvPolynomial σ k ⧸ Ideal.span {(X i ^ 2 : MvPolynomial σ k)}) := by
  classical
  rw [finrank_of_not_finite (not_moduleFinite_quotient_span_X_sq hij), zeroLocus_span_X_sq]
  have : Infinite {a : σ → K | a i = 0} := Set.infinite_coe_iff.2 <|
    Set.infinite_of_injective_forall_mem (Pi.single_injective j) fun t ↦ by
      simp [hij]
  exact Nat.card_eq_zero_of_infinite

end XSq

/-! ### The ideal `(X 0 ^ 2 + X 1 ^ 2)` of `ℝ[X 0, X 1]` -/

section XSqAddXSq

section Lex

open _root_.MonomialOrder

/-- Over a nontrivial commutative semiring, the lexicographically standard monomials of
`(x² + y²)` with `x > y` are exactly the monomials of degree at most one in `x`. -/
theorem standardMonomials_lex_span_X_sq_add_X_sq {R : Type*} [CommSemiring R] [Nontrivial R] :
    lex.standardMonomials (Ideal.span {(X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) R)}) =
      {c | c 0 < 2} := by
  have hlt : lex.degree (X 1 ^ 2 : MvPolynomial (Fin 2) R) ≺[lex]
      lex.degree (X 0 ^ 2 : MvPolynomial (Fin 2) R) := by
    rw [degree_X_pow, degree_X_pow]
    exact single_lex_lt_single_of_lt Fin.zero_lt_one 2 two_ne_zero
  set f : MvPolynomial (Fin 2) R := X 0 ^ 2 + X 1 ^ 2
  have hf : lex.Monic f := (lex.monic_X_pow 0 2).add_of_lt hlt
  have hG := lex.isGroebnerBasis_singleton_of_leadingCoeff_mem_nonZeroDivisors
    hf.isUnit_leadingCoeff.mem_nonZeroDivisors
  have hd : lex.degree f = Finsupp.single 0 2 := by
    simp only [f, degree_add_of_lt hlt, degree_X_pow]
  ext c
  rw [hG.mem_standardMonomials_iff]
  simp [hf.ne_zero, hd, Finsupp.single_le_iff]

/-- No nonzero polynomial in `(x² + y²)` over a commutative semiring has a pure power of `y`
as its lexicographic leading monomial for `x > y`. -/
example {R : Type*} [CommSemiring R] {p : MvPolynomial (Fin 2) R}
    (hp : p ∈ Ideal.span {X 0 ^ 2 + X 1 ^ 2}) (hp₀ : p ≠ 0) (n : ℕ) :
    lex.degree p ≠ Finsupp.single 1 n := by
  have : Nontrivial R := nontrivial_of_ne _ _ (lex.leadingCoeff_ne_zero_iff.mpr hp₀)
  have hs : Finsupp.single 1 n ∈ lex.standardMonomials
      (Ideal.span {(X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) R)}) := by
    simp [standardMonomials_lex_span_X_sq_add_X_sq]
  exact fun h ↦ mem_standardMonomials_iff.mp hs p hp hp₀ h.le

end Lex

/-- The only real point of `(X 0 ^ 2 + X 1 ^ 2)` is `0`. -/
@[simp]
theorem zeroLocus_span_X_sq_add_X_sq :
    zeroLocus ℝ (Ideal.span {(X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)}) = {0} := by
  ext a
  simp [zeroLocus_span, funext_iff, Fin.forall_fin_two,
    add_eq_zero_iff_of_nonneg_left (sq_nonneg (a 0)) (sq_nonneg (a 1))]

/-- The quotient of `ℝ[X 0, X 1]` by `(X 0 ^ 2 + X 1 ^ 2)` is infinite-dimensional: the class of
`X 1` is transcendental. -/
theorem not_moduleFinite_quotient_span_X_sq_add_X_sq :
    ¬Module.Finite ℝ
      (MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {(X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)}) := by
  intro _
  -- The evaluation `X 0 ↦ i T`, `X 1 ↦ T` into `ℂ[T]` kills `X 0 ^ 2 + X 1 ^ 2` and sends `X 1`
  -- to `T`.
  let ψ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℂ :=
    aeval ![Polynomial.C Complex.I * Polynomial.X, Polynomial.X]
  have hψ : Ideal.span {(X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)} ≤
      RingHom.ker (ψ : MvPolynomial (Fin 2) ℝ →+* Polynomial ℂ) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    simp [ψ, mul_pow, ← Polynomial.C_pow]
  have h1 : ψ (X 1) = .X := by simp [ψ]
  have := (Algebra.IsAlgebraic.isAlgebraic (R := ℝ)
    (Ideal.Quotient.mkₐ ℝ (Ideal.span {(X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)}) (X 1))).algHom
      (Ideal.Quotient.liftₐ _ ψ fun _ ha ↦ RingHom.mem_ker.1 (hψ ha))
  rw [← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp, h1] at this
  exact (Polynomial.transcendental_X ℂ).of_tower_top ℝ this

/-- The ideal `(X 0 ^ 2 + X 1 ^ 2)` of `ℝ[X 0, X 1]` has more real points than the dimension of
its quotient: one point, and dimension `0` by convention, the quotient being
infinite-dimensional. -/
theorem finrank_quotient_span_X_sq_add_X_sq_lt_card_zeroLocus :
    finrank ℝ
        (MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {(X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)}) <
      Nat.card (zeroLocus ℝ (Ideal.span {(X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)})) := by
  simp [finrank_of_not_finite not_moduleFinite_quotient_span_X_sq_add_X_sq]

/-- The quotient of `ℝ[X 0, X 1]` by `(X 0 ^ 2 + X 1 ^ 2)` has exactly one maximal ideal with
residue field of dimension `1` over `ℝ`: the kernel of evaluation at the only real point `0`. -/
private theorem card_maximalSpectrum_finrank_eq_one :
    Nat.card {𝔪 : MaximalSpectrum
        (MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {(X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)}) //
      finrank ℝ (_ ⧸ 𝔪.asIdeal) = 1} = 1 := by
  have hZ := zeroLocus_span_X_sq_add_X_sq
  set I := Ideal.span {(X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)}
  -- The `ℝ`-algebra maps `A → ℝ` are the real points of `I`, of which there is exactly one.
  have : Subsingleton (zeroLocus ℝ I) := by
    rw [hZ]
    infer_instance
  have : Subsingleton (MvPolynomial (Fin 2) ℝ ⧸ I →ₐ[ℝ] ℝ) :=
    (Ideal.zeroLocusEquivAlgHom I).symm.subsingleton
  let φ₀ := Ideal.zeroLocusEquivAlgHom I ⟨0, by rw [hZ]; exact Set.mem_singleton 0⟩
  have hsurj : Function.Surjective φ₀ := fun r ↦ ⟨algebraMap ℝ _ r, by simp⟩
  have hmax := RingHom.ker_isMaximal_of_surjective (φ₀ : MvPolynomial (Fin 2) ℝ ⧸ I →+* ℝ) hsurj
  refine Nat.card_eq_one_iff_exists.2 ⟨⟨⟨_, hmax⟩, ?_⟩, ?_⟩
  · rw [(Ideal.quotientKerAlgEquivOfSurjective hsurj).toLinearEquiv.finrank_eq, finrank_self]
  · rintro ⟨𝔪, h𝔪⟩
    -- A residue field of dimension `1` is `ℝ`, so `𝔪` is the kernel of an `ℝ`-algebra map
    -- `A → ℝ`, which is `φ₀`.
    let e := AlgEquiv.ofBijective (Algebra.ofId ℝ (_ ⧸ 𝔪.asIdeal))
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h𝔪)
    let φ := (e.symm : _ →ₐ[ℝ] ℝ).comp (Ideal.Quotient.mkₐ ℝ 𝔪.asIdeal)
    have hle : RingHom.ker (φ₀ : _ →+* ℝ) ≤ 𝔪.asIdeal := fun a ha ↦ by
      rw [RingHom.mem_ker, Subsingleton.elim φ₀ φ] at ha
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa [φ, e] using congrArg e ha
    exact Subtype.ext (MaximalSpectrum.ext (hmax.eq_of_le 𝔪.isMaximal.ne_top hle).symm)

/-- The trace form of the infinite-dimensional quotient of `ℝ[X 0, X 1]` by `(X 0 ^ 2 + X 1 ^ 2)`
has positive index `0`, which is less than the number of maximal ideals with residue field of
dimension `1` over `ℝ` (there is one) plus the number with residue field of dimension `2`. -/
theorem sigPos_traceForm_quotient_span_X_sq_add_X_sq_lt :
    sigPos (Algebra.traceForm ℝ (MvPolynomial (Fin 2) ℝ ⧸
        Ideal.span {(X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)})).toQuadraticMap <
      Nat.card {𝔪 : MaximalSpectrum (MvPolynomial (Fin 2) ℝ ⧸
          Ideal.span {(X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)}) //
          finrank ℝ (_ ⧸ 𝔪.asIdeal) = 1} +
        Nat.card {𝔪 : MaximalSpectrum (MvPolynomial (Fin 2) ℝ ⧸
          Ideal.span {(X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)}) //
          finrank ℝ (_ ⧸ 𝔪.asIdeal) = 2} := by
  rw [QuadraticForm.sigPos_eq_zero_of_not_finite _ not_moduleFinite_quotient_span_X_sq_add_X_sq,
    card_maximalSpectrum_finrank_eq_one]
  omega

/-- The trace form of `1` on the infinite-dimensional quotient of `ℝ[X 0, X 1]` by
`(X 0 ^ 2 + X 1 ^ 2)` has signature `0`, which is less than the number `1` of real points at
which `1` is positive minus the number `0` at which it is negative. -/
theorem signature_traceFormOf_one_span_X_sq_add_X_sq_lt :
    (sigPos ((Ideal.span {(X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)}).traceFormOf
        1).toQuadraticMap : ℤ) -
        sigNeg ((Ideal.span {(X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)}).traceFormOf
          1).toQuadraticMap <
      ({a ∈ zeroLocus ℝ (Ideal.span {(X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)}) |
          0 < eval a 1}.ncard : ℤ) -
        {a ∈ zeroLocus ℝ (Ideal.span {(X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)}) |
          eval a 1 < 0}.ncard := by
  rw [QuadraticForm.sigPos_eq_zero_of_not_finite _ not_moduleFinite_quotient_span_X_sq_add_X_sq,
    QuadraticForm.sigNeg_eq_zero_of_not_finite _ not_moduleFinite_quotient_span_X_sq_add_X_sq]
  simp [not_lt.2 zero_le_one]

end XSqAddXSq

end TauCeti
