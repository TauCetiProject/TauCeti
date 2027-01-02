/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.Weight
public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Order.Interval.Set.SuccPred
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.LinearAlgebra.Basis.Pi
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.LinearAlgebra.Basis.Submodule

/-!
# The submodules of polynomials of bounded total degree

Mathlib's `MvPolynomial.restrictTotalDegree σ R m` is the submodule of polynomials of total degree
at most `m`. This file records that these submodules increase with `m`, that a monomial of degree
at most `m` lies in the `m`-th one, and that the `m`-th one is spanned by those monomials, so that
a linear statement about polynomials of bounded degree reduces to monomials. These monomials form
a basis whose coordinates are the coefficients, giving finite coordinates on tuples of
bounded-degree polynomials; evaluating such tuples is faithful over an infinite integral domain,
by Mathlib's `MvPolynomial.funext`. Raising the degree bound leaves the evaluation unchanged and
zero-pads the coordinates. The homogeneous polynomials of degree `d` have the analogous
coordinates, from `TauCeti.homogeneousMonomialBasis`, and evaluation, and their inclusion among
the polynomials of total degree at most `d` again zero-pads the coordinates. As a spanning family,
the monomials may be replaced by products `∏ᵢ Sₖᵢ(Xᵢ)` of the members of a polynomial sequence
`S` in the separate variables, for instance the integer-valued binomial polynomials.

## Main results

* `MvPolynomial.restrictTotalDegree_mono`: the submodules increase with the degree bound.
* `MvPolynomial.totalDegreeLT`, `MvPolynomial.mem_totalDegreeLT`: the polynomials of total degree
  `< m` together with `0`, which is `⊥` for `m = 0` and `restrictTotalDegree σ R (m - 1)`
  otherwise, so finite over a finite set of variables.
* `MvPolynomial.totalDegreeLE`, `MvPolynomial.totalDegreeLE_natCast`: the polynomials of total
  degree at most an integer `j`, so that degree bounds can be lowered without truncation; it is
  `⊥` for `j < 0` and `restrictTotalDegree σ R j` for `j : ℕ`. Multiplication by a variable
  raises the bound by one (`MvPolynomial.X_mul_mem_totalDegreeLE`), a partial derivative lowers
  it by one (`MvPolynomial.pderiv_mem_totalDegreeLE`).
* `MvPolynomial.finite_and_ncard_setOf_totalDegree_le_coeff_mem_le`: in finitely many variables,
  the polynomials of total degree at most `d` with coefficients in a finite set `Q` are finite in
  number, at most `#Q` to the power of the number of exponents of degree at most `d`.
* `MvPolynomial.monomial_mem_restrictTotalDegree`: a monomial of degree at most `m` has total
  degree at most `m`.
* `MvPolynomial.isHomogeneous_of_mem_restrictTotalDegree`: a polynomial of total degree at most
  `n` without terms of degree below `n` is homogeneous of degree `n`; in degree two,
  `MvPolynomial.isHomogeneous_two_of_mem_restrictTotalDegree` says that a polynomial of total
  degree at most two without constant and linear terms is a quadratic form.
* `MvPolynomial.restrictTotalDegree_eq_span`: the monomials of degree at most `m` span the
  polynomials of total degree at most `m`.
* `MvPolynomial.map_aeval_restrictTotalDegree_eq_span`: the values at a point of the polynomials of
  total degree at most `m` are spanned by the values of these monomials.
* `MvPolynomial.basisRestrictTotalDegree`: the monomial basis of the polynomials of total degree
  at most `m`, whose coordinates are the coefficients
  (`MvPolynomial.coeff_basisRestrictTotalDegree_equivFun_symm`).
* `MvPolynomial.aeval_eq_sum_coeff_smul_prod_of_mem_restrictTotalDegree`: the value at a point of
  a polynomial of total degree at most `m` is the combination of the monomial values with its
  coefficients.
* `MvPolynomial.map_restrictTotalDegree_uniqueAlgEquiv`,
  `MvPolynomial.restrictTotalDegreeEquivDegreeLT`: in one variable, `uniqueAlgEquiv` identifies
  `restrictTotalDegree σ R d` with `Polynomial.degreeLT R (d + 1)`.
* `MvPolynomial.boundedCoefficientEquiv`: monomial coefficients as finite coordinates on tuples of
  bounded-degree polynomials.
* `MvPolynomial.tupleEvaluation`, `MvPolynomial.tupleEvaluation_injective`: evaluation of tuples
  of polynomials from a submodule as vector-valued functions is linear, and injective over an
  infinite integral domain, for instance for the polynomials of bounded total degree.
* `MvPolynomial.boundedCoefficientEquiv_inclusion_comp_eq_extendByZero`: including a submodule of
  polynomials supported on a set of exponents of degree at most `e` among the polynomials of total
  degree at most `e` extends the coefficients by zero.
* `MvPolynomial.boundedCoefficientEquiv_inclusion_comp`: raising the degree bound extends the
  finite coefficient coordinates by zero.
* `MvPolynomial.boundedCoefficientEquiv_inclusion_comp_homogeneous`: including homogeneous
  polynomials in a bounded-degree space extends their coordinates by zero.
* `MvPolynomial.mul_mem_restrictTotalDegree`: total degree bounds add under multiplication;
  conversely, over a ring without zero divisors, dividing by a nonzero factor `p` lowers the bound
  by the total degree of `p` (`MvPolynomial.mem_restrictTotalDegree_of_mul_mem`).
* `MvPolynomial.toMvPolynomial_mem_restrictTotalDegree`,
  `MvPolynomial.X_mul_toMvPolynomial_mem_restrictTotalDegree`: a univariate polynomial of degree
  at most `d`, written in one variable, has total degree at most `d`, and multiplying one of
  degree less than `d` by a variable gives total degree at most `d`.
* `MvPolynomial.aeval_mem_restrictTotalDegree`: substituting polynomials of total degree at most
  one, such as affine linear forms, for the variables occurring in a polynomial of total degree at
  most `m` gives a polynomial of total degree at most `m`, also when the substituted polynomials
  have coefficients in an `R`-algebra.
* `MvPolynomial.map_killCompl_restrictTotalDegree`: setting the variables outside the range of an
  injective renaming to zero maps the polynomials of total degree at most `m` onto those of total
  degree at most `m` in the remaining variables.
* `Submodule.exists_surjective_linearMap_restrictTotalDegree`: over an infinite field,
  restricting the polynomials of total degree at most `m` to a subspace `W`, in coordinates on
  `W`, is onto the polynomials of total degree at most `m` in `dim W` variables, with kernel the
  polynomials vanishing on `W`.
* `MvPolynomial.aeval_option_elim_one_X_mem_restrictTotalDegree`: setting the variable `none` to
  `1` does not raise the total degree.
* `MvPolynomial.span_prod_aeval_X_le`: products of a triangular family of one-variable polynomials
  in the separate variables lie in the span of the products of the original family.
* `Polynomial.Sequence.span_prod_aeval_X_eq_restrictTotalDegree`: the products `∏ᵢ Sₖᵢ(Xᵢ)` of
  a polynomial sequence with unit leading coefficients span the polynomials of bounded degree.
* `Module.Basis.apply_mem_of_monomial_degree_le`: a bilinear map takes values in a submodule on
  bounded-degree polynomials if it does so on basis vectors and bounded-degree monomials.
* `Module.Basis.constr_X_mul_mem_restrictTotalDegree`: multiplication by a linear form raises
  total degree by at most one.

## Attribution

`MvPolynomial.totalDegreeLE` is adapted from `New.Fischer.polyDegreeLE` in
`src/Lib/DiscreteSeries/Theta/FockDualPair.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0).
-/

public section

namespace MvPolynomial

variable {σ : Type*} {R : Type*} [CommSemiring R]

variable (σ R) in
/-- The polynomials of total degree at most `m` increase with `m`. -/
theorem restrictTotalDegree_mono : Monotone (restrictTotalDegree σ R) :=
  fun _ _ h p hp ↦
    (mem_restrictTotalDegree σ _ p).2 (((mem_restrictTotalDegree σ _ p).1 hp).trans h)

section TotalDegreeLT

variable (σ R) in
/-- The submodule of polynomials of total degree `< m`, together with `0`: it is `⊥` for `m = 0`
and `restrictTotalDegree σ R n` for `m = n + 1`. -/
noncomputable def totalDegreeLT : ℕ → Submodule R (MvPolynomial σ R)
  | 0 => ⊥
  | n + 1 => restrictTotalDegree σ R n

variable (σ R) in
/-- No nonzero polynomial has total degree `< 0`, so `totalDegreeLT σ R 0` is `⊥`. -/
@[simp]
theorem totalDegreeLT_zero : totalDegreeLT σ R 0 = ⊥ := by
  rw [totalDegreeLT]

variable (σ R) in
/-- The polynomials of total degree `< n + 1` are those of total degree at most `n`. -/
@[simp]
theorem totalDegreeLT_succ (n : ℕ) : totalDegreeLT σ R (n + 1) = restrictTotalDegree σ R n := by
  rw [totalDegreeLT]

/-- A polynomial lies in `totalDegreeLT σ R m` exactly when it is `0` or has total degree
`< m`. -/
theorem mem_totalDegreeLT {m : ℕ} {p : MvPolynomial σ R} :
    p ∈ totalDegreeLT σ R m ↔ p = 0 ∨ p.totalDegree < m := by
  cases m with
  | zero => simp
  | succ n =>
    rw [totalDegreeLT_succ, mem_restrictTotalDegree]
    refine ⟨fun h ↦ Or.inr (Nat.lt_succ_of_le h), ?_⟩
    rintro (rfl | h)
    · simp
    · exact Nat.le_of_lt_succ h

variable (σ R) in
/-- The polynomials of total degree `< m` have total degree at most `m - 1`. -/
theorem totalDegreeLT_le_restrictTotalDegree (m : ℕ) :
    totalDegreeLT σ R m ≤ restrictTotalDegree σ R (m - 1) := by
  cases m with
  | zero => simp
  | succ n => simp

/-- Among the polynomials of total degree at most `m - 1`, all belong to `totalDegreeLT σ R m`
when `m ≠ 0`, and only `0` belongs when `m = 0`. -/
theorem mem_totalDegreeLT_iff_of_mem_restrictTotalDegree {m : ℕ} {p : MvPolynomial σ R}
    (hp : p ∈ restrictTotalDegree σ R (m - 1)) : p ∈ totalDegreeLT σ R m ↔ (m = 0 → p = 0) := by
  cases m with
  | zero => simp
  | succ n => simpa using hp

/-- Over finitely many variables, the polynomials of total degree `< m` together with `0`
form a finite module. -/
instance [Finite σ] (m : ℕ) : Module.Finite R (totalDegreeLT σ R m) := by
  cases m with
  | zero => rw [totalDegreeLT_zero]; infer_instance
  | succ n => rw [totalDegreeLT_succ]; infer_instance

end TotalDegreeLT

/-- A polynomial of total degree at most `d` has zero coefficients at exponents of degree
above `d`. -/
theorem coeff_eq_zero_of_mem_restrictTotalDegree {d : ℕ} {p : MvPolynomial σ R}
    (hp : p ∈ restrictTotalDegree σ R d) {a : σ →₀ ℕ} (ha : d < a.degree) :
    p.coeff a = 0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  rw [← Finsupp.degree_apply]
  exact ((mem_restrictTotalDegree σ d p).mp hp).trans_lt ha

/-- In finitely many variables, the polynomials of total degree at most `d` all of whose
coefficients lie in a finite set `Q` form a finite set with at most `#Q ^ N` elements, where `N`
is the number of exponents of degree at most `d`: such a polynomial is determined by its
coefficients at these exponents. -/
theorem finite_and_ncard_setOf_totalDegree_le_coeff_mem_le [Finite σ] (d : ℕ) {Q : Set R}
    (hQ : Q.Finite) :
    {p : MvPolynomial σ R | p.totalDegree ≤ d ∧ ∀ s, p.coeff s ∈ Q}.Finite ∧
      {p : MvPolynomial σ R | p.totalDegree ≤ d ∧ ∀ s, p.coeff s ∈ Q}.ncard ≤
        Q.ncard ^ Nat.card {s : σ →₀ ℕ // s.degree ≤ d} := by
  set S := {p : MvPolynomial σ R | p.totalDegree ≤ d ∧ ∀ s, p.coeff s ∈ Q}
  have : Finite Q := hQ.to_subtype
  let f : S → ({s : σ →₀ ℕ // s.degree ≤ d} → Q) :=
    fun p s ↦ ⟨p.val.coeff s.val, p.property.2 s.val⟩
  have hf : Function.Injective f := by
    intro p p' h
    ext s
    by_cases hs : s.degree ≤ d
    · exact congrArg Subtype.val (congrFun h ⟨s, hs⟩)
    · have hmem (q : S) : q.val ∈ restrictTotalDegree σ R d :=
        (mem_restrictTotalDegree _ _ _).2 q.property.1
      rw [coeff_eq_zero_of_mem_restrictTotalDegree (hmem p) (not_le.1 hs),
        coeff_eq_zero_of_mem_restrictTotalDegree (hmem p') (not_le.1 hs)]
  refine ⟨Set.finite_coe_iff.1 (Finite.of_injective f hf), ?_⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq Q, ← Nat.card_fun]
  exact Nat.card_le_card_of_injective f hf

/-- A polynomial of total degree at most `n` whose coefficients vanish at all exponents of
degree below `n` is homogeneous of degree `n`. -/
theorem isHomogeneous_of_mem_restrictTotalDegree {n : ℕ} {p : MvPolynomial σ R}
    (hp : p ∈ restrictTotalDegree σ R n) (h : ∀ s : σ →₀ ℕ, s.degree < n → p.coeff s = 0) :
    p.IsHomogeneous n := by
  intro s hs
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
  exact le_antisymm (not_lt.1 fun hlt ↦ hs (coeff_eq_zero_of_mem_restrictTotalDegree hp hlt))
    (not_lt.1 fun hlt ↦ hs (h s hlt))

/-- A polynomial of total degree at most two without constant and linear terms is a quadratic
form. -/
theorem isHomogeneous_two_of_mem_restrictTotalDegree {p : MvPolynomial σ R}
    (hp : p ∈ restrictTotalDegree σ R 2) (h0 : p.coeff 0 = 0)
    (h1 : ∀ a, p.coeff (Finsupp.single a 1) = 0) : p.IsHomogeneous 2 := by
  refine isHomogeneous_of_mem_restrictTotalDegree hp fun s hs ↦ ?_
  obtain h | h : s.degree = 0 ∨ s.degree = 1 := by omega
  · rwa [(Finsupp.degree_eq_zero_iff s).1 h]
  · obtain ⟨a, rfl⟩ := (Finsupp.sum_eq_one_iff s).1 <| by rwa [Finsupp.sum, ← Finsupp.degree_apply]
    exact h1 a

/-- A monomial whose exponent has degree at most `m` has total degree at most `m`. -/
theorem monomial_mem_restrictTotalDegree {s : σ →₀ ℕ} {m : ℕ} (h : s.degree ≤ m) (r : R) :
    monomial s r ∈ restrictTotalDegree σ R m :=
  (mem_restrictTotalDegree σ m _).2 <| (totalDegree_monomial_le s r).trans <| by
    simpa [Finsupp.sum, Finsupp.degree_apply] using h

variable (σ R) in
/-- The polynomials of total degree at most `m` are those supported on exponents of degree at
most `m`. -/
theorem restrictTotalDegree_eq_restrictSupport (m : ℕ) :
    restrictTotalDegree σ R m = restrictSupport R {s : σ →₀ ℕ | s.degree ≤ m} := by
  simp only [restrictTotalDegree, Finsupp.sum, Finsupp.degree_apply]

variable (σ R) in
/-- The polynomials of total degree at most `m` are spanned by the monomials of degree at most
`m`. -/
theorem restrictTotalDegree_eq_span (m : ℕ) :
    restrictTotalDegree σ R m =
      Submodule.span R ((monomial · 1) '' {s : σ →₀ ℕ | s.degree ≤ m}) := by
  rw [restrictTotalDegree_eq_restrictSupport, restrictSupport_eq_span]

/-- The values at `x` of the polynomials of total degree at most `m` are spanned by the values
`∏ⱼ xⱼ ^ sⱼ` of the monomials of degree at most `m`. -/
theorem map_aeval_restrictTotalDegree_eq_span {A : Type*} [CommSemiring A] [Algebra R A]
    (x : σ → A) (m : ℕ) :
    (restrictTotalDegree σ R m).map (aeval x).toLinearMap =
      Submodule.span R (Set.range fun s : {s : σ →₀ ℕ // s.degree ≤ m} ↦
        (s : σ →₀ ℕ).prod fun j e ↦ x j ^ e) := by
  rw [restrictTotalDegree_eq_span, Submodule.map_span, ← Set.image_comp]
  congr 1
  ext y
  simp [aeval_monomial]

variable (σ R) in
/-- The monomial basis of the polynomials of total degree at most `m`, indexed by exponents of
degree at most `m`. -/
noncomputable def basisRestrictTotalDegree (m : ℕ) :
    Module.Basis {s : σ →₀ ℕ // s.degree ≤ m} R (restrictTotalDegree σ R m) :=
  (basisRestrictSupport R {s : σ →₀ ℕ | s.degree ≤ m}).map
    (LinearEquiv.ofEq _ _ (restrictTotalDegree_eq_restrictSupport σ R m).symm)

/-- The coordinate of a bounded-degree polynomial in the monomial basis is its coefficient. -/
@[simp]
theorem basisRestrictTotalDegree_repr_apply (m : ℕ) (p : restrictTotalDegree σ R m)
    (s : {s : σ →₀ ℕ // s.degree ≤ m}) :
    (basisRestrictTotalDegree σ R m).repr p s = (p : MvPolynomial σ R).coeff s := (rfl)

/-- A monomial basis vector of the bounded-degree polynomials is the corresponding monomial. -/
@[simp]
theorem coe_basisRestrictTotalDegree (m : ℕ) (s : {s : σ →₀ ℕ // s.degree ≤ m}) :
    (basisRestrictTotalDegree σ R m s : MvPolynomial σ R) = monomial s.val 1 := by
  rw [basisRestrictTotalDegree, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply]
  -- As in `basisRestrictTotalDegree`, the index `s` is read as an element of the set
  -- `{t | t.degree ≤ m}` that indexes `basisRestrictSupport`; the two subtypes agree by definition.
  exact basisRestrictSupport_apply_coe (s := {t : σ →₀ ℕ | t.degree ≤ m}) s

/-- The polynomial of total degree at most `m` with prescribed coordinates `y` in the monomial
basis has coefficient `y s` at each exponent `s` of degree at most `m`. -/
theorem coeff_basisRestrictTotalDegree_equivFun_symm [Finite σ] (m : ℕ)
    (y : {s : σ →₀ ℕ // s.degree ≤ m} → R) (s : {s : σ →₀ ℕ // s.degree ≤ m}) :
    (((basisRestrictTotalDegree σ R m).equivFun.symm y : restrictTotalDegree σ R m) :
      MvPolynomial σ R).coeff s = y s := by
  rw [← basisRestrictTotalDegree_repr_apply, ← Module.Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply]

/-- The value at `x` of a polynomial `p` of total degree at most `m` is the combination of the
values `∏ⱼ xⱼ ^ sⱼ` of the monomials of degree at most `m` with the coefficients of `p`. -/
theorem aeval_eq_sum_coeff_smul_prod_of_mem_restrictTotalDegree [Fintype σ] [DecidableEq σ]
    {A : Type*} [CommSemiring A] [Algebra R A] (x : σ → A) {m : ℕ} {p : MvPolynomial σ R}
    (hp : p ∈ restrictTotalDegree σ R m) :
    aeval x p =
      ∑ s : {s : σ →₀ ℕ // s.degree ≤ m}, p.coeff s • (s : σ →₀ ℕ).prod fun j e ↦ x j ^ e := by
  have h := congrArg (fun q : restrictTotalDegree σ R m ↦ aeval x (q : MvPolynomial σ R))
    ((basisRestrictTotalDegree σ R m).sum_repr ⟨p, hp⟩)
  simpa [aeval_monomial, Algebra.smul_def] using h.symm

private theorem setOf_degree_le_eq_lt [Unique σ] (d : ℕ) :
    {μ : σ →₀ ℕ | μ.degree ≤ d} = {μ : σ →₀ ℕ | μ default < d + 1} := by
  ext μ
  simp [Finsupp.degree_eq_sum]

/-- In one variable, `uniqueAlgEquiv` maps `restrictTotalDegree σ R d` onto
`Polynomial.degreeLT R (d + 1)`. -/
theorem map_restrictTotalDegree_uniqueAlgEquiv [Unique σ] (d : ℕ) :
    (restrictTotalDegree σ R d).map (uniqueAlgEquiv R σ).toLinearMap =
      Polynomial.degreeLT R (d + 1) := by
  rw [restrictTotalDegree_eq_restrictSupport, setOf_degree_le_eq_lt,
    map_restrictSupport_uniqueAlgEquiv]

variable (σ R) in
/-- In one variable, `uniqueAlgEquiv` restricts to an `R`-linear equivalence between
`restrictTotalDegree σ R d` and `Polynomial.degreeLT R (d + 1)`. -/
noncomputable def restrictTotalDegreeEquivDegreeLT [Unique σ] (d : ℕ) :
    restrictTotalDegree σ R d ≃ₗ[R] Polynomial.degreeLT R (d + 1) :=
  (uniqueAlgEquiv R σ).toLinearEquiv.ofSubmodules _ _
    (map_restrictTotalDegree_uniqueAlgEquiv d)

@[simp]
theorem coe_restrictTotalDegreeEquivDegreeLT_apply [Unique σ] (d : ℕ)
    (p : restrictTotalDegree σ R d) :
    (restrictTotalDegreeEquivDegreeLT σ R d p : Polynomial R) = uniqueAlgEquiv R σ p.val := (rfl)

@[simp]
theorem coe_restrictTotalDegreeEquivDegreeLT_symm_apply [Unique σ] (d : ℕ)
    (q : Polynomial.degreeLT R (d + 1)) :
    ((restrictTotalDegreeEquivDegreeLT σ R d).symm q : MvPolynomial σ R) =
      (uniqueAlgEquiv R σ).symm q.val := (rfl)

section TotalDegreeLE

variable (R) in
/-- The polynomials of total degree at most `j`, for an integer `j`. -/
noncomputable def totalDegreeLE (j : ℤ) : Submodule R (MvPolynomial σ R) :=
  restrictSupport R {d : σ →₀ ℕ | (d.degree : ℤ) ≤ j}

theorem mem_totalDegreeLE {j : ℤ} {P : MvPolynomial σ R} :
    P ∈ totalDegreeLE R j ↔ ∀ d ∈ P.support, (d.degree : ℤ) ≤ j := by
  simp [totalDegreeLE, mem_restrictSupport_iff, Set.subset_def]

/-- For a natural number `n`, `totalDegreeLE R n` is `restrictTotalDegree σ R n`. -/
theorem totalDegreeLE_natCast (n : ℕ) :
    totalDegreeLE (σ := σ) R n = restrictTotalDegree σ R n := by
  rw [restrictTotalDegree_eq_restrictSupport]
  simp only [totalDegreeLE, Nat.cast_le]

@[simp]
theorem mem_totalDegreeLE_natCast {n : ℕ} {P : MvPolynomial σ R} :
    P ∈ totalDegreeLE R n ↔ P.totalDegree ≤ n := by
  rw [totalDegreeLE_natCast, mem_restrictTotalDegree]

theorem totalDegreeLE_mono {j k : ℤ} (h : j ≤ k) :
    totalDegreeLE (σ := σ) R j ≤ totalDegreeLE R k :=
  restrictSupport_mono R fun _ (hd : _ ≤ j) ↦ hd.trans h

/-- There are no nonzero polynomials of negative degree. -/
theorem totalDegreeLE_eq_bot {j : ℤ} (hj : j < 0) : totalDegreeLE (σ := σ) R j = ⊥ := by
  refine eq_bot_iff.2 fun P hP ↦ (Submodule.mem_bot R).2 ?_
  ext d
  by_contra hd
  have := mem_totalDegreeLE.1 hP d (mem_support_iff.2 (Ne.symm hd ∘ Eq.symm))
  omega

instance [Finite σ] {j : ℤ} : Module.Finite R (totalDegreeLE (σ := σ) R j) := by
  rcases lt_or_ge j 0 with hj | hj
  · rw [totalDegreeLE_eq_bot hj]
    infer_instance
  · lift j to ℕ using hj
    rw [totalDegreeLE_natCast]
    infer_instance

/-- Multiplication by a variable raises the bound on the degree by one. -/
theorem X_mul_mem_totalDegreeLE {j : ℤ} {P : MvPolynomial σ R}
    (hP : P ∈ totalDegreeLE R j) (i : σ) : X i * P ∈ totalDegreeLE R (j + 1) := by
  rw [mem_totalDegreeLE] at hP ⊢
  intro d hd
  obtain ⟨e, he, rfl⟩ : ∃ e ∈ P.support, d = Finsupp.single i 1 + e := by
    have := support_X_mul (R := R) i P ▸ hd
    simpa [Finset.mem_map, eq_comm, add_comm] using this
  have := hP e he
  simp only [map_add, Finsupp.degree_single, Nat.cast_add, Nat.cast_one]
  omega

/-- A partial derivative lowers the bound on the degree by one. -/
theorem pderiv_mem_totalDegreeLE {j : ℤ} {P : MvPolynomial σ R}
    (hP : P ∈ totalDegreeLE R j) (i : σ) : pderiv i P ∈ totalDegreeLE R (j - 1) := by
  rw [mem_totalDegreeLE] at hP ⊢
  intro d hd
  have hd' : d + Finsupp.single i 1 ∈ P.support := by
    rw [mem_support_iff, coeff_pderiv] at hd
    rw [mem_support_iff]
    intro h
    exact hd (by simp [h])
  have := hP _ hd'
  simp only [map_add, Finsupp.degree_single, Nat.cast_add, Nat.cast_one] at this
  omega

end TotalDegreeLE

section Coordinates

variable {J : Type*}

variable (σ R J) in
/-- Monomial coefficients identify `J`-indexed tuples of polynomials of total degree at most `d`
with functions on the pairs of an index and an exponent of degree at most `d`. For finitely many
variables and indices this index type is finite, so these are finite coordinates. -/
noncomputable def boundedCoefficientEquiv [Finite σ] (d : ℕ) :
    (J → restrictTotalDegree σ R d) ≃ₗ[R] (J × {s : σ →₀ ℕ // s.degree ≤ d} → R) :=
  (basisRestrictTotalDegree σ R d).piEquivFun J

/-- A finite coefficient coordinate is the corresponding monomial coefficient of an entry. -/
@[simp] theorem boundedCoefficientEquiv_apply [Finite σ] {d : ℕ}
    (v : J → restrictTotalDegree σ R d) (i : J × {s : σ →₀ ℕ // s.degree ≤ d}) :
    boundedCoefficientEquiv σ R J d v i = (v i.1 : MvPolynomial σ R).coeff i.2 := by
  simp [boundedCoefficientEquiv]

/-- The tuple with prescribed finite coefficient coordinates has those monomial coefficients. -/
@[simp] theorem coeff_boundedCoefficientEquiv_symm_apply [Finite σ] {d : ℕ}
    (a : J × {s : σ →₀ ℕ // s.degree ≤ d} → R) (j : J) (s : {s : σ →₀ ℕ // s.degree ≤ d}) :
    (((boundedCoefficientEquiv σ R J d).symm a j : restrictTotalDegree σ R d) :
      MvPolynomial σ R).coeff s = a (j, s) :=
  (basisRestrictTotalDegree σ R d).repr_piEquivFun_symm_apply a j s

variable (J) in
/-- Evaluation of a tuple of polynomials from a submodule `S` as a vector-valued function on
points. It is linear in the tuple. -/
noncomputable def tupleEvaluation (S : Submodule R (MvPolynomial σ R)) :
    (J → S) →ₗ[R] (σ → R) → J → R where
  toFun v x j := eval x (v j : MvPolynomial σ R)
  map_add' v w := by
    funext x j
    simp
  map_smul' a v := by
    funext x j
    simp

/-- Coordinate evaluation of a tuple of polynomials from a submodule. -/
@[simp] theorem tupleEvaluation_apply {S : Submodule R (MvPolynomial σ R)} (v : J → S)
    (x : σ → R) (j : J) :
    tupleEvaluation J S v x j = eval x (v j : MvPolynomial σ R) := (rfl)

/-- Over an infinite integral domain, tuples of polynomials from a submodule are determined by
the functions they define: the evaluation map is faithful. -/
theorem tupleEvaluation_injective {R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    (S : Submodule R (MvPolynomial σ R)) : Function.Injective (tupleEvaluation J S) :=
  fun _ _ h =>
    _root_.funext fun j => Subtype.ext <| MvPolynomial.funext fun x => congrFun (congrFun h x) j

/-- Including a tuple of polynomials into a larger submodule does not change the function it
defines. -/
@[simp] theorem tupleEvaluation_inclusion_comp {S T : Submodule R (MvPolynomial σ R)}
    (h : S ≤ T) (v : J → S) :
    tupleEvaluation J T (Submodule.inclusion h ∘ v) = tupleEvaluation J S v := (rfl)

/-- Let `p` be a submodule of the polynomials of total degree at most `e` whose members have zero
coefficients at the exponents outside `Q`, all exponents in `Q` having degree at most `e`.
Including a tuple from `p` among the polynomials of total degree at most `e` extends its
coefficients at the exponents in `Q` by zero. -/
theorem boundedCoefficientEquiv_inclusion_comp_eq_extendByZero [Finite σ]
    {p : Submodule R (MvPolynomial σ R)} {e : ℕ} (hp : p ≤ restrictTotalDegree σ R e)
    {Q : (σ →₀ ℕ) → Prop} (hQ : ∀ s, Q s → s.degree ≤ e)
    (h0 : ∀ x ∈ p, ∀ s, ¬Q s → x.coeff s = 0) (v : J → p) :
    boundedCoefficientEquiv σ R J e (Submodule.inclusion hp ∘ v) =
      Function.ExtendByZero.linearMap R R
        (Prod.map (id : J → J) (Subtype.impEmbedding Q (fun s => s.degree ≤ e) hQ))
        (fun i : J × Subtype Q => (v i.1 : MvPolynomial σ R).coeff i.2) := by
  have hinj : Function.Injective
      (Prod.map (id : J → J) (Subtype.impEmbedding Q (fun s => s.degree ≤ e) hQ)) :=
    Function.injective_id.prodMap (Subtype.impEmbedding _ _ _).injective
  ext ⟨j, s, hs'⟩
  rw [Function.ExtendByZero.linearMap_apply]
  by_cases hs : Q s
  · -- The index `(j, ⟨s, hs'⟩)` is the image of `(j, ⟨s, hs⟩)` by definition.
    rw [show ((j, ⟨s, hs'⟩) : J × {s : σ →₀ ℕ // s.degree ≤ e}) =
      Prod.map id (Subtype.impEmbedding Q _ hQ) (j, ⟨s, hs⟩) from rfl, hinj.extend_apply]
    simp
  · rw [Function.extend_apply' _ _ _ ?_, Pi.zero_apply, boundedCoefficientEquiv_apply,
      Function.comp_apply, Submodule.coe_inclusion]
    · exact h0 _ (v j).property s hs
    · rintro ⟨⟨j', s', hs''⟩, he⟩
      exact hs (by cases he; exact hs'')

/-- Raising the degree bound from `d` to `d'` zero-pads the finite coefficient coordinates: they
are extended by zero along the inclusion of index types, so the new coordinates at exponents of
degree above `d` vanish. -/
theorem boundedCoefficientEquiv_inclusion_comp [Finite σ] {d d' : ℕ} (h : d ≤ d')
    (v : J → restrictTotalDegree σ R d) :
    boundedCoefficientEquiv σ R J d' (Submodule.inclusion (restrictTotalDegree_mono σ R h) ∘ v) =
      Function.ExtendByZero.linearMap R R (Prod.map (id : J → J)
          (Subtype.impEmbedding (fun s : σ →₀ ℕ => s.degree ≤ d) (fun s => s.degree ≤ d')
            fun _ hs => hs.trans h))
        (boundedCoefficientEquiv σ R J d v) := by
  rw [boundedCoefficientEquiv_inclusion_comp_eq_extendByZero _ (Q := fun s => s.degree ≤ d)
    (fun _ hs => hs.trans h)
    (fun _ hx _ hs => coeff_eq_zero_of_mem_restrictTotalDegree hx (not_le.1 hs)) v]
  congr 1
  ext i
  exact (boundedCoefficientEquiv_apply v i).symm

/-! ### Homogeneous coordinates

The homogeneous polynomials of degree `d` lie among those of total degree at most `d`. Their
monomial coordinates `(homogeneousMonomialBasis d).piEquivFun J` are indexed by the exponents of
degree exactly `d`, their evaluation is `tupleEvaluation`, and including them in a bounded-degree
space extends these coordinates by zero. -/

variable (σ R) in
/-- A homogeneous polynomial of degree `d` has total degree at most every `e ≥ d`. -/
theorem homogeneousSubmodule_le_restrictTotalDegree {d e : ℕ} (h : d ≤ e) :
    homogeneousSubmodule σ R d ≤ restrictTotalDegree σ R e := fun p hp =>
  (mem_restrictTotalDegree σ e p).2 <|
    ((mem_homogeneousSubmodule d p).1 hp).totalDegree_le.trans h

/-- Including homogeneous polynomials of degree `d` in the polynomials of total degree at most
`e ≥ d` extends their coefficient coordinates by zero along the inclusion of exponents of degree
`d` among those of degree at most `e`. -/
theorem boundedCoefficientEquiv_inclusion_comp_homogeneous [Finite σ] {d e : ℕ} (h : d ≤ e)
    (v : J → homogeneousSubmodule σ R d) :
    boundedCoefficientEquiv σ R J e
        (Submodule.inclusion (homogeneousSubmodule_le_restrictTotalDegree σ R h) ∘ v) =
      Function.ExtendByZero.linearMap R R (Prod.map (id : J → J)
          (Subtype.impEmbedding (fun s : σ →₀ ℕ => s.degree = d) (fun s => s.degree ≤ e)
            fun _ hs => hs.le.trans h))
        ((TauCeti.homogeneousMonomialBasis d).piEquivFun J v) := by
  rw [boundedCoefficientEquiv_inclusion_comp_eq_extendByZero _ (Q := fun s => s.degree = d)
    (fun _ hs => hs.le.trans h)
    (fun x hx _ hs => ((mem_homogeneousSubmodule d x).1 hx).coeff_eq_zero hs) v]
  congr 1
  ext i
  simp

end Coordinates

/-- A product of polynomials of total degrees at most `d` and `e` has total degree at most
`d + e`. -/
theorem mul_mem_restrictTotalDegree {d e : ℕ} {f g : MvPolynomial σ R}
    (hf : f ∈ restrictTotalDegree σ R d) (hg : g ∈ restrictTotalDegree σ R e) :
    f * g ∈ restrictTotalDegree σ R (d + e) := by
  rw [mem_restrictTotalDegree] at hf hg ⊢
  exact (totalDegree_mul f g).trans (add_le_add hf hg)

/-- Over a ring without zero divisors, if `p * q` has total degree at most `p.totalDegree + n` for
a nonzero `p`, then `q` has total degree at most `n`. -/
theorem mem_restrictTotalDegree_of_mul_mem [NoZeroDivisors R] {n : ℕ} {p q : MvPolynomial σ R}
    (hp : p ≠ 0) (h : p * q ∈ restrictTotalDegree σ R (p.totalDegree + n)) :
    q ∈ restrictTotalDegree σ R n := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact Submodule.zero_mem _
  rw [mem_restrictTotalDegree] at h ⊢
  rw [totalDegree_mul_of_isDomain hp hq] at h
  omega

/-- A univariate polynomial of degree less than `d + 1`, written in the variable `i`, has total
degree at most `d`. -/
theorem toMvPolynomial_mem_restrictTotalDegree {d : ℕ} {h : Polynomial R}
    (hh : h ∈ Polynomial.degreeLT R (d + 1)) (i : σ) :
    h.toMvPolynomial i ∈ restrictTotalDegree σ R d := by
  rw [← map_restrictTotalDegree_uniqueAlgEquiv (σ := Unit)] at hh
  obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.1 hh
  rw [mem_restrictTotalDegree] at hg ⊢
  rw [Polynomial.toMvPolynomial_eq_rename_comp]
  simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply]
  exact (totalDegree_rename_le _ g).trans hg

/-- The product of the variable `j` with a univariate polynomial of degree less than `d`, written
in the variable `i`, has total degree at most `d`. -/
theorem X_mul_toMvPolynomial_mem_restrictTotalDegree {d : ℕ} {h : Polynomial R}
    (hh : h ∈ Polynomial.degreeLT R d) (j i : σ) :
    X j * h.toMvPolynomial i ∈ restrictTotalDegree σ R d := by
  cases d with
  | zero =>
    have h0 : h = 0 := by simpa using Polynomial.mem_degreeLT.1 hh
    simp [h0]
  | succ e =>
    rw [add_comm]
    exact mul_mem_restrictTotalDegree
      ((mem_restrictTotalDegree _ _ _).2 (TauCeti.totalDegree_X_le j))
      (toMvPolynomial_mem_restrictTotalDegree hh i)

/-- Substituting polynomials of total degree at most one, for instance linear forms, for the
variables of `p` does not raise the total degree, also when the substituted polynomials have
coefficients in an `R`-algebra `S`. Only the variables that occur in `p` need to be bounded. -/
theorem aeval_mem_restrictTotalDegree {τ S : Type*} [CommSemiring S] [Algebra R S]
    (p : MvPolynomial σ R) {f : σ → MvPolynomial τ S} {m : ℕ}
    (hf : ∀ i ∈ p.vars, (f i).totalDegree ≤ 1) (hp : p ∈ restrictTotalDegree σ R m) :
    aeval f p ∈ restrictTotalDegree τ S m := by
  rw [mem_restrictTotalDegree] at hp ⊢
  exact (totalDegree_aeval_le p hf).trans ((mul_one _).trans_le hp)

/-- Setting the variables outside the range of an injective renaming `f : σ → τ` to zero maps the
polynomials of total degree at most `m` in the variables `τ` onto those in the variables `σ`. -/
@[simp]
theorem map_killCompl_restrictTotalDegree {τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    (m : ℕ) :
    (restrictTotalDegree τ R m).map (killCompl hf).toLinearMap = restrictTotalDegree σ R m := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun p hp ↦ ?_) fun p hp ↦ ?_
  · rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, aeval_unique (killCompl hf)]
    refine aeval_mem_restrictTotalDegree p (fun i _ ↦ ?_) hp
    by_cases hi : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hi
      simp
    · simp [killCompl_X_of_notMem_range hf hi]
  · exact ⟨rename f p, (mem_restrictTotalDegree _ _ _).2 ((totalDegree_rename_le _ _).trans
      ((mem_restrictTotalDegree _ _ _).1 hp)), killCompl_rename_app hf p⟩

/-- Setting the variable `none` to `1` and keeping the variables `some j` does not raise the total
degree. -/
theorem aeval_option_elim_one_X_mem_restrictTotalDegree {d : ℕ}
    {F : MvPolynomial (Option σ) R} (hF : F ∈ restrictTotalDegree (Option σ) R d) :
    aeval (Option.elim' 1 X) F ∈ restrictTotalDegree σ R d := by
  refine aeval_mem_restrictTotalDegree F (fun v _ ↦ ?_) hF
  cases v
  · simp
  · exact TauCeti.totalDegree_X_le _

open Polynomial in
/-- If each `q k` with `k ≤ m` is a combination of the `p j` with `j ≤ k`, then the products
`∏ᵢ q_{τ i}(Xᵢ)` with `τ.degree ≤ m` lie in the span of the products `∏ᵢ p_{τ i}(Xᵢ)` with
`τ.degree ≤ m`. -/
theorem span_prod_aeval_X_le {σ R : Type*} [Fintype σ] [CommSemiring R] {p q : ℕ → R[X]} {m : ℕ}
    (h : ∀ k ≤ m, q k ∈ Submodule.span R (p '' Set.Iic k)) :
    Submodule.span R ((fun τ : σ →₀ ℕ ↦ ∏ i, Polynomial.aeval (X (R := R) i) (q (τ i))) ''
        {τ | τ.degree ≤ m}) ≤
      Submodule.span R ((fun τ : σ →₀ ℕ ↦ ∏ i, Polynomial.aeval (X (R := R) i) (p (τ i))) ''
        {τ | τ.degree ≤ m}) := by
  classical
  rw [Submodule.span_le]
  rintro _ ⟨τ, hτ, rfl⟩
  -- Each factor lies in the span of the `p j (Xᵢ)` with `j ≤ τ i`.
  have hmem (i : σ) : Polynomial.aeval (X (R := R) i) (q (τ i)) ∈
      Submodule.span R ((Polynomial.aeval (X (R := R) i)).toLinearMap '' (p '' Set.Iic (τ i))) := by
    rw [← Submodule.map_span]
    exact Submodule.mem_map_of_mem (h _ ((Finsupp.le_degree i τ).trans hτ))
  have hprod : ∏ i, Polynomial.aeval (X (R := R) i) (q (τ i)) ∈ ∏ i,
      Submodule.span R ((Polynomial.aeval (X (R := R) i)).toLinearMap '' (p '' Set.Iic (τ i))) := by
    induction (Finset.univ : Finset σ) using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.prod_empty]
      exact Submodule.one_le.1 le_rfl
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact Submodule.mul_mem_mul (hmem i) ih
  rw [Submodule.prod_span] at hprod
  refine Submodule.span_mono ?_ hprod
  intro x hx
  obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetProd _ _ _).1 hx
  simp only [Finset.mem_univ, forall_const, Set.image_image] at hg
  choose j hj hgj using fun i ↦ @hg i
  refine ⟨Finsupp.equivFunOnFinite.symm j, ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, Finsupp.degree_eq_sum, Finsupp.coe_equivFunOnFinite_symm]
    exact (Finset.sum_le_sum fun i _ ↦ Set.mem_Iic.1 (hj i)).trans
      ((Finsupp.degree_eq_sum τ).symm.le.trans hτ)
  · simp [← hgj]

/-- **Restriction of polynomials to a subspace.** Over an infinite field, restricting the
polynomials of total degree at most `m` in the variables `σ` to a subspace `W` of `σ → K`, in
coordinates on `W`, is a linear map onto the polynomials of total degree at most `m` in `dim W`
variables whose kernel consists of the polynomials vanishing on `W`. -/
theorem _root_.Submodule.exists_surjective_linearMap_restrictTotalDegree [Finite σ] {K : Type*}
    [Field K] [Infinite K] (W : Submodule K (σ → K)) (m : ℕ) :
    ∃ R : restrictTotalDegree σ K m →ₗ[K] restrictTotalDegree (Fin (Module.finrank K W)) K m,
      Function.Surjective R ∧ ∀ p, R p = 0 ↔ ∀ w ∈ W, eval w (p : MvPolynomial σ K) = 0 := by
  classical
  have := Fintype.ofFinite σ
  -- Coordinates `g : Kᵈ ≃ W` on `W`, a linear left inverse `π` of `g`, and the restriction
  -- `R : p ↦ p ∘ g`, which is onto with right inverse `q ↦ q ∘ π`.
  obtain ⟨g, π, hgW, hπ⟩ := W.exists_range_eq_and_comp_eq_id
  let R : restrictTotalDegree σ K m →ₗ[K] restrictTotalDegree (Fin (Module.finrank K W)) K m :=
    (aeval (LinearMap.toMatrix' g).toMvPolynomial).toLinearMap.restrict fun p hp ↦
      aeval_mem_restrictTotalDegree p (fun i _ ↦ Matrix.toMvPolynomial_totalDegree_le _ i) hp
  have hR (p : restrictTotalDegree σ K m) (x : Fin (Module.finrank K W) → K) :
      eval x (R p : MvPolynomial _ K) = eval (g x) (p : MvPolynomial σ K) := by
    have hcoe : (R p : MvPolynomial _ K) =
        aeval (LinearMap.toMatrix' g).toMvPolynomial (p : MvPolynomial σ K) :=
      LinearMap.coe_restrict_apply _ p
    rw [hcoe, Matrix.eval_aeval_toMvPolynomial, LinearMap.toMatrix'_mulVec]
  refine ⟨R, ?_, fun p ↦ ⟨fun h w hw ↦ ?_, fun h ↦ Subtype.ext (funext fun x ↦ ?_)⟩⟩
  · rintro ⟨q, hq⟩
    refine ⟨⟨aeval (LinearMap.toMatrix' π).toMvPolynomial q, aeval_mem_restrictTotalDegree q
      (fun i _ ↦ Matrix.toMvPolynomial_totalDegree_le _ i) hq⟩, Subtype.ext (funext fun x ↦ ?_)⟩
    rw [hR, Matrix.eval_aeval_toMvPolynomial, LinearMap.toMatrix'_mulVec,
      ← LinearMap.comp_apply, hπ, LinearMap.id_apply]
  · obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 (hgW.ge hw)
    rw [← hR, h, ZeroMemClass.coe_zero, map_zero]
  · rw [hR, ZeroMemClass.coe_zero, map_zero]
    exact h _ (hgW.le (LinearMap.mem_range_self g x))

end MvPolynomial

namespace Polynomial.Sequence

open Submodule

variable {σ R : Type*} [Fintype σ] [CommRing R]

/-- **Change of basis to products of a polynomial sequence.** If the leading coefficients of
`S₀, …, Sₘ` are units, then the products `∏ᵢ S_{τ i}(Xᵢ)` over the exponents `τ` of degree at
most `m` span the polynomials of total degree at most `m`, exactly as the monomials `X^τ` do. -/
theorem span_prod_aeval_X_eq_restrictTotalDegree (S : Sequence R) {m : ℕ}
    (hS : ∀ k ≤ m, IsUnit (S k).leadingCoeff) :
    span R ((fun τ : σ →₀ ℕ ↦ ∏ i, aeval (MvPolynomial.X (R := R) i) (S (τ i))) ''
        {τ | τ.degree ≤ m}) = MvPolynomial.restrictTotalDegree σ R m := by
  classical
  have hmon : MvPolynomial.restrictTotalDegree σ R m =
      span R ((fun τ : σ →₀ ℕ ↦ ∏ i, aeval (MvPolynomial.X (R := R) i) ((X : R[X]) ^ (τ i))) ''
        {τ | τ.degree ≤ m}) := by
    rw [MvPolynomial.restrictTotalDegree_eq_span]
    congr! with τ
    simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
  rw [hmon]
  refine le_antisymm (MvPolynomial.span_prod_aeval_X_le fun k _ ↦ ?_)
    (MvPolynomial.span_prod_aeval_X_le fun k hk ↦ ?_)
  · have : S k ∈ degreeLE R k := mem_degreeLE.2 (S.degree_eq k).le
    rwa [degreeLE_eq_span_X_pow, Finset.coe_image, Finset.coe_range,
      Set.Iio_add_one_eq_Iic] at this
  · rw [S.span_degreeLE fun i hi ↦ hS i (hi.trans hk), mem_degreeLE]
    exact degree_X_pow_le k

end Polynomial.Sequence

namespace Module.Basis

open MvPolynomial

section Bilinear

variable {σ κ R L M : Type*} [CommSemiring R] [AddCommMonoid L] [Module R L]
  [AddCommMonoid M] [Module R M]

/-- A bilinear map out of a module and a polynomial algebra takes values in a submodule on
polynomials of total degree at most `d` if it does so on basis vectors and monomials of degree at
most `d`. -/
theorem apply_mem_of_monomial_degree_le (b : Basis κ R L)
    (Φ : L →ₗ[R] MvPolynomial σ R →ₗ[R] M) (N : Submodule R M) (d : ℕ)
    (h : ∀ (l : κ) (s : σ →₀ ℕ), s.degree ≤ d → Φ (b l) (monomial s 1) ∈ N)
    (x : L) {p : MvPolynomial σ R} (hp : p ∈ restrictTotalDegree σ R d) : Φ x p ∈ N := by
  have hle : Submodule.map₂ Φ (Submodule.span R (Set.range b))
      (Submodule.span R ((monomial · 1) '' {s : σ →₀ ℕ | s.degree ≤ d})) ≤ N := by
    rw [Submodule.map₂_span_span, Submodule.span_le]
    rintro _ ⟨_, ⟨l, rfl⟩, _, ⟨s, hs, rfl⟩, rfl⟩
    exact h l s hs
  rw [b.span_eq, ← restrictTotalDegree_eq_span] at hle
  exact Submodule.map₂_le.1 hle x Submodule.mem_top p hp

end Bilinear

variable {ι R L : Type*} [CommSemiring R] [AddCommMonoid L] [Module R L]

/-- Multiplying by the linear form attached to `x` in the basis `b` raises total degree by at
most one. -/
theorem constr_X_mul_mem_restrictTotalDegree (b : Basis ι R L) {d : ℕ} (x : L)
    {p : MvPolynomial ι R} (hp : p ∈ restrictTotalDegree ι R d) :
    b.constr R X x * p ∈ restrictTotalDegree ι R (d + 1) := by
  refine b.apply_mem_of_monomial_degree_le
    ((LinearMap.mul R _).comp (b.constr R X)) _ d (fun l σ hσ ↦ ?_) x hp
  have hm : (monomial (Finsupp.single l 1 + σ) 1 : MvPolynomial ι R) ∈
      restrictTotalDegree ι R (d + 1) :=
    monomial_mem_restrictTotalDegree (by simpa [Nat.one_add] using hσ) 1
  simpa [monomial_single_add] using hm

end Module.Basis
