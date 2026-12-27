/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.NNRat.Defs
public import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Algebra.Module.Rat
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination

/-!
# Division with remainder by a monic polynomial, against `degreeLT`

Mathlib's `Polynomial.degreeLT R n` is the submodule `R[X]_n` of polynomials of degree `< n`, and
`p %ₘ g` / `p /ₘ g` are division with remainder by a monic `g`. Mathlib relates the two only for
`g = X ^ m`, through `Polynomial.degreeLT.addLinearEquiv`; this file records the general monic
statements: that `%ₘ g` lands in `R[X]_(g.natDegree)`, that `/ₘ g` drops the degree bound by
`g.natDegree`, and how both read off `g * v + u`.

Together they say that `q ↦ (q %ₘ g, q /ₘ g)` inverts `(u, v) ↦ g * v + u`, which is the
`p = 1` case of the Sylvester map. `TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot` turns
that into a linear equivalence and uses it to identify a norm with a resultant.

For `g` monic and coprime to `h`, the same division solves the Bézout equation
`g * b + h * a = c` within the degree bounds `deg a < deg g` and `deg b < deg h`, whenever
`deg c < deg g + deg h`, and the solution is unique: writing `u * g + v * h = 1`, it is
`a = (v * c) %ₘ g` and `b = u * c + h * ((v * c) /ₘ g)`. This is the bijectivity of the Sylvester
map of `g` and `h` on these degree bounds, in the explicit form consumed by Hensel's lemma
(`TauCeti.RingTheory.PowerSeries.Hensel`).

## Main results

* `Polynomial.mem_degreeLT_natDegree_iff`: membership in `R[X]_(g.natDegree)` is `degree < degree`.
* `Polynomial.mem_degreeLT_succ_iff_natDegree_le`: membership in `R[X]_(n + 1)` is
  `natDegree ≤ n`.
* `Polynomial.mem_degreeLT_iff_natDegree_lt`: membership in `R[X]_n` for positive `n` is
  `natDegree < n`.
* `Polynomial.modByMonic_mem_degreeLT`, `Polynomial.divByMonic_mem_degreeLT`: where `%ₘ` and `/ₘ`
  land.
* `Polynomial.coeff_modByMonic_eq_sum`: below the degree bound `n`, the coefficients of `p %ₘ g`
  are those of `p` combined with those of the remainders `X ^ l %ₘ g`, `l < n`.
* `Polynomial.Monic.modByMonic_mul_add`, `Polynomial.Monic.divByMonic_mul_add`: division with
  remainder reads off `g * v + u`.
* `Polynomial.divByMonic_divByMonic`: dividing by a monic `p` and then by `q` is dividing by
  `p * q`.
* `Polynomial.Monic.divByMonic_pow_eq_zero_of_div_lt`: `f /ₘ g ^ k = 0` once
  `f.natDegree / g.natDegree < k`, for `g` monic of positive degree.
* `LinearMap.forall_mem_degreeLT_map_eq_zero_iff`: vanishing on `R[X]_n` is vanishing on the
  powers `X ^ i` for `i < n`.
* `Polynomial.map_mem_degreeLT`: a change of coefficients preserves membership in `R[X]_n`.
* `Polynomial.degreeLTEquiv_apply`, `Polynomial.coe_degreeLTEquiv_symm_apply`,
  `Polynomial.coe_monicEquivDegreeLT_apply`, `Polynomial.coe_monicEquivDegreeLT_symm_apply`: the
  evaluation rules of Mathlib's `Polynomial.degreeLTEquiv` and `Polynomial.monicEquivDegreeLT`.
* `Polynomial.coe_taylorLinearEquiv_apply`: Mathlib's `Polynomial.taylorLinearEquiv r n` is
  `Polynomial.taylor r` on `R[X]_n`.
* `Polynomial.map_degreeLTEquiv_symm`: a change of coefficients commutes with
  `(Polynomial.degreeLTEquiv R n).symm`.
* `Polynomial.mul_mem_degreeLT_of_natDegree_le`: a product of degrees `≤ k` and `< m - k` has
  degree `< m`, and `Polynomial.mul_mem_degreeLT_iff`: without zero divisors, for `d ≠ 0`,
  `d * s` has degree `< m` exactly when `s` has degree `< m - deg d`.
* `Polynomial.mul_mem_span_mul_X_pow`: the multiples `v * p` with `p` of degree `< n` are
  combinations of the `v * X ^ i` with `i < n`.
* `Polynomial.natCard_degreeLT`: there are `#R ^ n` polynomials of degree `< n`; over a finite
  semiring `R[X]_n` is a `Finite` type.
* `Polynomial.finrank_degreeLT`: `R[X]_n` has rank `n`.
* `Polynomial.not_linearIndependent_of_natDegree_le`: more than `n + 1` polynomials of degree at
  most `n` are linearly dependent.
* `Polynomial.finite_setOf_monic_natDegree_eq`, `Polynomial.ncard_setOf_monic_natDegree_eq`:
  over a finite coefficient ring there are finitely many monic polynomials of degree `d` (also as a
  `Finite` instance on the subtype), and over
  a nontrivial one there are `#R ^ d` of them, since `Polynomial.monicEquivDegreeLT` matches them
  with `R[X]_d`.
* `Polynomial.Monic.sub_mem_degreeLT`: the difference of two monic polynomials of the same degree
  `n` has degree `< n`.
* `Polynomial.Monic.mul_add_mul_eq_iff`: given a Bézout relation `u * g + v * h = 1`, the
  solution of `g * b + h * a = c` with `deg a < deg g` is `a = (v * c) %ₘ g` and
  `b = u * c + h * ((v * c) /ₘ g)`.
* `IsCoprime.exists_mem_degreeLT_mul_add_mul_eq`, `IsCoprime.eq_zero_of_mul_add_mul_eq_zero`:
  existence and uniqueness of degree-bounded solutions of `g * b + h * a = c`.
* `Polynomial.exists_mem_degreeLT_derivative_eq`: over a `ℚ≥0`-algebra, every polynomial of
  degree `< k` has an antiderivative of degree `< k + 1` with prescribed value at `0`.

Stated over an arbitrary commutative ring, with the trivial ring dispatched by `nontriviality`
rather than excluded by hypothesis; `mem_degreeLT_natDegree_iff` and
`mem_degreeLT_succ_iff_natDegree_le` need only a semiring, `finrank_degreeLT` and
`not_linearIndependent_of_natDegree_le` a semiring with the strong rank condition,
`exists_mem_degreeLT_derivative_eq` a semiring with a `ℚ≥0`-algebra structure, and
`Monic.sub_mem_degreeLT` and `divByMonic_mem_degreeLT` only a ring.

## Provenance

The division lemmas are adapted from Michael Stoll's `EllipticCurves`
(`github.com/MichaelStollBayreuth/EllipticCurves`, Apache-2.0) at commit
`66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e`, file `EllipticCurves/Mathlib/Basic.lean` lines
629-690, where these are collected as Mathlib-bound prerequisites of the resultant description of
the norm on `AdjoinRoot`. The source targets Lean `v4.32.0`; this is a forward port, and the
proofs of `Monic.modByMonic_mul_add` and `Monic.divByMonic_mul_add` are restated over Mathlib's
current `Polynomial.add_modByMonic` and `Polynomial.self_mul_modByMonic` rather than over the
source's shared `div_modByMonic_unique` helper.
-/

public section

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R] {g q : R[X]}

theorem mem_degreeLT_natDegree_iff (hg : g ≠ 0) :
    q ∈ degreeLT R g.natDegree ↔ q.degree < g.degree := by
  rw [mem_degreeLT, degree_eq_natDegree hg]

/-- Membership in `R[X]_(n + 1)` is the bound `natDegree ≤ n`. -/
theorem mem_degreeLT_succ_iff_natDegree_le {n : ℕ} {p : R[X]} :
    p ∈ degreeLT R (n + 1) ↔ p.natDegree ≤ n := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, natDegree_le_iff_degree_le]

/-- Differentiation lowers the degree bound by one, including the zero polynomial. -/
theorem derivative_mem_degreeLT {n : ℕ} {p : R[X]} (hp : p ∈ degreeLT R (n + 1)) :
    p.derivative ∈ degreeLT R n := by
  by_cases h : p = 0
  · simp [h]
  exact mem_degreeLT.2 ((degree_derivative_lt h).trans_le
    ((degree_eq_natDegree h).trans_le
      (by exact_mod_cast mem_degreeLT_succ_iff_natDegree_le.1 hp)))

/-- For a positive cutoff, membership in `degreeLT` is equivalent to a strict
bound on the natural degree. -/
theorem mem_degreeLT_iff_natDegree_lt {n : ℕ} {p : R[X]} (hn : n ≠ 0) :
    p ∈ degreeLT R n ↔ p.natDegree < n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact mem_degreeLT_succ_iff_natDegree_le.trans Nat.lt_succ_iff.symm

/-- A linear map vanishes on polynomials of degree below `n` exactly when it vanishes
on the powers `X ^ i` with `i < n`. -/
theorem _root_.LinearMap.forall_mem_degreeLT_map_eq_zero_iff
    {M : Type*} [AddCommMonoid M] [Module R M] (f : R[X] →ₗ[R] M) {n : ℕ} :
    (∀ P ∈ degreeLT R n, f P = 0) ↔ ∀ i < n, f (X ^ i) = 0 := by
  classical
  simp only [← LinearMap.mem_ker, ← IsMemLE.le_iff_mem_imp_mem]
  rw [degreeLT_eq_span_X_pow, Submodule.span_le]
  simp [Set.subset_def]

/-- A change of coefficients preserves the degree bound. -/
theorem map_mem_degreeLT {S : Type*} [Semiring S] (φ : R →+* S) {n : ℕ} {f : R[X]}
    (hf : f ∈ degreeLT R n) : f.map φ ∈ degreeLT S n :=
  mem_degreeLT.2 (degree_map_le.trans_lt (mem_degreeLT.1 hf))

/-! Mathlib builds `Polynomial.degreeLTEquiv` and `Polynomial.monicEquivDegreeLT` as anonymous
structure instances and states no `apply` or `symm_apply` lemma for either. The next four lemmas
supply these component lemmas once, so that proofs rewrite with named equations instead of
unfolding the two definitions. -/

/-- `Polynomial.degreeLTEquiv` reads off coefficients. -/
@[simp]
theorem degreeLTEquiv_apply {n : ℕ} (p : degreeLT R n) (i : Fin n) :
    degreeLTEquiv R n p i = (p : R[X]).coeff (i : ℕ) :=
  rfl

/-- The inverse of `Polynomial.degreeLTEquiv` assembles a polynomial from its coefficients. -/
@[simp]
theorem coe_degreeLTEquiv_symm_apply {n : ℕ} (c : Fin n → R) :
    ((degreeLTEquiv R n).symm c : R[X]) = ∑ i : Fin n, monomial (i : ℕ) (c i) :=
  rfl

/-- `Polynomial.monicEquivDegreeLT` removes the leading term. -/
@[simp]
theorem coe_monicEquivDegreeLT_apply [Nontrivial R] {n : ℕ}
    (p : {p : R[X] // p.Monic ∧ p.natDegree = n}) :
    ((monicEquivDegreeLT n p : degreeLT R n) : R[X]) = (p : R[X]).eraseLead :=
  rfl

/-- The inverse of `Polynomial.monicEquivDegreeLT` restores the leading term `X ^ n`. -/
@[simp]
theorem coe_monicEquivDegreeLT_symm_apply [Nontrivial R] {n : ℕ} (p : degreeLT R n) :
    (((monicEquivDegreeLT n).symm p : {p : R[X] // p.Monic ∧ p.natDegree = n}) : R[X]) =
      X ^ n + (p : R[X]) :=
  rfl

/-- A change of coefficients `φ` commutes with assembling a polynomial of degree `< n` from its
coefficients. -/
theorem map_degreeLTEquiv_symm {S : Type*} [Semiring S] (φ : R →+* S) {n : ℕ} (c : Fin n → R) :
    ((degreeLTEquiv R n).symm c : R[X]).map φ = ((degreeLTEquiv S n).symm (φ ∘ c) : S[X]) := by
  simp [Polynomial.map_sum]

/-- A polynomial of degree `≤ k` times a polynomial of degree `< m - k` has degree `< m`. For
`k > m` the second factor lies in `R[X]_0 = 0`. -/
theorem mul_mem_degreeLT_of_natDegree_le {g s : R[X]} {k m : ℕ} (hg : g.natDegree ≤ k)
    (hs : s ∈ degreeLT R (m - k)) : g * s ∈ degreeLT R m := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt hs0] at hs
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_lt hs
  rw [show m = k + s.natDegree + l + 1 by omega, mem_degreeLT_succ_iff_natDegree_le]
  exact natDegree_mul_le.trans (by omega)

/-- Without zero divisors, for `d ≠ 0`, the product `d * s` has degree `< n` exactly when `s` has
degree `< n - deg d`. -/
theorem mul_mem_degreeLT_iff [NoZeroDivisors R] {d s : R[X]} {n : ℕ} (hd : d ≠ 0) :
    d * s ∈ degreeLT R n ↔ s ∈ degreeLT R (n - d.natDegree) := by
  refine ⟨fun h ↦ ?_, mul_mem_degreeLT_of_natDegree_le le_rfl⟩
  rcases eq_or_ne s 0 with rfl | hs
  · exact Submodule.zero_mem _
  rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hd hs), natDegree_mul hd hs] at h
  rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt hs]
  omega

/-- A multiple `v * p` with `p` of degree `< n` is a linear combination of the `v * X ^ i` with
`i < n`. -/
theorem mul_mem_span_mul_X_pow {R : Type*} [CommSemiring R] (v : R[X]) {p : R[X]} {n : ℕ}
    (hp : p ∈ degreeLT R n) :
    v * p ∈ Submodule.span R (Set.range fun i : Fin n ↦ v * X ^ (i : ℕ)) := by
  classical
  rw [degreeLT_eq_span_X_pow] at hp
  have h := Submodule.mem_map_of_mem (f := LinearMap.mulLeft R v) hp
  rw [Submodule.map_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, hx, rfl⟩
  obtain ⟨i, hi, rfl⟩ := by simpa using hx
  exact ⟨⟨i, hi⟩, rfl⟩

/-- There are `#R ^ n` polynomials of degree `< n` over `R`, one for each coefficient tuple. -/
theorem natCard_degreeLT (n : ℕ) : Nat.card (degreeLT R n) = Nat.card R ^ n := by
  rw [Nat.card_congr (degreeLTEquiv R n).toEquiv, Nat.card_fun, Nat.card_fin]

/-- Over a finite semiring there are finitely many polynomials of degree `< n`. -/
instance [Finite R] {n : ℕ} : Finite (degreeLT R n) :=
  .of_equiv _ (degreeLTEquiv R n).toEquiv.symm

/-- The polynomials of degree `< n` form a free module of rank `n`. -/
@[simp]
theorem finrank_degreeLT [StrongRankCondition R] (n : ℕ) : Module.finrank R (degreeLT R n) = n := by
  rw [Module.finrank_eq_card_basis (degreeLT.basis R n), Fintype.card_fin]

/-- More than `n + 1` polynomials of degree at most `n` are linearly dependent, since they lie in
the module `R[X]_(n + 1)` of rank `n + 1`. -/
theorem not_linearIndependent_of_natDegree_le [StrongRankCondition R] {ι : Type*} [Fintype ι]
    {n : ℕ} {p : ι → R[X]} (hp : ∀ i, (p i).natDegree ≤ n) (hcard : n + 1 < Fintype.card ι) :
    ¬LinearIndependent R p := fun h ↦ by
  have : Module.Finite R (degreeLT R (n + 1)) := .of_basis (degreeLT.basis R (n + 1))
  have hli : LinearIndependent R
      fun i ↦ (⟨p i, mem_degreeLT_succ_iff_natDegree_le.2 (hp i)⟩ : degreeLT R (n + 1)) :=
    .of_comp (degreeLT R (n + 1)).subtype h
  have hle := hli.fintype_card_le_finrank
  rw [finrank_degreeLT] at hle
  omega

/-- Over a `ℚ≥0`-algebra, any polynomial of degree strictly less than `k` has an antiderivative
of degree strictly less than `k + 1` with prescribed value `c` at `0`. -/
theorem exists_mem_degreeLT_derivative_eq [Algebra ℚ≥0 R] {q : R[X]} {k : ℕ}
    (hq : q ∈ degreeLT R k) (c : R) :
    ∃ p ∈ degreeLT R (k + 1), p.derivative = q ∧ p.eval 0 = c := by
  obtain ⟨r, hr⟩ := derivative_surjective q
  refine ⟨r.divX * X + C c, ?_, ?_, ?_⟩
  · rw [mem_degreeLT_succ_iff_natDegree_le]
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    by_cases hr0 : r.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hr0, divX_C, zero_mul, natDegree_zero]
      exact Nat.zero_le k
    · have : HasUniqueDiv R := HasUniqueDiv.of_module_nnrat R
      have hdeg : ((r.natDegree - 1 : ℕ) : WithBot ℕ) < k := by
        rw [← degree_derivative hr0, hr]
        exact mem_degreeLT.mp hq
      have hrk : r.natDegree ≤ k := by
        have : r.natDegree - 1 < k := WithBot.coe_lt_coe.mp hdeg
        omega
      exact natDegree_mul_le.trans (by
        rw [natDegree_divX_eq_natDegree_tsub_one]
        have hX : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
        omega)
  · have hderiv : (r.divX * X).derivative = r.derivative := by
      simpa using congrArg derivative (divX_mul_X_add r)
    simp [hderiv, hr]
  · simp [← coeff_zero_eq_eval_zero]

variable (R)

/-- Over a finite semiring there are finitely many monic polynomials of each degree: such a
polynomial is determined by its lower coefficients. -/
theorem finite_setOf_monic_natDegree_eq [Finite R] (d : ℕ) :
    {g : R[X] | g.Monic ∧ g.natDegree = d}.Finite := by
  nontriviality R
  exact Set.finite_coe_iff.mp (.of_equiv _ (monicEquivDegreeLT d).symm)

/-- `Polynomial.finite_setOf_monic_natDegree_eq` as a `Finite` instance on the subtype. -/
instance [Finite R] (d : ℕ) : Finite {g : R[X] // g.Monic ∧ g.natDegree = d} :=
  (finite_setOf_monic_natDegree_eq R d).to_subtype

/-- Over a nontrivial semiring `R` there are `#R ^ d` monic polynomials of degree `d`, one for each
choice of the `d` lower coefficients. For infinite `R` (and `d ≥ 1`) both sides are `0`. -/
theorem ncard_setOf_monic_natDegree_eq [Nontrivial R] (d : ℕ) :
    {g : R[X] | g.Monic ∧ g.natDegree = d}.ncard = Nat.card R ^ d := by
  rw [← Nat.card_coe_set_eq, Set.coe_ofPred,
    Nat.card_congr ((monicEquivDegreeLT d).trans (degreeLTEquiv R d).toEquiv), Nat.card_fun,
    Nat.card_fin]

/-- A predicate implying monicity partitions the monic polynomials of degree `d` into those
satisfying it and those not satisfying it. -/
theorem ncard_monic_pred_add_ncard_monic_not_pred [Finite R] [Nontrivial R] (d : ℕ)
    (P : R[X] → Prop) (hP : ∀ f, P f → f.Monic) :
    {f : R[X] | f.natDegree = d ∧ P f}.ncard +
      {f : R[X] | f.Monic ∧ f.natDegree = d ∧ ¬P f}.ncard = Nat.card R ^ d := by
  have hdisj : Disjoint {f : R[X] | f.natDegree = d ∧ P f}
      {f : R[X] | f.Monic ∧ f.natDegree = d ∧ ¬P f} :=
    Set.disjoint_left.mpr fun _ hf hf' ↦ hf'.2.2 hf.2
  have hA : {f : R[X] | f.natDegree = d ∧ P f}.Finite :=
    (finite_setOf_monic_natDegree_eq R d).subset fun f hf ↦ ⟨hP f hf.2, hf.1⟩
  have hB : {f : R[X] | f.Monic ∧ f.natDegree = d ∧ ¬P f}.Finite :=
    (finite_setOf_monic_natDegree_eq R d).subset fun _ hf ↦ ⟨hf.1, hf.2.1⟩
  rw [← ncard_setOf_monic_natDegree_eq R d, ← Set.ncard_union_eq hdisj hA hB]
  congr 1
  ext f
  by_cases h : P f
  · simp [h, hP f h]
  · simp [h]

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- The difference of two monic polynomials of the same degree `n` has degree `< n`. -/
theorem Monic.sub_mem_degreeLT {P Q : R[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hPQ : P.natDegree = Q.natDegree) : P - Q ∈ degreeLT R P.natDegree := by
  nontriviality R
  rw [mem_degreeLT, ← degree_eq_natDegree hP.ne_zero]
  refine degree_sub_lt_left ?_ hP.ne_zero (by rw [hP.leadingCoeff, hQ.leadingCoeff])
  rw [degree_eq_natDegree hP.ne_zero, degree_eq_natDegree hQ.ne_zero, hPQ]

variable {g q : R[X]} {n : ℕ} in
/-- If `q` has degree `< g.natDegree + n`, then `q /ₘ g` has degree `< n`. This holds for every
`g`: when `g` is not monic, `q /ₘ g` is zero by convention. -/
theorem divByMonic_mem_degreeLT (hq : q ∈ degreeLT R (g.natDegree + n)) :
    q /ₘ g ∈ degreeLT R n := by
  nontriviality R
  by_cases hg : g.Monic
  swap
  · simp [divByMonic_eq_of_not_monic _ hg]
  rw [mem_degreeLT] at hq ⊢
  rcases eq_or_ne (q /ₘ g) 0 with h | h
  · simp [h]
  have hq0 : q ≠ 0 := fun h0 ↦ h (by simp [h0])
  rw [← natDegree_lt_iff_degree_lt h, natDegree_divByMonic q hg]
  refine Nat.sub_lt_left_of_lt_add ?_ <| (natDegree_lt_iff_degree_lt hq0).mpr hq
  by_contra! hcon
  exact h <| (divByMonic_eq_zero_iff hg).mpr <| degree_lt_degree hcon

end Ring

variable {R : Type*} [CommRing R] {g : R[X]}

/-- Mathlib's `Polynomial.taylorLinearEquiv r n` is `Polynomial.taylor r` on `R[X]_n`. Mathlib's
generated simp lemma `Polynomial.taylorLinearEquiv_apply_coe` states this only through
`LinearMap.submoduleMap` and has the same left-hand side, so this rewrite lemma is not `simp`. -/
theorem coe_taylorLinearEquiv_apply (r : R) (p : R[X]_n) :
    (taylorLinearEquiv r n p : R[X]) = taylor r p :=
  (rfl)

@[simp]
theorem Monic.modByMonic_mul_add (hg : g.Monic) (v u : R[X]) :
    (g * v + u) %ₘ g = u %ₘ g := by
  rw [add_modByMonic, self_mul_modByMonic hg, zero_add]

theorem modByMonic_mem_degreeLT (hg : g.Monic) (q : R[X]) :
    q %ₘ g ∈ degreeLT R g.natDegree := by
  nontriviality R
  exact (mem_degreeLT_natDegree_iff hg.ne_zero).mpr (degree_modByMonic_lt q hg)

/-- The coefficients of the remainder modulo `g` of a polynomial `p` of degree below `n` combine
the coefficients of `p` with those of the remainders of the monomials `X ^ l`, `l < n`. -/
theorem coeff_modByMonic_eq_sum {n : ℕ} {p : R[X]} (hp : p ∈ degreeLT R n) (j : ℕ) :
    (p %ₘ g).coeff j = ∑ l ∈ Finset.range n, p.coeff l * (X ^ l %ₘ g).coeff j := by
  have h := congrArg Subtype.val ((degreeLT.basis R n).sum_repr ⟨p, hp⟩)
  simp only [degreeLT.basis_repr, degreeLT.basis_val, Submodule.coe_sum,
    Submodule.coe_smul] at h
  conv_lhs => rw [← h]
  rw [← modByMonicHom_apply, map_sum, finsetSum_coeff, Finset.sum_range]
  simp

theorem Monic.divByMonic_mul_add (hg : g.Monic) (v u : R[X]) :
    (g * v + u) /ₘ g = v + u /ₘ g := by
  nontriviality R
  refine (div_modByMonic_unique _ _ hg ⟨?_, degree_modByMonic_lt u hg⟩).1
  conv_rhs => rw [← modByMonic_add_div u g]
  ring

/-- Dividing by a monic `p` and then by `q` is dividing by `p * q`. -/
theorem divByMonic_divByMonic {p : R[X]} (hp : p.Monic) (q f : R[X]) :
    f /ₘ p /ₘ q = f /ₘ (p * q) := by
  nontriviality R
  -- If `q` is not monic, neither is `p * q`, and both sides are `0`.
  rcases (em q.Monic).symm with hq | hq
  · rw [divByMonic_eq_of_not_monic _ hq,
      divByMonic_eq_of_not_monic _ fun hpq ↦ hq (hp.of_mul_monic_left hpq)]
  have hdeg : f %ₘ p + p * (f /ₘ p %ₘ q) ∈ degreeLT R (p * q).natDegree := by
    rw [hp.natDegree_mul hq]
    refine add_mem (degreeLT_mono (by omega) (modByMonic_mem_degreeLT hp f))
      (mul_mem_degreeLT_of_natDegree_le le_rfl ?_)
    rw [Nat.add_sub_cancel_left]
    exact modByMonic_mem_degreeLT hq _
  refine (div_modByMonic_unique _ _ (hp.mul hq) ⟨?_,
    (mem_degreeLT_natDegree_iff (hp.mul hq).ne_zero).1 hdeg⟩).1.symm
  conv_rhs => rw [← modByMonic_add_div f p, ← modByMonic_add_div (f /ₘ p) q]
  ring

/-- For `g` monic of positive degree, the quotient of `f` by `g ^ k` is `0` once
`f.natDegree / g.natDegree < k`. -/
theorem Monic.divByMonic_pow_eq_zero_of_div_lt (hg : g.Monic) (hm : 0 < g.natDegree) {f : R[X]}
    {k : ℕ} (hk : f.natDegree / g.natDegree < k) : f /ₘ g ^ k = 0 := by
  nontriviality R
  refine (divByMonic_eq_zero_iff (hg.pow k)).2 (degree_lt_degree ?_)
  rw [hg.natDegree_pow]
  exact (Nat.div_lt_iff_lt_mul hm).1 hk

/-- **Bézout and division solve `g * b + h * a = c`.** If `u * g + v * h = 1` with `g` monic
and `a` of degree `< g.natDegree`, then `g * b + h * a = c` holds exactly when `a` is the
remainder of `v * c` on division by `g` and `b = u * c + h * ((v * c) /ₘ g)`. No degree bound on
`c` is needed. -/
theorem Monic.mul_add_mul_eq_iff {g h u v a b c : R[X]} (hg : g.Monic) (huv : u * g + v * h = 1)
    (ha : a ∈ degreeLT R g.natDegree) :
    g * b + h * a = c ↔ a = (v * c) %ₘ g ∧ b = u * c + h * ((v * c) /ₘ g) := by
  nontriviality R
  refine ⟨fun hab ↦ ?_, fun ⟨hav, hbv⟩ ↦ ?_⟩
  · have hdeg := (mem_degreeLT_natDegree_iff hg.ne_zero).mp ha
    have hvc : v * c = g * (v * b - u * a) + a := by linear_combination (-v) * hab + a * huv
    rw [hvc, hg.modByMonic_mul_add, (modByMonic_eq_self_iff hg).mpr hdeg, hg.divByMonic_mul_add,
      (divByMonic_eq_zero_iff hg).mpr hdeg, add_zero]
    exact ⟨rfl, by linear_combination (-b) * huv + u * hab⟩
  · rw [hav, hbv]
    linear_combination c * huv + h * modByMonic_add_div (v * c) g

/-- For `g` monic and coprime to `h`, every `c` of degree `< g.natDegree + h.natDegree` is
`g * b + h * a` with `a` of degree `< g.natDegree` and `b` of degree `< h.natDegree`. Writing
`u * g + v * h = 1`, one may take `a = (v * c) %ₘ g`, by `Polynomial.Monic.mul_add_mul_eq_iff`. -/
theorem _root_.IsCoprime.exists_mem_degreeLT_mul_add_mul_eq {g h c : R[X]} (hgh : IsCoprime g h)
    (hg : g.Monic) (hc : c ∈ degreeLT R (g.natDegree + h.natDegree)) :
    ∃ a b, a ∈ degreeLT R g.natDegree ∧ b ∈ degreeLT R h.natDegree ∧ g * b + h * a = c := by
  obtain ⟨u, v, huv⟩ := hgh
  have ha := modByMonic_mem_degreeLT hg (v * c)
  have hab := (hg.mul_add_mul_eq_iff huv ha (b := u * c + h * ((v * c) /ₘ g))).mpr ⟨rfl, rfl⟩
  refine ⟨_, _, ha, ?_, hab⟩
  have hgb : g * (u * c + h * ((v * c) /ₘ g)) ∈ degreeLT R (g.natDegree + h.natDegree) := by
    rw [eq_sub_of_add_eq hab]
    exact sub_mem hc (mul_comm ((v * c) %ₘ g) h ▸ mem_degreeLT.mpr
      (degree_mul_lt_of_degree_lt_of_natDegree_le (mem_degreeLT.mp ha) le_rfl))
  simpa [mul_divByMonic_cancel_left _ hg] using divByMonic_mem_degreeLT hgb

/-- Uniqueness in `IsCoprime.exists_mem_degreeLT_mul_add_mul_eq`: if `g` is monic and coprime to
`h`, and `a` has degree `< g.natDegree`, then `g * b + h * a = 0` forces `a = 0` and `b = 0`. -/
theorem _root_.IsCoprime.eq_zero_of_mul_add_mul_eq_zero {g h a b : R[X]} (hgh : IsCoprime g h)
    (hg : g.Monic) (ha : a ∈ degreeLT R g.natDegree) (hab : g * b + h * a = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨u, v, huv⟩ := hgh
  simpa using (hg.mul_add_mul_eq_iff huv ha).mp hab

end Polynomial
