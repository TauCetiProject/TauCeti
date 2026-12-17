/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RingTheory.Idempotents.Module
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.Basic
import TauCeti.LinearAlgebra.Dual.Rank
import TauCeti.RingTheory.Spectrum.Prime.Rank.Fiber
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# The rank idempotents of a finite projective module

The rank of a finite projective module `P` over a commutative ring `R` is a locally constant
function on `Spec R` with finitely many values. Its fibre at `n` is clopen, so it is the basic open
set of a unique idempotent `eₙ = TauCeti.rankIdempotent R P n` of `R`. These idempotents are
orthogonal, add up to `1` over any finite set containing the ranks of `P`, and cut `P`, and every
module built from it, into pieces over which `P` has constant rank. Operations on finite projective
modules whose output depends on the rank, such as taking the top exterior power, are defined
piecewise through them.

Where `P` has rank `i` and `Q` has rank `j`, the product `P × Q` has rank `i + j`: the product of
the rank idempotents of `P` at `i` and of `Q` at `j` is orthogonal to the rank idempotent of `P × Q`
at every `k ≠ i + j`, and absorbed by it at `k = i + j`.

## Main definitions

* `TauCeti.rankIdempotent R P n`: the idempotent of `R` whose basic open set is the locus where `P`
  has rank `n`.

## Main results

* `TauCeti.rankIdempotent_mem_iff`, `TauCeti.eq_rankIdempotent_iff`: the rank idempotent at `n` is
  the idempotent lying outside exactly the primes where `P` has rank `n`.
* `TauCeti.sum_rankIdempotent`, `TauCeti.rankIdempotent_mul_rankIdempotent_of_ne`: the rank
  idempotents form a complete orthogonal family.
* `TauCeti.rankIdempotent_eq_of_rankAtStalk_eq`: equal ranks give equal rank idempotents.
* `TauCeti.rankIdempotent_mul_rankIdempotent_mul_rankIdempotent_prod`: rank is additive on
  products.

## References

* The Stacks Project, Tag 00EE (idempotents and clopen subsets of the spectrum).
-/

public section

open scoped Pointwise

open Module PrimeSpectrum

namespace TauCeti

variable {R P Q : Type*} [CommRing R] [AddCommGroup P] [Module R P] [Module.Finite R P]
  [Module.Projective R P] [AddCommGroup Q] [Module R Q] [Module.Finite R Q]
  [Module.Projective R Q]

variable (R P) in
/-- The **rank idempotent** of a finite projective module `P` at `n : ℕ`: the idempotent of `R`
whose basic open set is the clopen locus of `Spec R` where `P` has rank `n`, the fibre idempotent
of the locally constant rank function at `n`. -/
noncomputable def rankIdempotent (n : ℕ) : R :=
  have := Module.finitePresentation_of_projective R P
  fiberIdempotent (isLocallyConstant_rankAtStalk (R := R) (M := P)) n

theorem isIdempotentElem_rankIdempotent (n : ℕ) : IsIdempotentElem (rankIdempotent R P n) :=
  isIdempotentElem_fiberIdempotent _ n

/-- A prime contains the rank idempotent at `n` exactly when the rank of `P` there is not `n`. -/
@[simp]
theorem rankIdempotent_mem_iff {n : ℕ} {p : PrimeSpectrum R} :
    rankIdempotent R P n ∈ p.asIdeal ↔ rankAtStalk (R := R) P p ≠ n :=
  fiberIdempotent_mem_iff _

/-- **Characterization of the rank idempotent**: an idempotent is the rank idempotent of `P` at `n`
exactly when it lies outside the primes where `P` has rank `n` and inside all the others. -/
theorem eq_rankIdempotent_iff {e : R} (he : IsIdempotentElem e) {n : ℕ} :
    e = rankIdempotent R P n ↔
      ∀ p : PrimeSpectrum R, e ∉ p.asIdeal ↔ rankAtStalk (R := R) P p = n := by
  have := Module.finitePresentation_of_projective R P
  rw [rankIdempotent, eq_fiberIdempotent_iff _ he, Set.ext_iff]
  simp only [SetLike.mem_coe, mem_basicOpen, Set.mem_preimage, Set.mem_singleton_iff]

/-- Modules of equal rank at every prime have the same rank idempotents. -/
theorem rankIdempotent_eq_of_rankAtStalk_eq
    (h : rankAtStalk (R := R) P = rankAtStalk Q) (n : ℕ) :
    rankIdempotent R P n = rankIdempotent R Q n :=
  (eq_rankIdempotent_iff (isIdempotentElem_rankIdempotent n)).2 fun p ↦ by
    rw [rankIdempotent_mem_iff, not_not, h]

open scoped TensorProduct in
/-- Extension of scalars carries each rank idempotent to the idempotent of the same rank. -/
@[simp]
theorem algebraMap_rankIdempotent (A : Type*) [CommRing A] [Algebra R A] (n : ℕ) :
    algebraMap R A (rankIdempotent R P n) = rankIdempotent A (A ⊗[R] P) n := by
  have := Module.finitePresentation_of_projective R P
  simp only [rankIdempotent]
  convert map_fiberIdempotent_comap (algebraMap R A) (rankLocallyConstant R P) n using 1 <;>
    congr 2 <;> simp [LocallyConstant.coe_comap, funext_iff, rankAtStalk_baseChange]

/-- Duality preserves the idempotents of the rank decomposition. -/
@[simp]
theorem rankIdempotent_dual (n : ℕ) :
    rankIdempotent R (Dual R P) n = rankIdempotent R P n :=
  rankIdempotent_eq_of_rankAtStalk_eq (Module.rankAtStalk_dual R P) n

/-- Rank idempotents at distinct ranks are orthogonal. -/
theorem rankIdempotent_mul_rankIdempotent_of_ne {m n : ℕ} (h : m ≠ n) :
    rankIdempotent R P m * rankIdempotent R P n = 0 :=
  fiberIdempotent_mul_fiberIdempotent_of_ne _ h

/-- The rank idempotents over a finite set containing every rank of `P` add up to `1`. -/
theorem sum_rankIdempotent {s : Finset ℕ} (hs : Set.range (rankAtStalk (R := R) P) ⊆ s) :
    ∑ n ∈ s, rankIdempotent R P n = 1 := by
  have := Module.finitePresentation_of_projective R P
  rw [← Finset.sum_coe_sort]
  exact (completeOrthogonalIdempotents_fiberIdempotent _ hs).complete

/-- Every element of a module is the sum of its pieces `eₙ • x` over a finite set containing the
ranks of `P`. -/
theorem sum_rankIdempotent_smul {M : Type*} [AddCommMonoid M] [Module R M] {s : Finset ℕ}
    (hs : Set.range (rankAtStalk (R := R) P) ⊆ s) (x : M) :
    ∑ n ∈ s, rankIdempotent R P n • x = x := by
  rw [← Finset.sum_smul, sum_rankIdempotent hs, one_smul]

/-- The rank idempotent at `n` is `1` exactly when `P` has constant rank `n`. -/
@[simp]
theorem rankIdempotent_eq_one_iff {n : ℕ} :
    rankIdempotent R P n = 1 ↔ ∀ p : PrimeSpectrum R, rankAtStalk (R := R) P p = n :=
  fiberIdempotent_eq_one_iff _

/-- The rank idempotent at `n` vanishes exactly when `n` is not a rank of `P`. -/
@[simp]
theorem rankIdempotent_eq_zero_iff {n : ℕ} :
    rankIdempotent R P n = 0 ↔ n ∉ Set.range (rankAtStalk (R := R) P) :=
  fiberIdempotent_eq_zero_iff _

/-- The ranks of a finite projective module form a finite set. -/
theorem finite_range_rankAtStalk : (Set.range (rankAtStalk (R := R) P)).Finite :=
  have := Module.finitePresentation_of_projective R P
  (isLocallyConstant_rankAtStalk (R := R) (M := P)).range_finite

/-- The piece of a projective module cut out by a rank idempotent is projective: it is a direct
summand. -/
instance {M : Type*} [AddCommMonoid M] [Module R M] [Module.Projective R M] {n : ℕ} :
    Module.Projective R ↥(rankIdempotent R P n • (⊤ : Submodule R M)) :=
  (isIdempotentElem_rankIdempotent (R := R) (P := P) n).projective_smul_top

/-- Where `P` has rank `i` and `Q` has rank `j`, the product `P × Q` has rank `i + j`: the rank
idempotents of `P` at `i` and of `Q` at `j` are orthogonal to that of `P × Q` at any `k ≠ i + j`. -/
theorem rankIdempotent_mul_rankIdempotent_mul_rankIdempotent_prod_of_ne {i j k : ℕ}
    (h : i + j ≠ k) :
    rankIdempotent R P i * rankIdempotent R Q j * rankIdempotent R (P × Q) k = 0 := by
  have he := ((isIdempotentElem_rankIdempotent (R := R) (P := P) i).mul
    (isIdempotentElem_rankIdempotent (R := R) (P := Q) j)).mul
    (isIdempotentElem_rankIdempotent (R := R) (P := P × Q) k)
  refine (basicOpen_eq_bot_iff_of_isIdempotentElem he).1 (eq_bot_iff.2 fun p hp ↦ h ?_)
  simp only [basicOpen_mul, TopologicalSpace.Opens.mem_inf, mem_basicOpen, rankIdempotent_mem_iff,
    not_not] at hp
  rw [← hp.1.1, ← hp.1.2, ← hp.2, rankAtStalk_prod, Pi.add_apply]

/-- The locus where `P` has rank `i` and `Q` has rank `j` lies in the locus where `P × Q` has rank
`i + j`. -/
theorem rankIdempotent_mul_rankIdempotent_mul_rankIdempotent_prod (i j : ℕ) :
    rankIdempotent R P i * rankIdempotent R Q j * rankIdempotent R (P × Q) (i + j) =
      rankIdempotent R P i * rankIdempotent R Q j := by
  classical
  set s := insert (i + j) (finite_range_rankAtStalk (R := R) (P := P × Q)).toFinset
  conv_rhs => rw [← mul_one (_ * _), ← sum_rankIdempotent (R := R) (P := P × Q) (s := s)
    (by simp [s, Set.subset_insert])]
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem _ (Finset.mem_insert_self _ _)
    fun k _ hk ↦ rankIdempotent_mul_rankIdempotent_mul_rankIdempotent_prod_of_ne (Ne.symm hk)]

end TauCeti
