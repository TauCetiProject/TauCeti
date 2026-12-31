/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.FiniteEtaleSplit.Root
public import TauCeti.RingTheory.Perfectoid.Basic
import TauCeti.RingTheory.Huber.FiniteEtaleSplit.Uniformizer

/-!
# Frobenius over rings without nonsplit finite étale covers

Let `R` be a complete Hausdorff nonarchimedean ring without nonsplit finite étale covers.
Write `R°` for its power-bounded subring. Let `p > 1` be a natural number. Suppose that
`ϖ ∈ R°` is a unit in `R` and that `p = ϖ^p y` in `R` for a topologically nilpotent `y ∈ R`.
For every `f ∈ R°` there exists `x ∈ R°` such that `ϖ^p ∣ f - x^p` in `R°`.

For prime `p`, this gives surjectivity of Frobenius `R°/(ϖ) → R°/(ϖ^p)`.
For composite `p`, the divisibility statement does not require a map on these quotients.

If `R` is a uniform Tate ring and `p` is topologically nilpotent in `R`, one can choose such
a pseudouniformizer `ϖ` and a topologically nilpotent factor `y`. The elementwise criterion
then gives `Perfectoid.IsPerfectoidTateRing p R` for every such `p > 1`.

This is the Frobenius step in the proof of Lemma 15.3 of P. Scholze,
*Étale cohomology of diamonds*, with the additional condition on `y`.
-/

public section

namespace TauCeti.Huber

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [NonarchimedeanRing R] [CompleteSpace R] [T2Space R] [IsFiniteEtaleSplit R]

variable {p : ℕ}

/-- The elementwise form of surjectivity works for every exponent greater than one. -/
private theorem exists_pow_dvd_sub_pow (hp : 1 < p)
    {ϖ : powerBoundedSubring R} (hϖ : IsUnit (ϖ : R))
    {y : R} (hy : IsTopologicallyNilpotent y) (he : (p : R) = (ϖ : R) ^ p * y)
    (f : powerBoundedSubring R) : ∃ x, ϖ ^ p ∣ f - x ^ p := by
  obtain ⟨x, hx⟩ := exists_pow_sub_mul_eq hp (ϖ ^ p) f (by simpa using hϖ.pow p) hy
    (by simpa using he)
  exact ⟨x, -x, by rw [← hx, mul_neg, sub_right_comm, sub_self, zero_sub]⟩

/-- Frobenius from `R°/(ϖ)` to `R°/(ϖ^p)` is surjective for a complete Hausdorff
nonarchimedean ring without nonsplit finite étale covers if `ϖ` is a unit in `R`,
and `p = ϖ^p y` in `R` for a topologically
nilpotent `y`. -/
theorem frobeniusModPow_surjective_of_isFiniteEtaleSplit [hp : Fact p.Prime]
    {ϖ : powerBoundedSubring R} (hϖ : IsUnit (ϖ : R))
    {y : R} (hy : IsTopologicallyNilpotent y) (hp' : (p : R) = (ϖ : R) ^ p * y) :
    Function.Surjective (frobeniusModPow p (show ϖ ^ p ∣ (p : powerBoundedSubring R) from
      ⟨⟨y, mem_powerBoundedSubring.mpr (IsPowerBounded.of_isTopologicallyNilpotent hy)⟩,
        Subtype.ext (by simpa using hp')⟩)) := by
  exact (frobeniusModPow_surjective_iff _).mpr
    (exists_pow_dvd_sub_pow hp.out.one_lt hϖ hy hp')

/-- A complete Hausdorff uniform Tate ring without nonsplit finite étale covers is
perfectoid in the sense of `IsPerfectoidTateRing p` for every topologically nilpotent `p > 1`. -/
theorem _root_.IsTopologicallyNilpotent.isPerfectoidTateRing_of_isFiniteEtaleSplit
    {A : Type*} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsUniform A] [IsFiniteEtaleSplit A] (ht : IsTopologicallyNilpotent (p : A)) (hp : 1 < p) :
    Perfectoid.IsPerfectoidTateRing p A := by
  obtain ⟨ϖ, y, hϖ, he, hy⟩ := exists_isPseudoUniformizer_pow_dvd_natCast hp ht
  have : NeZero p := ⟨by omega⟩
  refine .of_surjective ϖ hϖ ⟨y, he⟩ ?_
  exact exists_pow_dvd_sub_pow hp hϖ.isUnit hy
    (by simpa using congrArg (powerBoundedSubring A).subtype he)

end TauCeti.Huber
