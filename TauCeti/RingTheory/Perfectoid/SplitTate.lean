/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.FiniteEtaleSplit.Root
public import TauCeti.RingTheory.Ideal.Quotient.Frobenius

/-!
# Frobenius over rings without nonsplit finite étale covers

Let `R` be a complete Hausdorff nonarchimedean ring without nonsplit finite étale covers.
Write `R°` for its power-bounded subring. For a prime `p`, suppose `a ∈ R°` is a unit in
`R` and `p = a y` in `R` for a topologically nilpotent `y`. Then `x^p - a x = f` has a
solution in `R°` for every `f ∈ R°`. For `a = ϖ^p` dividing `p` in `R°`, this gives
surjectivity of Frobenius from `R°/(ϖ)` to `R°/(ϖ^p)`.

This is the Frobenius step in the proof of Lemma 15.3 of P. Scholze,
*Étale cohomology of diamonds*, with the additional condition on `y`.
-/

public section

namespace TauCeti.Huber

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [NonarchimedeanRing R] [CompleteSpace R] [T2Space R] [IsFiniteEtaleSplit R]

variable {p : ℕ} [hp : Fact p.Prime]

/-- Frobenius from `R°/(ϖ)` to `R°/(ϖ^p)` is surjective for a complete Hausdorff
nonarchimedean ring without nonsplit finite étale covers if `ϖ` is a unit in `R`,
and `p = ϖ^p y` in `R` for a topologically
nilpotent `y`. -/
theorem frobeniusModPow_surjective_of_isFiniteEtaleSplit
    {ϖ : powerBoundedSubring R} (hϖ : IsUnit (ϖ : R))
    {y : R} (hy : IsTopologicallyNilpotent y) (hp' : (p : R) = (ϖ : R) ^ p * y) :
    Function.Surjective (frobeniusModPow p (show ϖ ^ p ∣ (p : powerBoundedSubring R) from
      ⟨⟨y, mem_powerBoundedSubring.mpr (IsPowerBounded.of_isTopologicallyNilpotent hy)⟩,
        Subtype.ext (by simpa using hp')⟩)) := by
  apply (frobeniusModPow_surjective_iff _).mpr
  intro f
  obtain ⟨x, hx⟩ := exists_pow_sub_mul_eq hp.out.one_lt (ϖ ^ p) f (by simpa using hϖ.pow p) hy
    (by simpa using hp')
  exact ⟨x, -x, by rw [← hx, mul_neg, sub_right_comm, sub_self, zero_sub]⟩

end TauCeti.Huber
