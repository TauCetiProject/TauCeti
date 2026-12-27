/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.FiniteEtaleSplitRoot
public import TauCeti.RingTheory.Ideal.Quotient.Frobenius
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.Topology.Algebra.Module.Finite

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

open Polynomial

public section

namespace TauCeti.Huber

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [NonarchimedeanRing R] [CompleteSpace R] [T2Space R] [IsFiniteEtaleSplit R]

/-- In a complete Hausdorff nonarchimedean ring without nonsplit finite étale covers,
let `a` be power-bounded and a unit in the ring. If an integer exponent `n > 1` equals `a y` for a
topologically nilpotent `y`, then `x^n - a x = f` has a power-bounded solution for
each power-bounded `f`. -/
theorem exists_pow_sub_mul_eq {n : ℕ} (hn : 1 < n)
    (a f : powerBoundedSubring R) (ha : IsUnit (a : R))
    {y : R} (hy : IsTopologicallyNilpotent y) (h : (n : R) = (a : R) * y) :
    ∃ x : powerBoundedSubring R, x ^ n - a * x = f := by
  cases subsingleton_or_nontrivial R with
  | inl hs => exact ⟨0, Subsingleton.elim _ _⟩
  | inr hR =>
    let P := X ^ n - C a * X - C f
    have hP : P.IsMonicOfDegree n := by
      simpa only [P, sub_sub] using (isMonicOfDegree_X_pow (powerBoundedSubring R) n).sub
        ((natDegree_linear_le (a := a) (b := f)).trans_lt hn)
    have hd : 0 < P.natDegree := by rw [hP.natDegree_eq]; exact Nat.zero_lt_of_lt hn
    let Q := P.map (powerBoundedSubring R).subtype
    let B := AdjoinRoot Q
    let : TopologicalSpace B := moduleTopology R B
    have : Module.Finite R B := (hP.monic.map _).finite_adjoinRoot
    have : NonarchimedeanRing B := nonarchimedeanRing_of_isModuleTopology R B
    let z := AdjoinRoot.root Q
    have hz : IsPowerBounded z := isPowerBounded_adjoinRoot_root hP.monic
    have ht : IsTopologicallyNilpotent (z ^ (n - 1) * algebraMap R B y) :=
      (hz.pow _).isTopologicallyNilpotent_mul (hy.map (continuous_algebraMap R B))
    obtain ⟨u, hu⟩ := ha
    obtain ⟨x, hx⟩ := exists_isRoot_powerBoundedSubring_of_mk_derivative_eq hP.monic hd (-u) ht (by
      simp only [P, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_mul, map_C,
        derivative_X_pow, derivative_C_mul_X, derivative_C, sub_zero,
        _root_.map_sub, _root_.map_mul, _root_.map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        Units.val_neg,
        hu, map_neg, h, Subring.coe_subtype, z, Q, ← AdjoinRoot.algebraMap_eq]
      rw [neg_mul, mul_sub, mul_one, neg_sub]
      rw [mul_comm (AdjoinRoot.root Q ^ (n - 1)), ← mul_assoc])
    exact ⟨x, sub_eq_zero.mp (by simpa [IsRoot.def, P] using hx)⟩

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
