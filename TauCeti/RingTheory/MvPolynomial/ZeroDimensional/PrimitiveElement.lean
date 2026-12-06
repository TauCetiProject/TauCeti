/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Minpoly.Field
import TauCeti.Algebra.Module.Submodule.Union
import TauCeti.FieldTheory.Minpoly.AdjoinSingleton

/-!
# A linear form generating a zero-dimensional quotient

Let `I` be an ideal of `MvPolynomial σ k` over a field `k` whose quotient
`A = MvPolynomial σ k ⧸ I` is finite-dimensional, and let `K` be a field extension of `k` over
which `I` has at least `dim A` points (by `card_algHom_le_finrank` it then has exactly `dim A`).

* `Ideal.aeval_mk_surjective_of_injOn_zeroLocus`: if a polynomial `f` takes pairwise distinct
  values at the points of `I` over `K`, its class generates `A` as a `k`-algebra. Each point
  gives a root in `K` of the minimal polynomial of the class of `f`, so that polynomial has degree
  at least `dim A`, and an element whose minimal polynomial has degree `dim A` generates `A`
  (`Algebra.adjoin_singleton_eq_top_iff_minpoly_natDegree_eq`).
* `Ideal.exists_surjective_aeval_linearForm`: if `σ` is finite and `k` infinite, some linear form
  `∑ i, c i • X i` with coefficients in `k` separates the points
  (`Set.Finite.exists_injOn_sum_smul`), so its class generates `A` and
  `A ≅ k[T] ⧸ (minpoly k ℓ)`. This is the linear change of coordinates after which an ideal is in
  shape-lemma position (Sturmfels, *Solving Systems of Polynomial Equations*, p. 15, the sentence
  before Proposition 2.3).

Both hypotheses on the field `k` and on the number of points are needed in the second statement.
Over `𝔽₂` the ideal `(x² - x, y² - y)` has the four points of `𝔽₂²` and `dim A = 4`, while every
linear form `ℓ` satisfies `ℓ² = ℓ` in `A`. Over `ℚ` every linear form in `ℚ[x, y] ⧸ (x², y²)`
has `ℓ³ = 0`, while `dim A = 4`.
-/

public section

open MvPolynomial Module

namespace Ideal

variable {σ k K : Type*} [Field k] [Field K] [Algebra k K] (I : Ideal (MvPolynomial σ k))
  [Module.Finite k (MvPolynomial σ k ⧸ I)]

/-- Let `I` be an ideal of `MvPolynomial σ k` with finite-dimensional quotient `A`, having at
least `dim A` points over a field extension `K` of `k`. If a polynomial `f` takes pairwise
distinct values at these points, the class of `f` generates `A` as a `k`-algebra. -/
theorem aeval_mk_surjective_of_injOn_zeroLocus (f : MvPolynomial σ k)
    (hcard : finrank k (MvPolynomial σ k ⧸ I) ≤ Nat.card (zeroLocus K I))
    (hinj : (zeroLocus K I).InjOn fun a ↦ aeval a f) :
    Function.Surjective (Polynomial.aeval (R := k) (Ideal.Quotient.mk I f)) := by
  classical
  set x := Ideal.Quotient.mk I f
  rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval,
    Algebra.adjoin_singleton_eq_top_iff_minpoly_natDegree_eq]
  refine le_antisymm (minpoly.natDegree_le x) (hcard.trans ?_)
  rcases (zeroLocus K I).finite_or_infinite with hfin | hinf
  swap
  · have := hinf.to_subtype
    simp [Nat.card_eq_zero_of_infinite]
  have hp : (minpoly k x).map (algebraMap k K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap k K).injective).mpr
      (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x))
  -- The value of `f` at a point `a` is a root of the minimal polynomial of its class.
  have hroot (a : σ → K) (ha : a ∈ zeroLocus K I) :
      aeval a f ∈ ((minpoly k x).map (algebraMap k K)).roots := by
    let φ := Ideal.Quotient.liftₐ I (aeval a) ha
    have hφ : φ x = aeval a f := Ideal.Quotient.liftₐ_apply _ _ _ _
    rw [Polynomial.mem_roots hp, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, ← hφ,
      Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  calc Nat.card (zeroLocus K I) = (hfin.toFinset.image fun a ↦ aeval a f).card := by
        rw [Finset.card_image_of_injOn (by simpa using hinj), Nat.card_eq_card_finite_toFinset]
    _ ≤ ((minpoly k x).map (algebraMap k K)).natDegree :=
        Polynomial.card_le_degree_of_subset_roots fun y hy ↦ by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
          exact hroot a (hfin.mem_toFinset.mp ha)
    _ = (minpoly k x).natDegree := Polynomial.natDegree_map _

/-- **A linear change of coordinates.** Let `I` be an ideal of `MvPolynomial σ k`, with `σ`
finite and `k` infinite, whose quotient `A` is finite-dimensional and has at least `dim A` points
over a field extension `K` of `k`. Then some linear form `ℓ = ∑ i, c i • X i` with coefficients in
`k` generates `A` as a `k`-algebra. -/
theorem exists_surjective_aeval_linearForm [Fintype σ] [Infinite k]
    (hcard : finrank k (MvPolynomial σ k ⧸ I) ≤ Nat.card (zeroLocus K I)) :
    ∃ c : σ → k, Function.Surjective
      (Polynomial.aeval (R := k) (Ideal.Quotient.mk I (∑ i, C (c i) * X i))) := by
  rcases (zeroLocus K I).finite_or_infinite with hfin | hinf
  · obtain ⟨c, hc⟩ := hfin.exists_injOn_sum_smul (k := k)
    refine ⟨c, I.aeval_mk_surjective_of_injOn_zeroLocus _ hcard ?_⟩
    simpa [Algebra.smul_def] using hc
  · have := hinf.to_subtype
    rw [Nat.card_eq_zero_of_infinite, Nat.le_zero, Module.finrank_zero_iff] at hcard
    exact ⟨0, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩

end Ideal
