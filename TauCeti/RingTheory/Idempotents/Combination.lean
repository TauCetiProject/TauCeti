/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Idempotents

/-!
# Linear combinations of orthogonal idempotents

For a family of orthogonal idempotents `e`, multiplying a combination `∑ i, a i * e i` by `e j`
extracts the coefficient `a j`. If the family is moreover complete and the ring is commutative,
powers of such a combination are computed coefficientwise. This is how powers are taken of an
element with a known decomposition along idempotents, such as a locally constant function on a
disconnected spectrum.

Over a commutative ring `R`, a complete family `e` of orthogonal idempotents in an `R`-algebra `A`
makes `c ↦ ∑ i, c i • e i` a unital algebra homomorphism `(ι → R) →ₐ[R] A`, so polynomials in
such a combination are computed coefficientwise. Orthogonal idempotents can be grouped along the
fibres of a map, and two families commuting with each other multiply to a family indexed by
pairs.

## Main results

* `OrthogonalIdempotents.sum_mul_mul`: `(∑ i, a i * e i) * e j = a j * e j`.
* `CompleteOrthogonalIdempotents.sum_sub_mul`: `∑ i, (a i - c) * e i = ∑ i, a i * e i - c`.
* `CompleteOrthogonalIdempotents.sum_mul_pow`: `(∑ i, a i * e i) ^ n = ∑ i, a i ^ n * e i`.
* `OrthogonalIdempotents.sum_mul_sum_eq_zero_iff`: `(∑ i ∈ s, e i) * (∑ j ∈ t, f j) = 0` exactly
  when `e i * f j = 0` for all `i ∈ s` and `j ∈ t`.
* `CompleteOrthogonalIdempotents.sum_fiberwise`: the sums `∑ i with g i = k, e i` form a complete
  family of orthogonal idempotents.
* `CompleteOrthogonalIdempotents.sum_filter_range`: the sums `∑ i with c i = k, e i`, indexed by
  the range of `c`, form a complete family of orthogonal idempotents.
* `CompleteOrthogonalIdempotents.mul`: if every `e i` commutes with every `f j`, the products
  `e i * f j` form a complete family of orthogonal idempotents.
* `CompleteOrthogonalIdempotents.linearCombinationAlgHom`: the algebra homomorphism
  `c ↦ ∑ i, c i • e i`.
* `CompleteOrthogonalIdempotents.aeval_sum_smul`: `p (∑ i, c i • e i) = ∑ i, p (c i) • e i`.
* `TauCeti.sum_smul_eq_sum_range_smul_sum_filter`: grouping `∑ i, a i • p i` by the value of the
  coefficient `a i`.
* `TauCeti.sum_smul_add_sum_smul_of_sum_eq_one`: if `e` and `f` both sum to `1`, a sum of
  combinations of `e` and `f` is the combination of the products `e i * f j` with coefficients
  `c i + d j`.
-/

public section

namespace OrthogonalIdempotents

variable {R ι : Type*} [Semiring R] [Fintype ι] {e : ι → R}

/-- Multiplying a combination `∑ i, a i * e i` of orthogonal idempotents by `e j` extracts the
coefficient `a j`. -/
theorem sum_mul_mul (he : OrthogonalIdempotents e) (a : ι → R) (j : ι) :
    (∑ i, a i * e i) * e j = a j * e j := by
  classical
  simp [Finset.sum_mul, mul_assoc, he.mul_eq]

end OrthogonalIdempotents

namespace CompleteOrthogonalIdempotents

/-- Shifting every coefficient of a combination of a complete family of orthogonal idempotents by
`c` shifts the combination by `c`: `∑ i, (a i - c) * e i = ∑ i, a i * e i - c`. -/
theorem sum_sub_mul {R ι : Type*} [Ring R] [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (a : ι → R) (c : R) :
    ∑ i, (a i - c) * e i = ∑ i, a i * e i - c := by
  simp [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, he.complete]

variable {R ι : Type*} [CommSemiring R] [Fintype ι] {e : ι → R}

/-- Powers of a combination of a complete family of orthogonal idempotents are computed
coefficientwise: `(∑ i, a i * e i) ^ n = ∑ i, a i ^ n * e i`. At `n = 0` this is completeness. -/
theorem sum_mul_pow (he : CompleteOrthogonalIdempotents e) (a : ι → R) (n : ℕ) :
    (∑ i, a i * e i) ^ n = ∑ i, a i ^ n * e i := by
  induction n with
  | zero => simp [he.complete]
  | succ n ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, mul_comm (e j), he.toOrthogonalIdempotents.sum_mul_mul, ← mul_assoc, ← pow_succ]

end CompleteOrthogonalIdempotents

namespace OrthogonalIdempotents

variable {R ι κ : Type*} [Semiring R] {e : ι → R}

/-- Right multiplication form of `OrthogonalIdempotents.mul_sum_of_mem`. -/
theorem sum_mul_of_mem (he : OrthogonalIdempotents e) {i : ι} {s : Finset ι} (h : i ∈ s) :
    (∑ j ∈ s, e j) * e i = e i := by
  classical
  simp [Finset.sum_mul, he.mul_eq, h]

/-- For two families of orthogonal idempotents, a product of partial sums `∑ i ∈ s, e i` and
`∑ j ∈ t, f j` vanishes exactly when every product `e i * f j` with `i ∈ s` and `j ∈ t` does. -/
theorem sum_mul_sum_eq_zero_iff {f : κ → R} (he : OrthogonalIdempotents e)
    (hf : OrthogonalIdempotents f) {s : Finset ι} {t : Finset κ} :
    (∑ i ∈ s, e i) * (∑ j ∈ t, f j) = 0 ↔ ∀ i ∈ s, ∀ j ∈ t, e i * f j = 0 := by
  refine ⟨fun h i hi j hj ↦ ?_, fun h ↦ ?_⟩
  · calc e i * f j = e i * ((∑ i ∈ s, e i) * (∑ j ∈ t, f j)) * f j := by
          rw [mul_assoc, mul_assoc, hf.sum_mul_of_mem hj, ← mul_assoc, he.mul_sum_of_mem hi]
      _ = 0 := by simp [h]
  · rw [Finset.sum_mul_sum]
    exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ h i hi j hj

/-- Grouping a family of orthogonal idempotents along the fibres of a map `g` gives a family of
orthogonal idempotents: the sums `∑ i with g i = k, e i`. -/
theorem sum_fiberwise [Fintype ι] [DecidableEq κ] (he : OrthogonalIdempotents e) (g : ι → κ) :
    OrthogonalIdempotents fun k ↦ ∑ i with g i = k, e i where
  idem _ := he.isIdempotentElem_sum
  ortho k l hkl := (he.sum_mul_sum_eq_zero_iff he).2 fun i hi j hj ↦ he.ortho <| by
    rintro rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hkl (hi ▸ hj)

/-- The products `e i * f j` of two families of orthogonal idempotents which commute with each
other form a family of orthogonal idempotents indexed by pairs. -/
theorem mul {f : κ → R} (he : OrthogonalIdempotents e) (hf : OrthogonalIdempotents f)
    (hef : ∀ i j, Commute (e i) (f j)) :
    OrthogonalIdempotents fun p : ι × κ ↦ e p.1 * f p.2 where
  idem p := (he.idem p.1).mul_of_commute (hef p.1 p.2) (hf.idem p.2)
  ortho p q hpq := by
    dsimp only
    rw [(hef q.1 p.2).symm.mul_mul_mul_comm]
    by_cases h₁ : p.1 = q.1
    · rw [hf.ortho fun h₂ ↦ hpq (Prod.ext h₁ h₂), mul_zero]
    · rw [he.ortho h₁, zero_mul]

end OrthogonalIdempotents

namespace TauCeti

variable {ι β : Type*} [Fintype ι]

/-- Summing over the fibre of `Set.rangeFactorization a` at `k` is summing over the fibre of `a`
at `k`. -/
theorem sum_filter_rangeFactorization {M : Type*} [AddCommMonoid M] [DecidableEq β]
    (a : ι → β) [DecidableEq (Set.range a)] (p : ι → M) (k : Set.range a) :
    ∑ i with Set.rangeFactorization a i = k, p i = ∑ i with a i = k, p i := by
  simp [Set.rangeFactorization_eq_iff]

/-- Grouping the terms of `∑ i, a i • p i` by the value of the coefficient `a i`. -/
theorem sum_smul_eq_sum_range_smul_sum_filter {M : Type*} [AddCommMonoid M] [DistribSMul β M]
    [DecidableEq β] (a : ι → β) (p : ι → M) :
    ∑ i, a i • p i = ∑ k : Set.range a, (k : β) • ∑ i with a i = k, p i := by
  rw [← Finset.sum_fiberwise Finset.univ (Set.rangeFactorization a)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_filter_rangeFactorization, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]

end TauCeti

namespace CompleteOrthogonalIdempotents

section Group

variable {R ι κ : Type*} [Semiring R] [Fintype ι] [Fintype κ] {e : ι → R}

/-- Grouping a complete family of orthogonal idempotents along the fibres of a map `g` into a
finite type gives a complete family of orthogonal idempotents. -/
theorem sum_fiberwise [DecidableEq κ] (he : CompleteOrthogonalIdempotents e) (g : ι → κ) :
    CompleteOrthogonalIdempotents fun k ↦ ∑ i with g i = k, e i where
  __ := he.toOrthogonalIdempotents.sum_fiberwise g
  complete := by rw [Finset.sum_fiberwise, he.complete]

/-- Grouping a complete family of orthogonal idempotents by the values of a map `c` gives a
complete family of orthogonal idempotents indexed by the range of `c`: the sums
`∑ i with c i = k, e i`. -/
theorem sum_filter_range {β : Type*} [DecidableEq β] (he : CompleteOrthogonalIdempotents e)
    (c : ι → β) : CompleteOrthogonalIdempotents fun k : Set.range c ↦ ∑ i with c i = k, e i := by
  simpa only [TauCeti.sum_filter_rangeFactorization] using
    he.sum_fiberwise (Set.rangeFactorization c)

/-- The products `e i * f j` of two complete families of orthogonal idempotents which commute with
each other form a complete family of orthogonal idempotents indexed by pairs. -/
theorem mul {f : κ → R} (he : CompleteOrthogonalIdempotents e)
    (hf : CompleteOrthogonalIdempotents f) (hef : ∀ i j, Commute (e i) (f j)) :
    CompleteOrthogonalIdempotents fun p : ι × κ ↦ e p.1 * f p.2 where
  __ := he.toOrthogonalIdempotents.mul hf.toOrthogonalIdempotents hef
  complete := by
    rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, he.complete, hf.complete, one_mul]

end Group

section Algebra

variable (R : Type*) {A ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Fintype ι]
  {e : ι → A}

/-- For a complete family `e` of orthogonal idempotents in an `R`-algebra, the linear combination
map `c ↦ ∑ i, c i • e i` is a unital algebra homomorphism from the product algebra `ι → R`, so
products, powers and polynomials of such combinations are computed coordinatewise. -/
def linearCombinationAlgHom (he : CompleteOrthogonalIdempotents e) : (ι → R) →ₐ[R] A :=
  AlgHom.ofLinearMap (Fintype.linearCombination R e)
    (by simp [Fintype.linearCombination_apply, he.complete])
    (fun c d ↦ by
      classical
      simp only [Fintype.linearCombination_apply, Fintype.sum_mul_sum, smul_mul_smul,
        he.mul_eq, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.mul_apply])

@[simp]
theorem linearCombinationAlgHom_apply (he : CompleteOrthogonalIdempotents e) (c : ι → R) :
    he.linearCombinationAlgHom R c = ∑ i, c i • e i :=
  (rfl)

theorem toLinearMap_linearCombinationAlgHom (he : CompleteOrthogonalIdempotents e) :
    (he.linearCombinationAlgHom R).toLinearMap = Fintype.linearCombination R e :=
  (rfl)

variable {R}

/-- Polynomials in an element diagonal with respect to a complete family of orthogonal
idempotents are computed coordinatewise:
`p (∑ i, c i • e i) = ∑ i, p (c i) • e i`. -/
theorem aeval_sum_smul (he : CompleteOrthogonalIdempotents e) (c : ι → R) (p : Polynomial R) :
    Polynomial.aeval (∑ i, c i • e i) p = ∑ i, p.eval (c i) • e i := by
  rw [← linearCombinationAlgHom_apply R he, Polynomial.aeval_algHom_apply,
    Polynomial.aeval_pi_apply, linearCombinationAlgHom_apply]
  simp

end Algebra

end CompleteOrthogonalIdempotents

namespace TauCeti

variable {R A ι κ : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Fintype ι] [Fintype κ]
  {e : ι → A} {f : κ → A}

/-- If the families `e` and `f` both sum to `1`, the sum of the combinations `∑ i, c i • e i` and
`∑ j, d j • f j` is the combination of the products `e i * f j` with coefficients `c i + d j`.
For complete families of orthogonal idempotents commuting with each other, these products again
form such a family (`CompleteOrthogonalIdempotents.mul`), so this is a simultaneous
diagonalization. -/
theorem sum_smul_add_sum_smul_of_sum_eq_one (he : ∑ i, e i = 1) (hf : ∑ j, f j = 1)
    (c : ι → R) (d : κ → R) :
    ∑ i, c i • e i + ∑ j, d j • f j = ∑ p : ι × κ, (c p.1 + d p.2) • (e p.1 * f p.2) := by
  simp only [Fintype.sum_prod_type, add_smul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [← smul_mul_assoc, ← Finset.mul_sum, hf, mul_one]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [← mul_smul_comm, ← Finset.sum_mul, he, one_mul]

end TauCeti
