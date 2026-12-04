/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Idempotents
import Mathlib.Algebra.Group.Pi.Units
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Algebra.Ring.Idempotent.Basic

/-!
# Linear combinations of orthogonal idempotents

For a family of orthogonal idempotents `e`, multiplying a combination `∑ i, a i * e i` by `e j`
extracts the coefficient `a j`. If the family is moreover complete and the ring is commutative,
powers of such a combination are computed coefficientwise. This is how powers are taken of an
element with a known decomposition along idempotents, such as a locally constant function on a
disconnected spectrum.

In an algebra `A` over a commutative semiring `R`, a complete orthogonal family `e` maps the
algebra of `R`-valued functions on its index type into `A`: the map `f ↦ ∑ i, f i • e i` is a
unital algebra homomorphism
(`CompleteOrthogonalIdempotents.linearCombinationAlgHom`). For an operator with a finite spectral
decomposition `T = ∑ i, c i • e i` this is the functional calculus on its finitely many spectral
values, and it computes polynomials in `T` coefficientwise. Grouping the members of the family
along the fibres of a map, or multiplying two commuting families pairwise, again gives complete
orthogonal families; the latter puts two commuting decompositions over a common refinement.

## Main results

* `OrthogonalIdempotents.sum_mul_mul`: `(∑ i, a i * e i) * e j = a j * e j`.
* `CompleteOrthogonalIdempotents.sum_sub_mul`: `∑ i, (a i - c) * e i = ∑ i, a i * e i - c`.
* `CompleteOrthogonalIdempotents.sum_mul_pow`: `(∑ i, a i * e i) ^ n = ∑ i, a i ^ n * e i`.
* `OrthogonalIdempotents.sum_mul_sum_eq_zero_iff`: `(∑ i ∈ s, e i) * (∑ j ∈ t, f j) = 0` exactly
  when `e i * f j = 0` for all `i ∈ s` and `j ∈ t`.
* `CompleteOrthogonalIdempotents.sum_fiberwise`: the sums `∑ i with g i = k, e i` over the fibres
  of `g` form a complete orthogonal family.
* `CompleteOrthogonalIdempotents.sum_fiberwise_of_maps_to`: the same, indexed by any finite set `t`
  containing the values of `g`.
* `CompleteOrthogonalIdempotents.sum_filter_range`: the sums `∑ i with c i = k, e i`, indexed by
  the range of `c`, form a complete orthogonal family.
* `OrthogonalIdempotents.mul_of_commute`, `CompleteOrthogonalIdempotents.mul_of_commute`: the
  products `e i * f j` of two commuting (complete) orthogonal families form a (complete) orthogonal
  family.
* `TauCeti.sum_smul_add_sum_smul_eq_sum_smul_mul`: if `∑ i, e i = 1` and `∑ j, f j = 1`, two
  combinations of `e` and of `f` are simultaneously combinations of the products `e i * f j`.
* `CompleteOrthogonalIdempotents.linearCombinationAlgHom`: the algebra homomorphism
  `(ι → R) →ₐ[R] A`, `f ↦ ∑ i, f i • e i`.
* `CompleteOrthogonalIdempotents.aeval_sum_smul`: `p (∑ i, c i • e i) = ∑ i, p (c i) • e i`.
* `CompleteOrthogonalIdempotents.isUnit_sum_smul`: `∑ i, c i • e i` is a unit when `c i` is a
  unit whenever `e i ≠ 0`.
* `CompleteOrthogonalIdempotents.isUnit_sum_smul_iff`: over a field, `∑ i, c i • e i` is a unit
  exactly when `c i ≠ 0` whenever `e i ≠ 0`.
-/

public section

open Polynomial

namespace OrthogonalIdempotents

variable {R ι κ : Type*} [Semiring R] [Fintype ι] {e : ι → R}

/-- Multiplying a combination `∑ i, a i * e i` of orthogonal idempotents by `e j` extracts the
coefficient `a j`. -/
theorem sum_mul_mul (he : OrthogonalIdempotents e) (a : ι → R) (j : ι) :
    (∑ i, a i * e i) * e j = a j * e j := by
  classical
  simp [Finset.sum_mul, mul_assoc, he.mul_eq]

/-- Summing an orthogonal family of idempotents over the fibres of a map `g` gives an orthogonal
family of idempotents. -/
theorem sum_fiberwise [DecidableEq κ] (he : OrthogonalIdempotents e) (g : ι → κ) :
    OrthogonalIdempotents fun k ↦ ∑ i with g i = k, e i where
  idem _ := he.isIdempotentElem_sum
  ortho k l hkl := by
    dsimp only
    rw [Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ he.ortho ?_
    rintro rfl
    exact hkl ((Finset.mem_filter.1 hi).2.symm.trans (Finset.mem_filter.1 hj).2)

omit [Fintype ι] in
/-- Right multiplication form of `OrthogonalIdempotents.mul_sum_of_mem`. -/
theorem sum_mul_of_mem (he : OrthogonalIdempotents e) {i : ι} {s : Finset ι} (h : i ∈ s) :
    (∑ j ∈ s, e j) * e i = e i := by
  classical
  simp [Finset.sum_mul, he.mul_eq, h]

omit [Fintype ι] in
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

omit [Fintype ι] in
/-- The pairwise products `e i * f j` of two orthogonal families of idempotents which commute with
each other form an orthogonal family of idempotents indexed by pairs. -/
theorem mul_of_commute {f : κ → R} (he : OrthogonalIdempotents e) (hf : OrthogonalIdempotents f)
    (hef : ∀ i j, Commute (e i) (f j)) :
    OrthogonalIdempotents fun x : ι × κ ↦ e x.1 * f x.2 where
  idem x := (he.idem x.1).mul_of_commute (hef x.1 x.2) (hf.idem x.2)
  ortho x y hxy := by
    dsimp only
    rw [(hef y.1 x.2).symm.mul_mul_mul_comm]
    by_cases h₁ : x.1 = y.1
    · rw [hf.ortho fun h₂ ↦ hxy (Prod.ext h₁ h₂), mul_zero]
    · rw [he.ortho h₁, zero_mul]

end OrthogonalIdempotents

namespace CompleteOrthogonalIdempotents

section Semiring

variable {R ι κ : Type*} [Semiring R] [Fintype ι] [Fintype κ] {e : ι → R} {f : κ → R}

/-- Summing a complete orthogonal family of idempotents over the fibres of a map `g` into a finite
type gives a complete orthogonal family of idempotents. -/
theorem sum_fiberwise [DecidableEq κ] (he : CompleteOrthogonalIdempotents e) (g : ι → κ) :
    CompleteOrthogonalIdempotents fun k ↦ ∑ i with g i = k, e i where
  __ := he.toOrthogonalIdempotents.sum_fiberwise g
  complete := by rw [Finset.sum_fiberwise, he.complete]

omit [Fintype κ] in
/-- Summing a complete orthogonal family of idempotents over the fibres of a map `g` which takes
values in a finite set `t` gives a complete orthogonal family of idempotents indexed by `t`. -/
theorem sum_fiberwise_of_maps_to [DecidableEq κ] (he : CompleteOrthogonalIdempotents e)
    {g : ι → κ} {t : Finset κ} (h : ∀ i, g i ∈ t) :
    CompleteOrthogonalIdempotents fun k : t ↦ ∑ i with g i = k, e i where
  __ := (he.toOrthogonalIdempotents.sum_fiberwise g).embedding (.subtype _)
  complete := by
    rw [Finset.sum_coe_sort t fun k ↦ ∑ i with g i = k, e i,
      Finset.sum_fiberwise_of_maps_to fun i _ ↦ h i, he.complete]

omit [Fintype κ] in
/-- Grouping a complete orthogonal family of idempotents by the values of a map `c` gives a
complete orthogonal family of idempotents indexed by the range of `c`: the sums
`∑ i with c i = k, e i`. -/
theorem sum_filter_range [DecidableEq κ] (he : CompleteOrthogonalIdempotents e) (c : ι → κ) :
    CompleteOrthogonalIdempotents fun k : Set.range c ↦ ∑ i with c i = k, e i := by
  simpa only [TauCeti.sum_filter_rangeFactorization] using
    he.sum_fiberwise (Set.rangeFactorization c)

/-- The pairwise products `e i * f j` of two complete orthogonal families of idempotents which
commute with each other form a complete orthogonal family of idempotents indexed by pairs. -/
theorem mul_of_commute (he : CompleteOrthogonalIdempotents e)
    (hf : CompleteOrthogonalIdempotents f) (hef : ∀ i j, Commute (e i) (f j)) :
    CompleteOrthogonalIdempotents fun x : ι × κ ↦ e x.1 * f x.2 where
  __ := he.toOrthogonalIdempotents.mul_of_commute hf.toOrthogonalIdempotents hef
  complete := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hf.complete, mul_one, he.complete]

end Semiring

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

section Algebra

variable {A κ : Type*} [Semiring A] [Algebra R A] [Fintype κ] {P : ι → A} {Q : κ → A}

/-- **Simultaneous diagonalization.** If `∑ i, P i = 1` and `∑ j, Q j = 1`, two combinations of
`P` and of `Q` are combinations of the products `P i * Q j`:
`∑ i, c i • P i + ∑ j, d j • Q j = ∑ (i, j), (c i + d j) • (P i * Q j)`. For two commuting
complete orthogonal families of idempotents these products form a complete orthogonal family
(`CompleteOrthogonalIdempotents.mul_of_commute`). -/
theorem _root_.TauCeti.sum_smul_add_sum_smul_eq_sum_smul_mul (hP : ∑ i, P i = 1)
    (hQ : ∑ j, Q j = 1) (c : ι → R) (d : κ → R) :
    ∑ i, c i • P i + ∑ j, d j • Q j = ∑ x : ι × κ, (c x.1 + d x.2) • (P x.1 * Q x.2) := by
  simp_rw [add_smul, Finset.sum_add_distrib]
  congr 1
  · simp_rw [Fintype.sum_prod_type, ← Finset.smul_sum, ← Finset.mul_sum, hQ, mul_one]
  · simp_rw [Fintype.sum_prod_type_right, ← Finset.smul_sum, ← Finset.sum_mul, hP, one_mul]

/-- A complete orthogonal family of idempotents `P` of an `R`-algebra `A` gives the unital algebra
homomorphism `f ↦ ∑ i, f i • P i` from the algebra of `R`-valued functions on its index type. -/
noncomputable def linearCombinationAlgHom (hP : CompleteOrthogonalIdempotents P) :
    (ι → R) →ₐ[R] A :=
  AlgHom.ofLinearMap (Fintype.linearCombination R P)
    (by simp [Fintype.linearCombination_apply, hP.complete]) fun f g ↦ by
      classical
      simp [Fintype.linearCombination_apply, Finset.sum_mul, Finset.mul_sum, hP.mul_eq, smul_smul,
        mul_comm (g _)]

@[simp]
theorem linearCombinationAlgHom_apply (hP : CompleteOrthogonalIdempotents P) (f : ι → R) :
    hP.linearCombinationAlgHom f = ∑ i, f i • P i :=
  (rfl)

theorem toLinearMap_linearCombinationAlgHom (hP : CompleteOrthogonalIdempotents P) :
    hP.linearCombinationAlgHom.toLinearMap = Fintype.linearCombination R P :=
  (rfl)

/-- Polynomials act coefficientwise on a combination of a complete orthogonal family of
idempotents: `p (∑ i, c i • P i) = ∑ i, p (c i) • P i`. -/
theorem aeval_sum_smul (hP : CompleteOrthogonalIdempotents P) (c : ι → R) (p : R[X]) :
    aeval (∑ i, c i • P i) p = ∑ i, p.eval (c i) • P i := by
  rw [← hP.linearCombinationAlgHom_apply, aeval_algHom_apply, linearCombinationAlgHom_apply]
  simp

/-- A combination `∑ i, c i • P i` of a complete orthogonal family of idempotents is a unit when
the coefficient of every nonzero member of the family is a unit. -/
theorem isUnit_sum_smul (hP : CompleteOrthogonalIdempotents P) {c : ι → R}
    (hc : ∀ i, P i ≠ 0 → IsUnit (c i)) : IsUnit (∑ i, c i • P i) := by
  classical
  -- Replacing the coefficients of the zero members by `1` does not change the combination.
  have h : ∑ i, c i • P i = hP.linearCombinationAlgHom fun i ↦ if P i = 0 then 1 else c i := by
    refine (hP.linearCombinationAlgHom_apply _).trans (Finset.sum_congr rfl fun i _ ↦ ?_) |>.symm
    split_ifs with hi <;> simp [hi]
  rw [h]
  refine (Pi.isUnit_iff.2 fun i ↦ ?_).map _
  split_ifs with hi
  exacts [isUnit_one, hc i hi]

end Algebra

end CompleteOrthogonalIdempotents

namespace CompleteOrthogonalIdempotents

variable {𝕜 A ι : Type*} [Semifield 𝕜] [Semiring A] [Algebra 𝕜 A] [Fintype ι] {P : ι → A}

/-- Over a field, a combination `∑ i, c i • P i` of a complete orthogonal family of idempotents is
a unit exactly when the coefficient of every nonzero member of the family is nonzero. -/
theorem isUnit_sum_smul_iff (hP : CompleteOrthogonalIdempotents P) {c : ι → 𝕜} :
    IsUnit (∑ i, c i • P i) ↔ ∀ i, P i ≠ 0 → c i ≠ 0 := by
  refine ⟨fun h i hi hci ↦ hi ?_, fun h ↦ hP.isUnit_sum_smul fun i hi ↦ (h i hi).isUnit⟩
  rw [← h.mul_right_eq_zero, TauCeti.sum_smul_mul_eq_smul_of_pairwise_mul_eq_zero_of_sum_eq_one
    (fun _ _ _ _ hab ↦ hP.ortho hab) hP.complete c (Finset.mem_univ i), hci, zero_smul]

end CompleteOrthogonalIdempotents
