/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant.Weighted.UnitLaw
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.RingTheory.PolynomialLaw.DegreeDecomposition
import TauCeti.RingTheory.PolynomialLaw.Determinant.Reconstruction

/-!
# Extraction of the weight factors of a determinant

Let `D` be a determinant of `G × ℤ`, for a monoid `G`, with coefficients in the Laurent
polynomials `R[T;T⁻¹]` over an arbitrary commutative ring `R`, and let `V` be the generator of `ℤ`.
Suppose that its reverse characteristic polynomials factor by weight,

`D(1 - X Vᵏ g) = ∏_{m ∈ M} P_{m,g}(T ^ (k m) X)` for `g ∈ G` and `k ≥ 1`,

where `M` is a finite set of integers, each `P_{m,g} ∈ R[X]` has constant term `1` and degree at
most `n_m`, and the degree of `D` is `∑_{m ∈ M} n_m`. Then for each `m ∈ M` there is a unique
`n_m`-dimensional determinant of `G` over `R` whose reverse characteristic polynomial at `g` is
`P_{m,g}`. This is how the determinant attached to a Levi factor is separated from that of its
dual, without assuming that a representation underlying `D` splits.

The law is the evaluated law of `TauCeti.RingTheory.PolynomialLaw.Determinant.Weighted.UnitLaw`. It
is homogeneous of degree `n_m` because `D(1 - X V)` has degree exactly `∑ n_m` with unit leading
coefficient, which forces the coefficient of `P_{m,1}` in degree `n_m` to be a unit.

## Main declarations

* `TauCeti.Determinant.HasWeightFactors.factor`: the determinant of `G` of weight `m`.
* `TauCeti.Determinant.HasWeightFactors.charpolyRev_factor`: its reverse characteristic polynomials
  are the `P_{m,g}`.
* `TauCeti.Determinant.HasWeightFactors.existsUnique_charpolyRev_eq`: it is the only one.
* `TauCeti.Determinant.HasWeightFactors.evalMonoidAlgebra_factor_eq`: it is compatible with change
  of coefficients `R → R'`.

## References

* [P. Scholze, *On torsion in the cohomology of locally symmetric varieties*, Ann. of Math. 182
  (2015), Lemma 5.3.8 and Remark 5.3.9](https://annals.math.princeton.edu/wp-content/uploads/annals-v182-n3-p03-p.pdf)
-/

public section

noncomputable section

open TensorProduct Polynomial
open scoped LaurentPolynomial

namespace TauCeti.Determinant.HasWeightFactors

universe u

variable {R : Type u} [CommRing R] {G : Type*} [Monoid G] {M : Finset ℤ} {n : ℤ → ℕ}
  {P : ℤ → G → R[X]}
  {D : Determinant R[T;T⁻¹] (MonoidAlgebra R[T;T⁻¹] (G × Multiplicative ℤ)) (∑ m ∈ M, n m)}

/-- If each `P_{m,1}` has degree at most `n_m` and the dimension of `D` is `∑_{m ∈ M} n_m`, then the
coefficient of `P_{m,1}` in degree `n_m` is a unit. -/
theorem isUnit_coeff_one (hD : D.HasWeightFactors M P) (hP : ∀ m ∈ M, (P m 1).natDegree ≤ n m)
    {m : ℤ} (hm : m ∈ M) : IsUnit ((P m 1).coeff (n m)) := by
  let V : MonoidAlgebra R[T;T⁻¹] (G × Multiplicative ℤ) :=
    MonoidAlgebra.single (1, Multiplicative.ofAdd ((1 : ℕ) : ℤ)) 1
  -- The top coefficient of `D(1 - X V)` is `± D(V)`, and `V` is a unit.
  have hV : IsUnit V :=
    (Prod.isUnit_iff.2 ⟨isUnit_one, Group.isUnit _⟩).map (MonoidAlgebra.of R[T;T⁻¹] _)
  have htop : IsUnit ((D.charpolyRev V).coeff (∑ m ∈ M, n m)) := by
    rw [coeff_charpolyRev, charCoeff_dim]
    exact (isUnit_neg_one.pow _).mul (D.isUnit_apply hV)
  rw [hD.charpolyRev_single 1 1 Nat.one_pos, coeff_prod_sum_eq_of_natDegree_le,
    IsUnit.prod_iff] at htop
  · have h := htop m hm
    rw [comp_C_mul_X_coeff, coeff_map] at h
    -- Setting `T = 1` recovers the coefficient.
    simpa using (isUnit_of_mul_isUnit_left h).map (LaurentPolynomial.eval₂ (RingHom.id R) 1)
  · intro m hm
    refine natDegree_le_iff_coeff_eq_zero.2 fun j hj ↦ ?_
    rw [comp_C_mul_X_coeff, coeff_map, coeff_eq_zero_of_natDegree_lt ((hP m hm).trans_lt hj),
      _root_.map_zero, zero_mul]

/-- The **weight factor** of weight `m` of a determinant `D` of `G × ℤ` with weight factors `P`:
the `n_m`-dimensional determinant of `G` whose reverse characteristic polynomials are the
`P_{m,g}`. -/
def factor (hD : D.HasWeightFactors M P) (hP : ∀ m ∈ M, (P m 1).natDegree ≤ n m) {m : ℤ}
    (hm : m ∈ M) : Determinant R (MonoidAlgebra R G) (n m) where
  toLaw := hD.factorLaw hm
  isHomogeneousOfDegree :=
    (hD.isMultiplicative_factorLaw hm).isHomogeneousOfDegree_of_natDegree_le_of_isUnit_coeff
      (p := P m 1)
      (by rw [MonoidAlgebra.one_def, hD.factorLaw_toFun'_one_sub_tmul_single, aeval_X_left_apply])
      (hP m hm) (hD.isUnit_coeff_one hP hm)
  isMultiplicative := hD.isMultiplicative_factorLaw hm

/-- The law of the weight factor is the evaluated law of weight `m`. -/
@[simp]
theorem toLaw_factor (hD : D.HasWeightFactors M P) (hP : ∀ m ∈ M, (P m 1).natDegree ≤ n m)
    {m : ℤ} (hm : m ∈ M) : (hD.factor hP hm).toLaw = hD.factorLaw hm :=
  (rfl)

/-- The reverse characteristic polynomials of the weight factor of weight `m` are the given
factors `P_{m,g}`. -/
@[simp]
theorem charpolyRev_factor (hD : D.HasWeightFactors M P)
    (hP : ∀ m ∈ M, (P m 1).natDegree ≤ n m) {m : ℤ} (hm : m ∈ M) (g : G) :
    (hD.factor hP hm).charpolyRev (MonoidAlgebra.single g 1) = P m g := by
  rw [charpolyRev_def, toLaw_factor, hD.factorLaw_toFun'_one_sub_tmul_single, aeval_X_left_apply,
    Algebra.TensorProduct.rid_tmul, one_smul]

/-- The weight factor of weight `m`, evaluated at `x ∈ S[G]`, is the value at `U = 1` of the
weighted unit law at `1 + U (x - 1)`. -/
theorem evalMonoidAlgebra_factor (hD : D.HasWeightFactors M P)
    (hP : ∀ m ∈ M, (P m 1).natDegree ≤ n m) {m : ℤ} (hm : m ∈ M) {S : Type u} [CommRing S]
    [Algebra R S] (x : MonoidAlgebra S G) :
    (hD.factor hP hm).evalMonoidAlgebra (MonoidAlgebra.of R G) S x =
      (D.weightedUnitLaw M m
        (1 + (X : S[X]) • (MonoidAlgebra.mapRingHom G C x - 1))).eval 1 := by
  rw [evalMonoidAlgebra_apply, toLaw_factor, ← PolynomialLaw.toFun'_eq_toFun,
    hD.factorLaw_toFun'_sumTmul, Algebra.TensorProduct.rid_tmul, one_smul]

/-- **Weight factors are compatible with change of coefficients.** Let `R'` be an `R`-algebra and
`D'` a determinant of `G × ℤ` over `R'[T;T⁻¹]` whose weight factors are the images of those of `D`,
such as the base change of `D`. Then over every `R'`-algebra `S` the weight factors of `D` and `D'`
have the same values. -/
theorem evalMonoidAlgebra_factor_eq {R' : Type u} [CommRing R'] [Algebra R R']
    {D' : Determinant R'[T;T⁻¹] (MonoidAlgebra R'[T;T⁻¹] (G × Multiplicative ℤ)) (∑ m ∈ M, n m)}
    (hD : D.HasWeightFactors M P) (hP : ∀ m ∈ M, (P m 1).natDegree ≤ n m)
    (hD' : D'.HasWeightFactors M fun m g ↦ (P m g).map (algebraMap R R')) {m : ℤ} (hm : m ∈ M)
    {S : Type u} [CommRing S] [Algebra R S] [Algebra R' S] [IsScalarTower R R' S]
    (x : MonoidAlgebra S G) :
    (hD'.factor (fun m hm ↦ natDegree_map_le.trans (hP m hm)) hm).evalMonoidAlgebra
        (MonoidAlgebra.of R' G) S x =
      (hD.factor hP hm).evalMonoidAlgebra (MonoidAlgebra.of R G) S x := by
  rw [evalMonoidAlgebra_factor, evalMonoidAlgebra_factor,
    hD.weightedUnitLaw_eq_of_isScalarTower hD'
      (mapRingHom_evalRingHom_zero_one_add_X_smul _) hm]

/-- **Extraction of weight factors** (Scholze, Lemma 5.3.8). Let `D` be a determinant of `G × ℤ`
over `R[T;T⁻¹]` whose reverse characteristic polynomials factor as
`D(1 - X Vᵏ g) = ∏_{m ∈ M} P_{m,g}(T ^ (k m) X)`, with `P_{m,g}` of constant term `1` and degree
at most `n_m`, and whose dimension is `∑_{m ∈ M} n_m`. Then for each `m ∈ M` there is exactly one
`n_m`-dimensional determinant of `G` over `R` with reverse characteristic polynomials `P_{m,g}`. The
degree bound is needed only at `g = 1`. -/
theorem existsUnique_charpolyRev_eq (hD : D.HasWeightFactors M P)
    (hP : ∀ m ∈ M, (P m 1).natDegree ≤ n m) {m : ℤ} (hm : m ∈ M) :
    ∃! E : Determinant R (MonoidAlgebra R G) (n m),
      ∀ g, E.charpolyRev (MonoidAlgebra.single g 1) = P m g := by
  refine ⟨hD.factor hP hm, hD.charpolyRev_factor hP hm, fun E hE ↦ E.eq_of_charpoly_eq _ fun g ↦ ?_⟩
  rw [MonoidAlgebra.of_apply, ← charpolyRev_eq_iff_charpoly_eq, hE g, hD.charpolyRev_factor hP hm]

end TauCeti.Determinant.HasWeightFactors
