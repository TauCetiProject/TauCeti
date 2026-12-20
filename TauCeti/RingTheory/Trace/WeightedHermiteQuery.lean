/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Symmetric.Inertia
public import TauCeti.RingTheory.Trace.WeightedQuery
import TauCeti.FieldTheory.RealClosure.Basic

/-!
# The Tarski query of a finite algebra by Hermite's method

Let `A` be a commutative algebra over a linearly ordered commutative ring `K` with a finite
basis `b`, and let `R` be a real closed field with an order embedding `K → R`. Let `p` be the
characteristic polynomial of the weighted Hermite matrix `(Tr_{A/K} (h b_i b_j))_{i,j}`. Then the
Tarski query `weightedQuery K R h`, the sum of `sign (φ h)` over the `K`-algebra maps `φ : A → R`,
is `Var(p(X)) - Var(p(-X))`, the difference of the numbers of sign variations in the coefficients
of `p(X)` and of `p(-X)`. Both variations are computed over `K`.

Since the query involves no basis and the Hermite expression no `R`, the query does not depend on
the real closed field `R`, and for an ordered field `K` the Hermite expression does not depend on
the basis. For a quotient of a polynomial ring and for a multiplication table this gives the
signed count of real points from data over `K`.

## Main definitions

* `Module.Basis.weightedHermiteQuery b h`: the sign variations of `p(X)` minus those of `p(-X)`,
  for `p` the characteristic polynomial of the weighted Hermite matrix of `h` in the basis `b`
  (`Matrix.charpolySignVariationsDiff` of that matrix).
* `TauCeti.MultiplicationTable.tarskiQuery t v`: the same expression for the Hermite matrix
  computed from a multiplication table.

## Main results

* `TauCeti.weightedQuery_eq_weightedHermiteQuery`: the Tarski query is the Hermite expression,
  for any real closed `R` with an order embedding `K → R`.
* `TauCeti.weightedQuery_eq_of_strictMono`: the Tarski query does not depend on that `R`.
* `Module.Basis.weightedHermiteQuery_eq_weightedHermiteQuery`: over an ordered field the Hermite
  expression does not depend on the basis.
* `TauCeti.weightedHermiteQuery_mk_eq_finsum_zeroLocus`: for a finite polynomial quotient, the
  Hermite expression is the sum of the signs of `g` on the real points of the ideal.
* `TauCeti.MultiplicationTable.tarskiQuery_eq_weightedQuery`: the table expression at the
  coordinates of `h` is the Tarski query of `h`.

## Implementation notes

The query is the signature over `R` of the weighted Hermite matrix mapped to `R`
(`Module.Basis.weightedQuery_eq_sigPos_sub_sigNeg`). Over `R` the inertia of a symmetric matrix
with entries in `K` is read off from the sign variations of its characteristic polynomial by
Descartes' rule of signs (`Matrix.IsSymm.inertia_eq_signVariations_charpoly`).

## References

* S. Basu, R. Pollack, M.-F. Roy,
  [*Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2),
  2nd ed., Springer, 2006. Proposition 8.20 and Algorithm 8.18, pp. 300–301, for inertia by sign
  variations; and Algorithm 12.7, p. 455, for the Tarski query of a zero-dimensional system.
-/

public section

namespace TauCeti

section WeightedHermiteQuery

variable {K A ι : Type*} [CommRing K] [LinearOrder K] [CommRing A] [Algebra K A] [Fintype ι]
  [DecidableEq ι]

/-- The query computed from the weighted Hermite matrix of `h` in the basis `b`: for `p` its
characteristic polynomial, the number of sign variations in the coefficients of `p(X)` minus that
of `p(-X)`. -/
noncomputable def _root_.Module.Basis.weightedHermiteQuery (b : Module.Basis ι K A) (h : A) : ℤ :=
  (weightedHermiteMatrix b h).charpolySignVariationsDiff

theorem _root_.Module.Basis.weightedHermiteQuery_def (b : Module.Basis ι K A) (h : A) :
    b.weightedHermiteQuery h = (weightedHermiteMatrix b h).charpolySignVariationsDiff :=
  (rfl)

/-- The Hermite query of the weight `0` is zero. -/
@[simp]
theorem _root_.Module.Basis.weightedHermiteQuery_zero (b : Module.Basis ι K A) :
    b.weightedHermiteQuery 0 = 0 := by
  rw [b.weightedHermiteQuery_def, weightedHermiteMatrix_zero,
    Matrix.charpolySignVariationsDiff_zero]

variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [Algebra K R]

/-- **The Tarski query by Hermite's method.** Let `A` have a finite basis `b` over an ordered
ring `K`, and let `R` be a real closed field with an order embedding `K → R`. The sum of the
signs of `φ h` over the `K`-algebra maps `φ : A → R` is the number of sign variations of `p(X)`
minus that of `p(-X)`, for `p` the characteristic polynomial of the weighted Hermite matrix of
`h` in `b`. -/
theorem weightedQuery_eq_weightedHermiteQuery (hKR : StrictMono (algebraMap K R))
    (b : Module.Basis ι K A) (h : A) :
    weightedQuery K R h = b.weightedHermiteQuery h := by
  obtain ⟨hpos, hneg, -⟩ :=
    (weightedHermiteMatrix_isSymm b h).inertia_eq_signVariations_charpoly (R := R) hKR
  rw [b.weightedQuery_eq_sigPos_sub_sigNeg, hpos, hneg, b.weightedHermiteQuery_def,
    Matrix.charpolySignVariationsDiff_def]

/-- The Tarski query does not depend on the real closed field: any two real closed fields with
order embeddings of `K` give the same query on an algebra with a finite basis. -/
theorem weightedQuery_eq_of_strictMono [Module.Free K A] [Module.Finite K A]
    (hKR : StrictMono (algebraMap K R)) (R' : Type*) [Field R'] [LinearOrder R']
    [IsStrictOrderedRing R'] [IsRealClosed R'] [Algebra K R']
    (hKR' : StrictMono (algebraMap K R')) (h : A) :
    weightedQuery K R h = weightedQuery K R' h := by
  classical
  rw [weightedQuery_eq_weightedHermiteQuery R hKR (Module.Free.chooseBasis K A),
    weightedQuery_eq_weightedHermiteQuery R' hKR' (Module.Free.chooseBasis K A)]

end WeightedHermiteQuery

/-- **Basis independence.** Over an ordered field, the Hermite query of `h` is the same in any
two finite bases. -/
theorem _root_.Module.Basis.weightedHermiteQuery_eq_weightedHermiteQuery {K A ι ι' : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [CommRing A] [Algebra K A] [Fintype ι]
    [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (b : Module.Basis ι K A)
    (c : Module.Basis ι' K A) (h : A) :
    b.weightedHermiteQuery h = c.weightedHermiteQuery h := by
  obtain ⟨R, _, _, _, _, f, hf, -⟩ := RealClosure.exists_realClosure K
  let := f.toAlgebra
  rw [← weightedQuery_eq_weightedHermiteQuery R hf b,
    ← weightedQuery_eq_weightedHermiteQuery R hf c]

/-- **Point-evaluation form.** For a quotient of a polynomial ring by an ideal with a finite
basis `b`, the Hermite query of the class of `g` is the sum of the signs of `g` over the points
of the ideal in a real closed field `R` containing `K` as an ordered subfield. -/
theorem weightedHermiteQuery_mk_eq_finsum_zeroLocus {K R σ ι : Type*} [Field K] [LinearOrder K]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Algebra K R]
    [Fintype ι] [DecidableEq ι] (hKR : StrictMono (algebraMap K R))
    (I : Ideal (MvPolynomial σ K)) (b : Module.Basis ι K (MvPolynomial σ K ⧸ I))
    (g : MvPolynomial σ K) :
    b.weightedHermiteQuery (Ideal.Quotient.mk I g) =
      ∑ᶠ a : MvPolynomial.zeroLocus R I, (SignType.sign (MvPolynomial.aeval a.val g) : ℤ) := by
  rw [← weightedQuery_eq_weightedHermiteQuery R hKR, Ideal.weightedQuery_mk]

namespace MultiplicationTable

variable {K A : Type*} {n : ℕ} [CommRing K] [LinearOrder K]

/-- The Tarski query computed from a multiplication table `t` and the coordinate vector `v` of a
weight: for `p` the characteristic polynomial of the table's Hermite matrix `t.hermiteMatrix v`,
the number of sign variations in the coefficients of `p(X)` minus that of `p(-X)`. On a table
representing a basis `b`, at `v = b.repr h` it is `b.weightedHermiteQuery h`
(`TauCeti.MultiplicationTable.tarskiQuery_eq_weightedHermiteQuery`). -/
noncomputable def tarskiQuery (t : MultiplicationTable K n) (v : Fin n → K) : ℤ :=
  (t.hermiteMatrix v).charpolySignVariationsDiff

theorem tarskiQuery_def (t : MultiplicationTable K n) (v : Fin n → K) :
    t.tarskiQuery v = (t.hermiteMatrix v).charpolySignVariationsDiff :=
  (rfl)

/-- The table query of the zero coordinate vector is zero. -/
@[simp]
theorem tarskiQuery_zero (t : MultiplicationTable K n) : t.tarskiQuery 0 = 0 := by
  have hzero : t.hermiteMatrix 0 = 0 := Matrix.ext fun i j => by simp [hermiteMatrix_apply]
  rw [tarskiQuery_def, hzero, Matrix.charpolySignVariationsDiff_zero]

variable [CommRing A] [Algebra K A]

/-- On a represented table, the table query at the coordinates of `h` is the Hermite query of
`h` in the represented basis. -/
theorem tarskiQuery_eq_weightedHermiteQuery (t : MultiplicationTable K n)
    (b : Module.Basis (Fin n) K A) (ht : t.Represents b) (h : A) :
    t.tarskiQuery (fun k => b.repr h k) = b.weightedHermiteQuery h := by
  rw [tarskiQuery_def, t.hermiteMatrix_eq_weightedHermiteMatrix b ht, b.weightedHermiteQuery_def]

/-- On a represented table, the table query at the coordinates of `h` sums the signs of `h` under
the algebra maps into a real closed field containing `K` as an ordered subring. -/
theorem tarskiQuery_eq_weightedQuery {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] [Algebra K R] (hKR : StrictMono (algebraMap K R))
    (t : MultiplicationTable K n) (b : Module.Basis (Fin n) K A) (ht : t.Represents b) (h : A) :
    t.tarskiQuery (fun k => b.repr h k) = weightedQuery K R h := by
  rw [t.tarskiQuery_eq_weightedHermiteQuery b ht, weightedQuery_eq_weightedHermiteQuery R hKR b]

end MultiplicationTable

end TauCeti
