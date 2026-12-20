/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.Trace.MultiplicationTable
import TauCeti.FieldTheory.RealClosure.Basic
import TauCeti.LinearAlgebra.Matrix.Symmetric.Inertia
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.RingTheory.MvPolynomial.ZeroLocus
import TauCeti.RingTheory.Trace.RealAlgebra

/-!
# The Tarski query of a finite algebra as a Hermite signature

Let `A` be an algebra over a commutative ring `K`, and let `R` be a linearly ordered
`K`-algebra. The Tarski query of `h ∈ A` over `R` is the integer
`∑_{φ : A →ₐ[K] R} sign (φ h)`. For the quotient `A = K[x₁, …, xₙ] ⧸ I` the maps `φ` are the
points of `I` with coordinates in `R`, so the query counts the points at which `h` is positive
minus those at which it is negative.

When `A` is commutative with a finite basis `b`, `K` is linearly ordered, and `R` is real closed
with an order embedding `K → R`, Hermite's method computes the query over `K`. Let `p` be the
characteristic polynomial of the weighted Hermite matrix `(Tr_{A/K} (h b_i b_j))_{i,j}`. Then the
query is `Var(p(X)) - Var(p(-X))`, the difference of the numbers of sign variations in the
coefficients of `p(X)` and of `p(-X)`. Since the query involves no basis and the Hermite
expression no `R`, the query does not depend on the real closed field `R`, and for an ordered
field `K` the Hermite expression does not depend on the basis. For a quotient of a polynomial ring
and for a multiplication table this gives the signed count of real points from data over `K`.

## Main definitions

* `TauCeti.Algebra.tarskiQuery K R h`: the sum of `sign (φ h)` over the `K`-algebra maps
  `φ : A → R`.
* `TauCeti.weightedHermiteQuery b h`: the sign variations of `p(X)` minus those of `p(-X)`, for
  `p` the characteristic polynomial of the weighted Hermite matrix of `h` in the basis `b`.
* `TauCeti.MultiplicationTable.tarskiQuery t v`: the same expression for the Hermite matrix
  computed from a multiplication table.

## Main results

* `TauCeti.Algebra.tarskiQuery_eq_weightedHermiteQuery`: the Tarski query is the Hermite
  expression, for any real closed `R` with an order embedding `K → R`.
* `TauCeti.Algebra.tarskiQuery_eq_of_strictMono`: the Tarski query does not depend on that `R`.
* `TauCeti.weightedHermiteQuery_eq_weightedHermiteQuery`: over an ordered field the Hermite
  expression does not depend on the basis.
* `TauCeti.weightedHermiteQuery_mk_eq_finsum_zeroLocus`: for a finite polynomial quotient, the
  Hermite expression is the sum of the signs of `g` on the real points of the ideal.
* `TauCeti.Algebra.tarskiQuery_mul_self`: the query of `h * h` counts the maps at which `h` does
  not vanish.

## Implementation notes

The main identity extends scalars to `R`. There the weighted Hermite matrix becomes the Gram
matrix of the trace form of `R ⊗[K] A` twisted by `1 ⊗ h` (`weightedHermiteMatrix_baseChange`),
whose signature is the signed count of the `R`-algebra maps `R ⊗[K] A → R`
(`sigPos_sub_sigNeg_traceForm_compl₂_lmul`). These maps are the `K`-algebra maps `A → R`
(`AlgHom.liftEquiv`), and over `R` the inertia of a symmetric matrix is read off from the sign
variations of its characteristic polynomial by Descartes' rule of signs
(`Matrix.IsSymm.inertia_eq_signVariations_charpoly`).

## References

* S. Basu, R. Pollack, M.-F. Roy,
  [*Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2),
  2nd ed., Springer, 2006. Theorem 4.100, pp. 151–152, for the signature of the weighted trace
  form; Proposition 8.20 and Algorithm 8.18, pp. 300–301, for inertia by sign variations; and
  Algorithm 12.7, p. 455, for the Tarski query of a zero-dimensional system.
-/

public section

open Polynomial
open scoped TensorProduct

namespace TauCeti

namespace Algebra

section Defs

variable (K R : Type*) {A : Type*} [CommSemiring K] [Semiring A] [Algebra K A] [Semiring R]
  [LinearOrder R] [Algebra K R]

/-- The **Tarski query** of `h ∈ A` over `R`: the sum of the signs of `φ h` over the `K`-algebra
maps `φ : A → R`. As a `finsum` it is `0` when infinitely many of these signs are nonzero, which
cannot happen when `A` has a finite basis and `R` is a domain (`Finite.algHom`). -/
noncomputable def tarskiQuery (h : A) : ℤ :=
  ∑ᶠ φ : A →ₐ[K] R, (SignType.sign (φ h) : ℤ)

theorem tarskiQuery_def (h : A) :
    tarskiQuery K R h = ∑ᶠ φ : A →ₐ[K] R, (SignType.sign (φ h) : ℤ) :=
  (rfl)

/-- With finitely many algebra maps the Tarski query is a finite sum of signs. -/
theorem tarskiQuery_eq_sum [Fintype (A →ₐ[K] R)] (h : A) :
    tarskiQuery K R h = ∑ φ : A →ₐ[K] R, (SignType.sign (φ h) : ℤ) :=
  finsum_eq_sum_of_fintype _

/-- The Tarski query of `0` vanishes. -/
@[simp]
theorem tarskiQuery_zero : tarskiQuery K R (0 : A) = 0 := by
  simp [tarskiQuery_def]

/-- With finitely many algebra maps, the Tarski query of `h` is the number of maps `φ` with
`φ h > 0` minus the number with `φ h < 0`. -/
theorem tarskiQuery_eq_natCard_sub_natCard [Finite (A →ₐ[K] R)] (h : A) :
    tarskiQuery K R h =
      (Nat.card {φ : A →ₐ[K] R // 0 < φ h} : ℤ) - Nat.card {φ : A →ₐ[K] R // φ h < 0} := by
  classical
  have := Fintype.ofFinite (A →ₐ[K] R)
  rw [tarskiQuery_eq_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rcases lt_trichotomy (φ h) 0 with hφ | hφ | hφ
  · simp [hφ, hφ.not_gt]
  · simp [hφ]
  · simp [hφ, hφ.not_gt]

/-- With finitely many algebra maps into a nontrivial ordered semiring, the Tarski query of `1`
is the number of algebra maps. -/
@[simp]
theorem tarskiQuery_one [Finite (A →ₐ[K] R)] [ZeroLEOneClass R] [NeZero (1 : R)] :
    tarskiQuery K R (1 : A) = Nat.card (A →ₐ[K] R) := by
  have := Fintype.ofFinite (A →ₐ[K] R)
  simp [tarskiQuery_eq_sum, Nat.card_eq_fintype_card]

end Defs

section Ring

variable (K R : Type*) {A : Type*} [CommSemiring K] [Ring A] [Algebra K A] [Ring R]
  [LinearOrder R] [Algebra K R]

/-- Negating the weight negates the Tarski query. -/
@[simp]
theorem tarskiQuery_neg [IsOrderedAddMonoid R] (h : A) :
    tarskiQuery K R (-h) = -tarskiQuery K R h := by
  simp [tarskiQuery_def, Left.sign_neg, finsum_neg_distrib]

/-- With finitely many algebra maps, the Tarski query of `h * h` is the number of algebra maps
`φ` with `φ h ≠ 0`. -/
theorem tarskiQuery_mul_self [IsStrictOrderedRing R] [Finite (A →ₐ[K] R)] (h : A) :
    tarskiQuery K R (h * h) = Nat.card {φ : A →ₐ[K] R // φ h ≠ 0} := by
  rw [tarskiQuery_eq_natCard_sub_natCard]
  have hneg : Nat.card {φ : A →ₐ[K] R // φ (h * h) < 0} = 0 := by
    simp [map_mul, not_lt.mpr (mul_self_nonneg _)]
  rw [hneg, Nat.cast_zero, sub_zero, Nat.cast_inj]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun φ => by
    rw [map_mul, mul_self_pos])

end Ring

/-- The Tarski query on a quotient of a polynomial ring is the sum of the signs of a
representative over the points of the ideal. -/
theorem tarskiQuery_mk_eq_finsum_zeroLocus {σ K R : Type*} [Field K] [Field R] [LinearOrder R]
    [Algebra K R] (I : Ideal (MvPolynomial σ K)) (g : MvPolynomial σ K) :
    tarskiQuery K R (Ideal.Quotient.mk I g) =
      ∑ᶠ a : MvPolynomial.zeroLocus R I, (SignType.sign (MvPolynomial.aeval a.val g) : ℤ) := by
  rw [tarskiQuery_def, ← finsum_comp_equiv (Ideal.zeroLocusEquivAlgHom I)]
  simp

/-- The Tarski query of the class of a polynomial does not change when an element of the ideal is
added to the representative. -/
theorem tarskiQuery_mk_add_of_mem {σ K R : Type*} [CommRing K] [Semiring R] [LinearOrder R]
    [Algebra K R] {I : Ideal (MvPolynomial σ K)} (g : MvPolynomial σ K) {f : MvPolynomial σ K}
    (hf : f ∈ I) :
    tarskiQuery K R (Ideal.Quotient.mk I (g + f)) = tarskiQuery K R (Ideal.Quotient.mk I g) := by
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hf, add_zero]

end Algebra

section WeightedHermiteQuery

variable {K A ι : Type*} [CommRing K] [LinearOrder K] [CommRing A] [Algebra K A] [Fintype ι]
  [DecidableEq ι]

/-- The query computed from the weighted Hermite matrix of `h` in the basis `b`: for `p` its
characteristic polynomial, the number of sign variations in the coefficients of `p(X)` minus that
of `p(-X)`. -/
noncomputable def weightedHermiteQuery (b : Module.Basis ι K A) (h : A) : ℤ :=
  ((weightedHermiteMatrix b h).charpoly.signVariations : ℤ) -
    ((weightedHermiteMatrix b h).charpoly.comp (-X)).signVariations

theorem weightedHermiteQuery_def (b : Module.Basis ι K A) (h : A) :
    weightedHermiteQuery b h = ((weightedHermiteMatrix b h).charpoly.signVariations : ℤ) -
      ((weightedHermiteMatrix b h).charpoly.comp (-X)).signVariations :=
  (rfl)

variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [Algebra K R]

/-- **The Tarski query as a Hermite signature.** Let `A` have a finite basis `b` over an ordered
ring `K`, and let `R` be a real closed field with an order embedding `K → R`. The sum of the
signs of `φ h` over the `K`-algebra maps `φ : A → R` is the number of sign variations of `p(X)`
minus that of `p(-X)`, for `p` the characteristic polynomial of the weighted Hermite matrix of
`h` in `b`. -/
theorem Algebra.tarskiQuery_eq_weightedHermiteQuery (hKR : StrictMono (algebraMap K R))
    (b : Module.Basis ι K A) (h : A) :
    Algebra.tarskiQuery K R h = weightedHermiteQuery b h := by
  have : Module.Finite R (R ⊗[K] A) := Module.Finite.of_basis (Algebra.TensorProduct.basis R b)
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  -- Over `R` the inertia of the Hermite matrix is read off from its characteristic polynomial.
  obtain ⟨hpos, hneg, -⟩ :=
    (weightedHermiteMatrix_isSymm b h).inertia_eq_signVariations_charpoly (R := R) hKR
  rw [← weightedHermiteMatrix_baseChange, weightedHermiteMatrix_eq_toMatrix,
    LinearMap.BilinForm.sigPos_toMatrix] at hpos
  rw [← weightedHermiteMatrix_baseChange, weightedHermiteMatrix_eq_toMatrix,
    LinearMap.BilinForm.sigNeg_toMatrix] at hneg
  -- The signature of the twisted trace form of `R ⊗[K] A` counts the `R`-algebra maps to `R`,
  -- which correspond to the `K`-algebra maps `A → R`.
  have hsig := sigPos_sub_sigNeg_traceForm_compl₂_lmul R ((1 : R) ⊗ₜ[K] h)
  rw [hpos, hneg] at hsig
  have hcard (P : R → Prop) : Nat.card {φ : R ⊗[K] A →ₐ[R] R // P (φ (1 ⊗ₜ[K] h))} =
      Nat.card {φ : A →ₐ[K] R // P (φ h)} :=
    Nat.card_congr ((AlgHom.liftEquiv K R A R).symm.subtypeEquiv fun φ => by
      rw [AlgHom.liftEquiv_symm_apply])
  rw [weightedHermiteQuery_def, hsig, Algebra.tarskiQuery_eq_natCard_sub_natCard,
    hcard (0 < ·), hcard (· < 0)]

/-- The Tarski query does not depend on the real closed field: any two real closed fields with
order embeddings of `K` give the same query on an algebra with a finite basis. -/
theorem Algebra.tarskiQuery_eq_of_strictMono [Module.Free K A] [Module.Finite K A]
    (hKR : StrictMono (algebraMap K R)) (R' : Type*) [Field R'] [LinearOrder R']
    [IsStrictOrderedRing R'] [IsRealClosed R'] [Algebra K R']
    (hKR' : StrictMono (algebraMap K R')) (h : A) :
    Algebra.tarskiQuery K R h = Algebra.tarskiQuery K R' h := by
  classical
  rw [Algebra.tarskiQuery_eq_weightedHermiteQuery R hKR (Module.Free.chooseBasis K A),
    Algebra.tarskiQuery_eq_weightedHermiteQuery R' hKR' (Module.Free.chooseBasis K A)]

end WeightedHermiteQuery

/-- **Basis independence.** Over an ordered field, the Hermite query of `h` is the same in any
two finite bases. -/
theorem weightedHermiteQuery_eq_weightedHermiteQuery {K A ι ι' : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [CommRing A] [Algebra K A] [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (b : Module.Basis ι K A) (c : Module.Basis ι' K A) (h : A) :
    weightedHermiteQuery b h = weightedHermiteQuery c h := by
  obtain ⟨R, _, _, _, _, f, hf, -⟩ := RealClosure.exists_realClosure K
  let := f.toAlgebra
  rw [← Algebra.tarskiQuery_eq_weightedHermiteQuery R hf b,
    ← Algebra.tarskiQuery_eq_weightedHermiteQuery R hf c]

/-- **Point-evaluation form.** For a quotient of a polynomial ring by an ideal with a finite
basis `b`, the Hermite query of the class of `g` is the sum of the signs of `g` over the points
of the ideal in a real closed field `R` containing `K` as an ordered subfield. -/
theorem weightedHermiteQuery_mk_eq_finsum_zeroLocus {K R σ ι : Type*} [Field K] [LinearOrder K]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Algebra K R]
    [Fintype ι] [DecidableEq ι] (hKR : StrictMono (algebraMap K R))
    (I : Ideal (MvPolynomial σ K)) (b : Module.Basis ι K (MvPolynomial σ K ⧸ I))
    (g : MvPolynomial σ K) :
    weightedHermiteQuery b (Ideal.Quotient.mk I g) =
      ∑ᶠ a : MvPolynomial.zeroLocus R I, (SignType.sign (MvPolynomial.aeval a.val g) : ℤ) := by
  rw [← Algebra.tarskiQuery_eq_weightedHermiteQuery R hKR,
    Algebra.tarskiQuery_mk_eq_finsum_zeroLocus]

namespace MultiplicationTable

variable {K A : Type*} {n : ℕ} [CommRing K] [LinearOrder K]

/-- The query given by the sign variations of the characteristic polynomial of the table's
Hermite matrix and of its reflection. -/
noncomputable def tarskiQuery (t : MultiplicationTable K n) (v : Fin n → K) : ℤ :=
  ((t.hermiteMatrix v).charpoly.signVariations : ℤ) -
    ((t.hermiteMatrix v).charpoly.comp (-X)).signVariations

theorem tarskiQuery_def (t : MultiplicationTable K n) (v : Fin n → K) :
    t.tarskiQuery v = ((t.hermiteMatrix v).charpoly.signVariations : ℤ) -
      ((t.hermiteMatrix v).charpoly.comp (-X)).signVariations :=
  (rfl)

variable [CommRing A] [Algebra K A]

/-- On a represented table, the table query at the coordinates of `h` is the Hermite query of
`h` in the represented basis. -/
theorem tarskiQuery_eq_weightedHermiteQuery (t : MultiplicationTable K n)
    (b : Module.Basis (Fin n) K A) (ht : t.Represents b) (h : A) :
    t.tarskiQuery (fun k => b.repr h k) = weightedHermiteQuery b h := by
  rw [tarskiQuery_def, t.hermiteMatrix_eq_weightedHermiteMatrix b ht, weightedHermiteQuery_def]

/-- On a represented table, the table query at the coordinates of `h` sums the signs of `h` under
the algebra maps into a real closed field containing `K` as an ordered subring. -/
theorem tarskiQuery_eq_algebra_tarskiQuery {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] [Algebra K R] (hKR : StrictMono (algebraMap K R))
    (t : MultiplicationTable K n) (b : Module.Basis (Fin n) K A) (ht : t.Represents b) (h : A) :
    t.tarskiQuery (fun k => b.repr h k) = Algebra.tarskiQuery K R h := by
  rw [t.tarskiQuery_eq_weightedHermiteQuery b ht,
    Algebra.tarskiQuery_eq_weightedHermiteQuery R hKR b]

end MultiplicationTable

end TauCeti
