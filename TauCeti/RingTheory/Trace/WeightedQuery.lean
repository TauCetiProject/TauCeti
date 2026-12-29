/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Defs
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.RingTheory.MvPolynomial.ZeroLocus
public import TauCeti.RingTheory.Trace.MultiplicationTable
import Mathlib.Basic.Sign.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.RingTheory.Trace.RealAlgebra

/-!
# Tarski queries over finite algebras as Hermite signatures

Let `A` be an algebra over a commutative ring `K`, and let `R` be a linearly ordered
`K`-algebra. For `h ∈ A`, the Tarski query `weightedQuery K R h` is the sum of the signs
`SignType.sign (φ h)` over the `K`-algebra maps `φ : A → R`. For a quotient
`A = K[x₁, …, xₙ] ⧸ I` these maps are the points of `I` with coordinates in `R`
(`Ideal.zeroLocusEquivAlgHom`), so the query is the sum of the signs of a polynomial representative
of `h` at those points (`Ideal.weightedQuery_mk`). When there are finitely many points, this is the
number of points at which the representative is positive minus the number at which it is negative;
when its signs are nonzero at infinitely many points, the sum is `0` by the convention of `finsum`.
The query of a class does not change when an element of the ideal is added to the representative
(`Ideal.weightedQuery_mk_add_of_mem`).

When `R` is a real closed field and `A` has a finite basis `b` over `K`, the query is the
signature of the quadratic form, over `R`, of the weighted Hermite matrix of `h` in `b` with its
entries mapped to `R` (`Module.Basis.weightedQuery_eq_sigPos_sub_sigNeg`). No compatibility between
the order of `R` and the ring `K` is needed. The proof extends scalars: the `K`-algebra maps
`A → R` are the `R`-algebra maps `R ⊗[K] A → R` (`AlgHom.liftEquiv`), so the query of `h` is the
query of `1 ⊗ h` over `R` (`TauCeti.weightedQuery_one_tmul`). Over a real closed field the query
is the signature of the trace form twisted by `h`
(`TauCeti.sigPos_sub_sigNeg_traceForm_compl₂_lmul`), whose matrix in the extended basis is the
mapped weighted Hermite matrix (`TauCeti.weightedHermiteMatrix_baseChange`).

The query of `h ^ 2` counts the maps `φ` with `φ h ≠ 0`, and that of `1` counts all maps. These
counts are `Nat.card`s, so both sides are `0` when there are infinitely many such maps.

## Main definitions

* `TauCeti.weightedQuery K R h`: the sum of the signs of `φ h` over the `K`-algebra maps
  `φ : A → R`.

## Main statements

* `TauCeti.weightedQuery_eq_card_sub_card`: for finitely many maps, the query is the number of
  maps with `φ h > 0` minus the number with `φ h < 0`.
* `TauCeti.weightedQuery_algEquiv`: the query is invariant under isomorphisms of `K`-algebras.
* `TauCeti.weightedQuery_one_tmul`: the query is unchanged by extending scalars to `R`.
* `TauCeti.weightedQuery_eq_sigPos_sub_sigNeg_traceForm`: over a real closed field, the query of
  a finite-dimensional algebra is the signature of its trace form twisted by `h`.
* `Module.Basis.weightedQuery_eq_sigPos_sub_sigNeg`: the query is the signature over a real closed
  field `R` of the weighted Hermite matrix in any finite basis, mapped to `R`.

## References

* S. Basu, R. Pollack, M.-F. Roy,
  [*Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2),
  2nd ed., Springer, 2006. Theorem 4.100, pp. 151–152, and Algorithm 12.7, p. 455.
-/

public section

open QuadraticMap
open scoped TensorProduct

namespace TauCeti

section Defs

variable {K A R : Type*} [CommSemiring K] [Semiring A] [Algebra K A] [Semiring R] [Algebra K R]
  [LinearOrder R]

variable (K R) in
/-- The Tarski query of `h ∈ A` over `R`: the sum of the signs of `φ h` over the `K`-algebra
maps `φ : A → R`. It is the number of maps with `φ h > 0` minus the number with `φ h < 0` when
there are finitely many maps (`weightedQuery_eq_card_sub_card`), and `0` by convention when the
signs are nonzero at infinitely many maps. -/
noncomputable def weightedQuery (h : A) : ℤ :=
  ∑ᶠ φ : A →ₐ[K] R, (SignType.sign (φ h) : ℤ)

variable (K R) in
/-- The query as a sum of signs over all `K`-algebra maps `A → R`. -/
theorem weightedQuery_def (h : A) :
    weightedQuery K R h = ∑ᶠ φ : A →ₐ[K] R, (SignType.sign (φ h) : ℤ) :=
  (rfl)

/-- For finitely many maps, the query is a finite sum of signs. -/
theorem weightedQuery_eq_sum [Fintype (A →ₐ[K] R)] (h : A) :
    weightedQuery K R h = ∑ φ : A →ₐ[K] R, (SignType.sign (φ h) : ℤ) :=
  finsum_eq_sum_of_fintype _

/-- For finitely many maps, the query is the number of maps `φ` with `φ h > 0` minus the number
with `φ h < 0`. -/
theorem weightedQuery_eq_card_sub_card [Finite (A →ₐ[K] R)] (h : A) :
    weightedQuery K R h =
      (Nat.card {φ : A →ₐ[K] R // 0 < φ h} : ℤ) - Nat.card {φ : A →ₐ[K] R // φ h < 0} := by
  classical
  have := Fintype.ofFinite (A →ₐ[K] R)
  rw [weightedQuery_eq_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rcases lt_trichotomy (φ h) 0 with hφ | hφ | hφ
  · simp [hφ, hφ.not_gt]
  · simp [hφ]
  · simp [hφ, hφ.not_gt]

@[simp]
theorem weightedQuery_zero : weightedQuery K R (0 : A) = 0 := by
  simp [weightedQuery_def]

/-- The query of `1` is the number of `K`-algebra maps `A → R`, counted by `Nat.card`; when there
are infinitely many maps, both sides are `0`. -/
@[simp]
theorem weightedQuery_one [ZeroLEOneClass R] [NeZero (1 : R)] :
    weightedQuery K R (1 : A) = Nat.card (A →ₐ[K] R) := by
  simp [weightedQuery_def, finsum_const]

/-- Transporting the element along an isomorphism of `K`-algebras does not change the query. -/
@[simp]
theorem weightedQuery_algEquiv {B : Type*} [Semiring B] [Algebra K B] (e : A ≃ₐ[K] B) (h : A) :
    weightedQuery K R (e h) = weightedQuery K R h := by
  rw [weightedQuery_def, weightedQuery_def, ← finsum_comp_equiv (e.arrowCongr AlgEquiv.refl)]
  simp

end Defs

/-- Negating the element negates the query. -/
@[simp]
theorem weightedQuery_neg {K A R : Type*} [CommSemiring K] [Ring A] [Algebra K A] [Ring R]
    [Algebra K R] [LinearOrder R] [IsOrderedAddMonoid R] (h : A) :
    weightedQuery K R (-h) = -weightedQuery K R h := by
  simp only [weightedQuery_def, map_neg, Left.sign_neg, SignType.coe_neg]
  exact finsum_neg_distrib _

/-- The query of a square counts the `K`-algebra maps `φ : A → R` with `φ h ≠ 0`, by `Nat.card`;
when there are infinitely many such maps, both sides are `0`. -/
theorem weightedQuery_sq {K A R : Type*} [CommSemiring K] [Semiring A] [Algebra K A] [Ring R]
    [Algebra K R] [LinearOrder R] [IsStrictOrderedRing R] (h : A) :
    weightedQuery K R (h ^ 2) = Nat.card {φ : A →ₐ[K] R // φ h ≠ 0} := by
  classical
  rw [← Set.coe_ofPred, Nat.card_coe_set_eq, ← nsmul_one, ← Set.finsum_mem_const, finsum_mem_def,
    weightedQuery_def]
  refine finsum_congr fun φ => ?_
  rw [map_pow, sign_pow, Set.indicator_apply]
  rcases lt_trichotomy (φ h) 0 with hφ | hφ | hφ
  · simp [hφ, hφ.ne]
  · simp [hφ]
  · simp [hφ, hφ.ne']

/-- Extension of scalars: the query of `1 ⊗ h` over the `R`-algebra `R ⊗[K] A` is the query of
`h`, since the `R`-algebra maps `R ⊗[K] A → R` are the `K`-algebra maps `A → R`. -/
@[simp]
theorem weightedQuery_one_tmul {K A R : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    [CommSemiring R] [Algebra K R] [LinearOrder R] (h : A) :
    weightedQuery R R ((1 : R) ⊗ₜ[K] h) = weightedQuery K R h := by
  rw [weightedQuery_def, weightedQuery_def, ← finsum_comp_equiv (AlgHom.liftEquiv K R A R)]
  simp only [← AlgHom.liftEquiv_symm_apply, Equiv.symm_apply_apply]

/-- **Point evaluation.** For an ideal `I` of `MvPolynomial σ k`, the query of the class of `g`
is the sum of the signs of `g` at the points of `I` with coordinates in `R`. -/
theorem _root_.Ideal.weightedQuery_mk {σ k R : Type*} [Field k] [Field R] [Algebra k R]
    [LinearOrder R] (I : Ideal (MvPolynomial σ k)) (g : MvPolynomial σ k) :
    weightedQuery k R (Ideal.Quotient.mk I g) =
      ∑ᶠ a : MvPolynomial.zeroLocus R I, (SignType.sign (MvPolynomial.aeval a.val g) : ℤ) := by
  rw [weightedQuery_def, ← finsum_comp_equiv (Ideal.zeroLocusEquivAlgHom I)]
  simp only [Ideal.zeroLocusEquivAlgHom_apply_mk]

/-- The query of the class of `g` modulo an ideal does not change when an element of the ideal is
added to the representative. -/
theorem _root_.Ideal.weightedQuery_mk_add_of_mem {K S R : Type*} [CommSemiring K] [CommRing S]
    [Algebra K S] [Semiring R] [Algebra K R] [LinearOrder R] {I : Ideal S} (g : S) {f : S}
    (hf : f ∈ I) :
    weightedQuery K R (Ideal.Quotient.mk I (g + f)) =
      weightedQuery K R (Ideal.Quotient.mk I g) := by
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hf, add_zero]

section RealClosed

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

variable (R) in
/-- Over a real closed field `R`, the query of `h` in a finite-dimensional commutative
`R`-algebra `A` is the signature of the trace form of `A` twisted by `h`, the bilinear form
`(x, y) ↦ Tr_{A/R} (x h y)`. -/
theorem weightedQuery_eq_sigPos_sub_sigNeg_traceForm {A : Type*} [CommRing A] [Algebra R A]
    [Module.Finite R A] (h : A) :
    weightedQuery R R h =
      (sigPos (LinearMap.BilinMap.toQuadraticMap
          ((Algebra.traceForm R A).compl₂ (Algebra.lmul R A h))) : ℤ) -
        sigNeg (LinearMap.BilinMap.toQuadraticMap
          ((Algebra.traceForm R A).compl₂ (Algebra.lmul R A h))) := by
  rw [sigPos_sub_sigNeg_traceForm_compl₂_lmul R h, weightedQuery_eq_card_sub_card]

/-- **The Tarski query as a signature.** Let `A` be a commutative algebra over a commutative ring
`K` with a finite basis `b`, and let `R` be a real closed field which is a `K`-algebra. The query of
`h ∈ A` over `R` is the signature of the quadratic form over `R` of the weighted Hermite matrix of
`h` in `b`, with its entries mapped to `R`. In particular this signature does not depend on the
basis. -/
theorem _root_.Module.Basis.weightedQuery_eq_sigPos_sub_sigNeg {K A ι : Type*} [CommRing K]
    [CommRing A] [Algebra K A] [Algebra K R] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K A)
    (h : A) :
    weightedQuery K R h =
      (sigPos ((weightedHermiteMatrix b h).map (algebraMap K R)).toQuadraticForm' : ℤ) -
        sigNeg ((weightedHermiteMatrix b h).map (algebraMap K R)).toQuadraticForm' := by
  let bR := Algebra.TensorProduct.basis R b
  have := Module.Finite.of_basis bR
  rw [← weightedQuery_one_tmul, weightedQuery_eq_sigPos_sub_sigNeg_traceForm,
    ← weightedHermiteMatrix_baseChange, weightedHermiteMatrix_eq_toMatrix,
    LinearMap.BilinForm.sigPos_toMatrix, LinearMap.BilinForm.sigNeg_toMatrix]

end RealClosed

end TauCeti
