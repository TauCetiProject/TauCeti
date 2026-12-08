/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Basic
public import TauCeti.RingTheory.LambdaRing.Binomial
import TauCeti.RingTheory.Binomial

/-!
# The line-monomial pre-λ structure on a monoid algebra

Let `A` be a commutative ring with a pre-λ structure and `M` a commutative monoid. The monoid
algebra `A[M]` carries the *line-monomial* pre-λ structure, in which a coefficient `a` placed at
a basis monomial `[m]` has the total operation of `a`, with `t` rescaled by `[m]`. Since the total
operation turns sums into products, it is

```text
λ_t (∑ aₘ [m]) = ∏ₘ ∑ₖ λᵏ(aₘ) [m]ᵏ tᵏ,
```

so `λⁿ (a [m]) = λⁿ(a) [mⁿ]`. When `1` is a line element of `A`, every basis monomial `[m]` is a
line element of `A[M]`, `λ_t [m] = 1 + [m] t`. The structure is natural in the coefficients, along
morphisms of pre-λ structures, and in the monoid, along monoid homomorphisms.

For the binomial structure on `ℤ` this is the λ-structure of a representation ring of a
diagonalizable group, whose characters are lines: `λ_t (∑ cₘ [m]) = ∏ (1 + [m] t) ^ cₘ` and
`λⁿ (c [m]) = (c choose n) [mⁿ]`. It is the unique pre-λ structure on `ℤ[M]` in which every basis
monomial is a line element, and for the trivial monoid it is the binomial structure on `ℤ`.
Laurent polynomials `ℤ[u, u⁻¹]` and polynomials `ℤ[u]` are the cases `M = Multiplicative ℤ` and
`M = Multiplicative ℕ`.

## Main definitions

* `TauCeti.PreLambdaStructure.lineMonomial Λ M`: the line-monomial structure on `A[M]`, for a
  pre-λ structure `Λ` on `A`.
* `TauCeti.PreLambdaStructure.lineMonomialMap`: the coefficientwise map `A[M] → B[M]` induced by a
  morphism of pre-λ structures `A → B`, as a morphism of line-monomial structures.
* `TauCeti.PreLambdaStructure.lineMonomialMapDomain`: the map `A[M] → A[N]` induced by a monoid
  homomorphism `M →* N`, as a morphism of line-monomial structures.

## Main results

* `TauCeti.PreLambdaStructure.lineMonomial_lambda_single`: `λⁿ (a [m]) = λⁿ(a) [mⁿ]`.
* `TauCeti.PreLambdaStructure.isLine_lineMonomial_of`: if `1` is a line element of `A`, basis
  monomials are line elements.
* `TauCeti.PreLambdaStructure.eq_lineMonomial`: uniqueness, among pre-λ structures on `ℤ[M]` in
  which every basis monomial is a line element.

## References

* C. A. Weibel, *The K-book*, §II.4 and its exercises.
* D. Knutson, *λ-rings and the representation theory of the symmetric group*, Lecture Notes in
  Mathematics 308, Chapter I.
-/

public noncomputable section

open PowerSeries MonoidAlgebra

namespace TauCeti

namespace PreLambdaStructure

variable {A : Type*} [CommRing A] (Λ : PreLambdaStructure A) (M : Type*) [CommMonoid M]
variable {B : Type*} [CommRing B] {Λ' : PreLambdaStructure B} {N : Type*} [CommMonoid N]

/-- The total operation of the line-monomial structure: `∑ aₘ [m] ↦ ∏ λ_{[m] t}(aₘ)`, where
`λ_{[m] t}(a)` is the total operation of `a` with `t` rescaled by `[m]`. -/
private def lineMonomialTotal : Multiplicative (MonoidAlgebra A M) →* (MonoidAlgebra A M)⟦X⟧ where
  toFun x := x.toAdd.coeff.prod fun m a =>
    rescale (of A M m) (PowerSeries.map singleOneRingHom (Λ.totalSeries a))
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, coeff_add]
    exact Finsupp.prod_add_index' (by simp) (by simp [totalSeries_add])

private theorem lineMonomialTotal_single (m : M) (a : A) :
    lineMonomialTotal Λ M (Multiplicative.ofAdd (single m a)) =
      rescale (of A M m) (PowerSeries.map singleOneRingHom (Λ.totalSeries a)) := by
  simp [lineMonomialTotal, Finsupp.prod_single_index]

private theorem coeff_lineMonomialTotal_single (n : ℕ) (m : M) (a : A) :
    coeff n (lineMonomialTotal Λ M (Multiplicative.ofAdd (single m a))) =
      single (m ^ n) (Λ.lambda n a) := by
  rw [lineMonomialTotal_single]
  simp [coeff_rescale, of_apply, single_pow]

private theorem constantCoeff_lineMonomialTotal (x : Multiplicative (MonoidAlgebra A M)) :
    constantCoeff (lineMonomialTotal Λ M x) = 1 := by
  induction x using Multiplicative.rec with | ofAdd x => ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [ofAdd_add, map_mul, map_mul, hx, hy, mul_one]
  | single m a =>
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_lineMonomialTotal_single]
    simp [one_def]

private theorem coeff_one_lineMonomialTotal (x : Multiplicative (MonoidAlgebra A M)) :
    coeff 1 (lineMonomialTotal Λ M x) = x.toAdd := by
  induction x using Multiplicative.rec with | ofAdd x => ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [ofAdd_add, map_mul, coeff_one_mul, constantCoeff_lineMonomialTotal,
      constantCoeff_lineMonomialTotal, hx, hy]
    simp
  | single m a => simp [coeff_lineMonomialTotal_single]

/-- The line-monomial pre-λ structure on the monoid algebra `A[M]` of a commutative monoid over a
ring with a pre-λ structure `Λ`: `λⁿ (a [m]) = λⁿ(a) [mⁿ]`, extended to sums by the sum law. -/
def lineMonomial : PreLambdaStructure (MonoidAlgebra A M) :=
  ofTotalHom (lineMonomialTotal Λ M) (constantCoeff_lineMonomialTotal Λ M)
    (coeff_one_lineMonomialTotal Λ M)

variable {Λ M}

/-- The operations of the line-monomial structure on a coefficient placed at a monomial:
`λⁿ (a [m]) = λⁿ(a) [mⁿ]`. -/
@[simp]
theorem lineMonomial_lambda_single (n : ℕ) (m : M) (a : A) :
    (lineMonomial Λ M).lambda n (single m a) = single (m ^ n) (Λ.lambda n a) := by
  simp [lineMonomial, coeff_lineMonomialTotal_single]

/-- The total operation of the line-monomial structure on a coefficient `a` placed at a monomial
`[m]` is the total operation of `a`, with `t` rescaled by `[m]`. -/
theorem totalSeries_lineMonomial_single (m : M) (a : A) :
    (lineMonomial Λ M).totalSeries (single m a) =
      rescale (of A M m) (PowerSeries.map singleOneRingHom (Λ.totalSeries a)) := by
  ext n
  rw [coeff_totalSeries, lineMonomial_lambda_single, ← coeff_lineMonomialTotal_single,
    lineMonomialTotal_single]

/-- If `1` is a line element of the coefficients, every basis monomial is a line element of the
line-monomial structure. -/
theorem isLine_lineMonomial_of (h : Λ.IsLine 1) (m : M) : (lineMonomial Λ M).IsLine (of A M m) := by
  refine (isLine_iff _).2 fun n hn => ?_
  rw [of_apply, lineMonomial_lambda_single, h.lambda_eq_zero hn, single_zero]

theorem totalSeries_lineMonomial_of (h : Λ.IsLine 1) (m : M) :
    (lineMonomial Λ M).totalSeries (of A M m) = 1 + C (of A M m) * X :=
  (isLine_lineMonomial_of h m).totalSeries_eq

/-- Uniqueness of the line-monomial structure on `ℤ[M]`: a pre-λ structure on `ℤ[M]` in which
every basis monomial is a line element is the line-monomial structure over the binomial
structure on `ℤ`. -/
theorem eq_lineMonomial {Λ : PreLambdaStructure (MonoidAlgebra ℤ M)}
    (h : ∀ m, Λ.IsLine (of ℤ M m)) : Λ = lineMonomial (binomial ℤ) M := by
  refine ext_of_closure addSubgroupClosure_range_of ?_
  rintro _ ⟨m, rfl⟩
  rw [(h m).totalSeries_eq, totalSeries_lineMonomial_of isLine_binomial_one]

/-- A ring homomorphism out of a monoid algebra commutes with the line-monomial operations if it
does so on every coefficient placed at a monomial. -/
private theorem map_lambda_lineMonomial_of_single (f : MonoidAlgebra A M →+* B)
    (h : ∀ n m a, f ((lineMonomial Λ M).lambda n (single m a)) = Λ'.lambda n (f (single m a)))
    (n : ℕ) (x : MonoidAlgebra A M) : f ((lineMonomial Λ M).lambda n x) = Λ'.lambda n (f x) := by
  induction x using MonoidAlgebra.induction_linear generalizing n with
  | zero => simp [lambda_apply_zero, apply_ite f]
  | add x y hx hy => simp [lambda_add, map_sum, hx, hy]
  | single m a => exact h n m a

variable (M) in
/-- The coefficientwise map `A[M] → B[M]` induced by a morphism of pre-λ structures `A → B` is a
morphism of line-monomial structures. -/
def lineMonomialMap (f : PreLambdaHom Λ Λ') :
    PreLambdaHom (lineMonomial Λ M) (lineMonomial Λ' M) where
  __ := mapRingHom M (f : A →+* B)
  map_lambda' := map_lambda_lineMonomial_of_single (mapRingHom M (f : A →+* B)) <| by simp

@[simp]
theorem coe_lineMonomialMap (f : PreLambdaHom Λ Λ') :
    ⇑(lineMonomialMap M f) = mapRingHom M (f : A →+* B) :=
  (rfl)

/-- The map of monoid algebras induced by a monoid homomorphism, as a morphism of line-monomial
structures. -/
def lineMonomialMapDomain (f : M →* N) : PreLambdaHom (lineMonomial Λ M) (lineMonomial Λ N) where
  __ := mapDomainRingHom A f
  map_lambda' := map_lambda_lineMonomial_of_single (mapDomainRingHom A f) <| by simp

@[simp]
theorem coe_lineMonomialMapDomain (f : M →* N) :
    ⇑(lineMonomialMapDomain (Λ := Λ) f) = mapDomainRingHom A f :=
  (rfl)

end PreLambdaStructure

end TauCeti
