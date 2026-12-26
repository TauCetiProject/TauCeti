/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.FreeSpecial

/-!
# λ-expressions and the integral identity principle

A *λ-expression* in variables indexed by `ι` is a formal expression built from the variables and
integer constants by sums, products and the operations `λⁿ`, which may be iterated. It has a value
in every pre-λ ring at every family of elements, and these values are carried along by morphisms.
For instance `ψ² x = x² - 2 λ² x` and `λ² (λ² x)` are values of λ-expressions in one variable.

The *identity principle*, also called the verification principle, says that an identity between two
λ-expressions holds in every special λ-ring as soon as it holds for sums of independent formal line
elements: in the polynomial rings `ℤ[ι × Fin d]`, where every variable is a line element, at the
elements `xᵢ = y_(i, 1) + ⋯ + y_(i, d)`, for every `d`. There `λⁿ xᵢ` is the elementary symmetric
polynomial `eₙ(y_(i, 1), …, y_(i, d))`, so an identity between λ-operations is reduced to one
between symmetric polynomials with integer coefficients. No denominators are introduced, so the
principle applies to special λ-rings with torsion.

The value of a λ-expression at the generators of the free special λ-ring on `ι` is its normal form,
an integer polynomial in the operations `λ^(r + 1) xᵢ`. It computes the values of the expression in
every special λ-ring, and every such polynomial is the normal form of a λ-expression. The identity
principle thus follows from the embedding of the free special λ-ring into polynomial rings on formal
line elements.

## Main definitions

* `TauCeti.LambdaExpr ι`: λ-expressions in variables indexed by `ι`.
* `TauCeti.LambdaExpr.eval`: the value of a λ-expression in a pre-λ ring.

## Main results

* `TauCeti.PreLambdaHom.map_eval`: morphisms commute with the evaluation of λ-expressions.
* `TauCeti.PreLambdaStructure.IsSpecial.eval_eq_aeval`: in a special λ-ring the value of a
  λ-expression is that of its normal form.
* `TauCeti.LambdaExpr.eval_freeSpecial_surjective`: every polynomial in the operations on the
  generators is the normal form of a λ-expression.
* `TauCeti.PreLambdaStructure.IsSpecial.eval_eq_eval_of_forall_sum_X`: the identity principle.

## References

* C. A. Weibel, *The K-book*, §II.4, 4.3–4.3.2.
* D. Knutson, *λ-rings and the representation theory of the symmetric group*, Lecture Notes in
  Mathematics 308, Chapter I.
* M. F. Atiyah, D. O. Tall, *Group representations, λ-rings and the J-homomorphism*,
  Topology 8 (1969), §I.1.
-/

public noncomputable section

open MvPolynomial

namespace TauCeti

/-- A λ-expression in variables indexed by `ι`: a formal expression built from the variables and
integer constants by sums, products and the operations `λⁿ`. -/
inductive LambdaExpr (ι : Type*)
  /-- A variable. -/
  | var (i : ι)
  /-- An integer constant. -/
  | int (m : ℤ)
  /-- A sum. -/
  | add (a b : LambdaExpr ι)
  /-- A product. -/
  | mul (a b : LambdaExpr ι)
  /-- The operation `λⁿ` applied to an expression. -/
  | lambda (n : ℕ) (a : LambdaExpr ι)

variable {ι : Type*} {R S : Type*} [CommRing R] [CommRing S]
variable {Λ : PreLambdaStructure R} {Λ' : PreLambdaStructure S}

/-- The value of a λ-expression in a pre-λ ring, at a family of elements. -/
def LambdaExpr.eval (Λ : PreLambdaStructure R) (x : ι → R) : LambdaExpr ι → R
  | var i => x i
  | int m => m
  | add a b => a.eval Λ x + b.eval Λ x
  | mul a b => a.eval Λ x * b.eval Λ x
  | lambda n a => Λ.lambda n (a.eval Λ x)

@[simp]
theorem LambdaExpr.eval_var (x : ι → R) (i : ι) : (var i).eval Λ x = x i := (rfl)

@[simp]
theorem LambdaExpr.eval_int (x : ι → R) (m : ℤ) : (int m).eval Λ x = m := (rfl)

@[simp]
theorem LambdaExpr.eval_add (x : ι → R) (a b : LambdaExpr ι) :
    (add a b).eval Λ x = a.eval Λ x + b.eval Λ x := (rfl)

@[simp]
theorem LambdaExpr.eval_mul (x : ι → R) (a b : LambdaExpr ι) :
    (mul a b).eval Λ x = a.eval Λ x * b.eval Λ x := (rfl)

@[simp]
theorem LambdaExpr.eval_lambda (x : ι → R) (n : ℕ) (a : LambdaExpr ι) :
    (lambda n a).eval Λ x = Λ.lambda n (a.eval Λ x) := (rfl)

/-- **Morphisms commute with the evaluation of λ-expressions.** -/
@[simp]
theorem PreLambdaHom.map_eval (f : PreLambdaHom Λ Λ') (x : ι → R) (τ : LambdaExpr ι) :
    f (τ.eval Λ x) = τ.eval Λ' (f ∘ x) := by
  induction τ with simp_all

/-- **Every polynomial in the operations on the generators is a value of a λ-expression**: the
values of λ-expressions at the generators exhaust the free special λ-ring. -/
theorem LambdaExpr.eval_freeSpecial_surjective :
    Function.Surjective fun τ : LambdaExpr ι =>
      τ.eval (PreLambdaStructure.freeSpecial ι) fun i => X (i, 0) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨.int a, by simp⟩
  | add p q hp hq =>
    obtain ⟨σ, rfl⟩ := hp
    obtain ⟨τ, rfl⟩ := hq
    exact ⟨.add σ τ, by simp⟩
  | mul_X p v hp =>
    obtain ⟨σ, rfl⟩ := hp
    exact ⟨.mul σ (.lambda (v.2 + 1) (.var v.1)), by simp⟩

namespace PreLambdaStructure.IsSpecial

/-- **The normal form of a λ-expression**: in a special λ-ring, the value of a λ-expression at a
family `x` is an integer polynomial in the elements `λ^(r + 1) (x i)`, the same for all special
λ-rings: the value of the expression at the generators of the free special λ-ring. -/
theorem eval_eq_aeval [Algebra ℤ R] (h : Λ.IsSpecial) (x : ι → R) (τ : LambdaExpr ι) :
    τ.eval Λ x = aeval (fun v : ι × ℕ => Λ.lambda (v.2 + 1) (x v.1))
      (τ.eval (freeSpecial ι) fun i => X (i, 0)) := by
  rw [← h.coe_freeSpecialHomEquiv_symm_apply, PreLambdaHom.map_eval]
  congr 1
  funext i
  simp

/-- **The integral identity principle for special λ-rings**: let `σ` and `τ` be λ-expressions. If
their values agree at sums of independent formal line elements, that is, at the elements
`xᵢ = y_(i, 1) + ⋯ + y_(i, d)` of `ℤ[ι × Fin d]` for every `d`, then they agree at every family of
elements of every special λ-ring. -/
theorem eval_eq_eval_of_forall_sum_X (h : Λ.IsSpecial) {σ τ : LambdaExpr ι}
    (hστ : ∀ d, σ.eval (mvPolynomial (binomial ℤ) (ι × Fin d)) (fun i => ∑ j, X (i, j)) =
      τ.eval (mvPolynomial (binomial ℤ) (ι × Fin d)) fun i => ∑ j, X (i, j))
    (x : ι → R) : σ.eval Λ x = τ.eval Λ x := by
  rw [h.eval_eq_aeval, h.eval_eq_aeval]
  congr 1
  refine freeSpecial_ext_specialization fun d => ?_
  have hx : freeSpecialSpecialization ι d ∘ (fun i => X (i, 0)) = fun i => ∑ j, X (i, j) := by
    funext i
    simp [esymm_one]
  rw [PreLambdaHom.map_eval, PreLambdaHom.map_eval, hx, hστ]

end PreLambdaStructure.IsSpecial

end TauCeti
